'use strict';

/*
 * Client-rendered host cursor.
 *
 * This is the same split every low-latency remote desktop uses:
 *   - the host cursor is not encoded into the video
 *   - shape + hotspot arrive on a control channel only when they change
 *   - position arrives on the control channel, independently of video frames
 *   - the viewer draws the cursor locally, so pointer motion has no
 *     round-trip latency
 *
 * Geometry rules:
 *   host physical pixels -> source/content rectangle -> viewer CSS pixels
 *   The hotspot (not the bitmap corner) is anchored to the pointer position.
 *   Both the normal and inverted monochrome layers share one transform.
 */
(function () {
  const FALLBACK_SRC = document.getElementById('remoteCursor')?.getAttribute('src') || '';
  const EMPTY_SRC = document.getElementById('remoteCursorInvert')?.getAttribute('src') || '';
  // How long after local movement echoes lose authority. Echoes describe the
  // cursor as sampled ~one round-trip earlier, so right after a move they
  // still report the PRE-move position: anchoring to them yanks the arrow
  // back and then forward again (the visible catch-up). One second covers
  // the publisher sample + transport + placement of the last move.
  const LOCAL_HOLD_MS = 1000;

  function num(value, min, max, fallback) {
    const n = Number(value);
    if (!Number.isFinite(n)) return fallback;
    return Math.max(min, Math.min(max, n));
  }

  function pngUri(value) {
    if (typeof value !== 'string' || !value) return '';
    // Pass through any data URI (the built-in fallback is an SVG).
    if (value.startsWith('data:')) return value;
    return 'data:image/png;base64,' + value;
  }

  class CursorOverlay {
    constructor() {
      this.stage = document.getElementById('stage');
      this.canvas = document.getElementById('screenCanvas');
      this.image = document.getElementById('remoteCursor');
      this.invert = document.getElementById('remoteCursorInvert');

      this.fallback = {
        id: 'screenstream-fallback-arrow',
        src: pngUri(FALLBACK_SRC),
        invertSrc: pngUri(EMPTY_SRC),
        width: 24,
        height: 24,
        hotX: 3,
        hotY: 2,
        cursorType: 'arrow',
        // The fallback is authored in CSS pixels, not host pixels, so it must
        // not be scaled by the host->viewer ratio.
        fixed: true,
      };
      this.shape = this.fallback;
      this.config = null;
      // Measured Windows pointer-speed multiplier (host broadcasts it).
      // Pointer-lock local deltas are predicted through this gain so the
      // overlay tracks the OS cursor even on low-MouseSpeed PCs (~0.06x),
      // where unscaled prediction raced ahead of the real cursor and every
      // lock-mode click missed the arrow. Raw counts sent to the host are
      // NOT scaled (raw-input games need them untouched).
      this.pointerGain = 1;
      // Echo handling (the anti-jitter core): publisher echoes are lagged
      // (poll + HID + network, ~25ms) and arrive at 125Hz. Applying their
      // error as per-echo steps is a delayed feedback loop — it RINGS
      // (overshoot/reverse) and turns echo-timing jitter into arrow steps.
      // Instead each echo computes a lag-compensated TARGET:
      //   target = echoTruth + predictedTravelSinceSample
      // where predicted travel comes from the cumulative-prediction
      // history (_cumPred in _posHist entries). render() approaches the
      // target exponentially (tau=35ms): corrections are spread over
      // ~100ms of frames, so there are no steps and no ringing; steady
      // gain-model error is absorbed continuously while prediction keeps
      // the arrow instant and 1:1 between echoes.
      this._posHist = [];
      this._cumPred = { x: 0, y: 0 };
      this._target = null;
      this._lastRenderAt = 0;
      // Adaptive echo-lag estimate (ms). Fixed 25ms is wrong on WiFi/LAN
      // paths (real lag 40-90ms), which turns lag error into target noise
      // proportional to velocity — a primary jitter source at speed.
      // Candidates are scored by how well predicted travel over the lagged
      // window matches each echo interval; the estimate only moves on a
      // clear win, and is clamped to [10, 95]ms.
      this._lagMs = 25;
      this._lagCandidates = [10, 18, 25, 35, 50, 70, 95, 130, 180, 250, 350];
      this._lagScores = new Map(this._lagCandidates.map((c) => [c, 0]));
      this._lagSamples = 0;
      this._prevEcho = null;
      this._approachTauMs = 40;
      // Echo staleness tracking. cursor-position messages share the
      // transport with video and can arrive seconds late in bursts; a
      // stale echo is a snapshot of where the cursor WAS, so anchoring
      // the arrow to it yanks the arrow backwards and then forwards
      // again as newer echoes land (the visible jump/catch-up). The
      // publish rate is estimated from seq numbers vs arrival time
      // (self-calibrating, no clock sync between host and viewer), and
      // an echo whose seq is far behind what should have arrived by
      // now is ignored for positioning.
      this._echoSeqWin = [];
      this._echoInterval = 0;
      this._echoAgree = { x: NaN, y: NaN, n: 0 };
      this._predBySeq = new Map(); // rel batch seq -> cumulative predicted travel at send
      // Game cursor-warp hold: sudden echo truth jumps while moving are
      // game recentering (or local grab), not prediction error. The offset
      // is held until the next pause/snap re-anchors to raw truth.
      this._warpOffset = { x: 0, y: 0 };
      // Visibility debounce + shape-swap plumbing (see applyRemote*).
      this._hideTimer = null;
      this._shapeReq = null;
      this._shapeTimer = null;
      this._pendingShape = null;
      this._lastShapeAt = 0;

      this.hostVisible = true;
      this.streaming = false;
      this.systemDragging = false; // Windows move/size loop owns the cursor
      this.pointerLocked = false;
      this.localOverUi = false;
      this.positionKnown = false;
      this.x = 0.5;
      this.y = 0.5;
      this.lastLocalAt = 0;
      this.lastRemoteAt = 0;
      this.lastRemoteSeq = 0;
      this.raf = 0;
      this.lastTransform = '';
      this.lastSize = '';

      if (this.image) {
        this.image.onerror = () => this._setShape(this.fallback);
      }
      if (this.invert) {
        this.invert.onerror = () => { this.invert.src = EMPTY_SRC; };
      }
      this._setShape(this.fallback);
      this._schedule();
    }

    /* --- stream/config ------------------------------------------------- */

    applyConfig(message) {
      if (!message) return;
      const previous = this.config || {};
      const outputWidth = num(message.outputWidth ?? message.width, 16, 16384, previous.outputWidth || 0);
      const outputHeight = num(message.outputHeight ?? message.height, 16, 16384, previous.outputHeight || 0);
      this.config = {
        sourceWidth: num(message.sourceWidth, 16, 16384, previous.sourceWidth || 1920),
        sourceHeight: num(message.sourceHeight, 16, 16384, previous.sourceHeight || 1080),
        outputWidth,
        outputHeight,
        contentMode: message.contentMode
          ? (message.contentMode === 'stretch' ? 'stretch' : 'fit')
          : (previous.contentMode || 'fit'),
      };
      const gain = Number(message.pointerGain);
      if (Number.isFinite(gain) && gain > 0) this.pointerGain = num(gain, 0.02, 4, this.pointerGain);
      // Console mode has no desktop cursor to mirror: stay hidden.
      this.streaming = message.source !== 'console';
      this._schedule();
    }

    setStreaming(active) {
      this.streaming = Boolean(active);
      if (!this.streaming) this.lastTransform = '';
      this._schedule();
    }

    setPointerLocked(locked) {
      this.pointerLocked = Boolean(locked);
      this.localOverUi = false;
      this.systemDragging = false;
      this._posHist.length = 0;
      this._cumPred.x = 0;
      this._cumPred.y = 0;
      // Entry: the local pointer is already where the host cursor is (the
      // click-to-lock press flushed an absolute move to it), so keep it.
      // Only bootstrap from an echo when no local position exists yet.
      if (locked && !this.positionKnown && this._lastEcho && performance.now() - this._lastEcho.t < 1500) {
        this.x = this._lastEcho.x;
        this.y = this._lastEcho.y;
        this.positionKnown = true;
      }
      this._target = { x: this.x, y: this.y };
      this._prevEcho = null;
      this._gainPrevEcho = null;
      this._lagMs = 25;
      this._lagScores = new Map(this._lagCandidates.map((c) => [c, 0]));
      this._lagSamples = 0;
      this._echoSeqWin.length = 0;
      this._echoInterval = 0;
      this._echoAgree.n = 0;
      if (this._predBySeq) this._predBySeq.clear();
      this._gainWindow = { sum: 0, count: 0 };
      if (locked) {
        // Seed speed-bucketed gains from the current scalar estimate;
        // each bucket then learns its own speed regime while locked.
        const g = this.pointerGain || 1;
        this._gainBuckets = { slow: g, mid: g, fast: g, flick: g };
      } else if (this._gainBuckets) {
        this.pointerGain = this._gainBuckets.mid || this.pointerGain;
        this._gainBuckets = null;
      }
      this._warpOffset.x = 0;
      this._warpOffset.y = 0;
      this._schedule();
    }

    // True when the host cursor is placed ABSOLUTELY from the local virtual
    // pointer: pointer-locked with a visible host cursor and a known
    // position. The viewer routes motion as absolute placement then;
    // otherwise (game capture / hidden cursor) it sends raw relative
    // counts untouched.
    usesAbsolutePlacement() {
      return Boolean(this.pointerLocked && this.hostVisible && this.positionKnown);
    }

    // While the viewer holds a mouse button the OS cursor is glued to
    // whatever is being dragged (window, tab, selection, scrollbar), so the
    // mirrored copy is a second, lagging cursor. Driven locally by the
    // viewer's own button state - no round trip.
    setSystemDragging(value) {
      const next = Boolean(value);
      if (next === this.systemDragging) return;
      this.systemDragging = next;
      this._schedule();
    }

    /* --- shape --------------------------------------------------------- */

    applyRemoteCursorShape(message) {
      if (!message) return;
      const png = pngUri(message.png || message.dataUri);
      if (!png) return;
      const width = num(message.width, 1, 512, 32);
      const height = num(message.height, 1, 512, 32);
      const id = String(message.id || `${width}x${height}`).slice(0, 128);
      const alreadySame = Boolean(this.shape &&
        this.shape.id === id &&
        this.shape.width === width &&
        this.shape.height === height);
      if (!alreadySame) {
        const nextShape = {
          id,
          src: png,
          invertSrc: pngUri(message.invert || message.invertDataUri),
          width,
          height,
          hotX: num(message.hotX, 0, Math.max(0, width - 1), 0),
          hotY: num(message.hotY, 0, Math.max(0, height - 1), 0),
          cursorType: String(message.cursorType || 'custom').slice(0, 40),
        };
        // Throttle application to ~10Hz: games churn cursor shapes on hover
        // (and animated cursors cycle frames); swapping bitmaps faster than
        // that reads as violent flicker. Latest shape wins after the gap.
        const since = performance.now() - this._lastShapeAt;
        if (since >= 100 || !this.positionKnown) {
          this._lastShapeAt = performance.now();
          this._setShape(nextShape);
        } else {
          this._pendingShape = nextShape;
          if (!this._shapeTimer) {
            this._shapeTimer = setTimeout(() => {
              this._shapeTimer = null;
              if (this._pendingShape && this._pendingShape !== this.shape) {
                this._lastShapeAt = performance.now();
                this._setShape(this._pendingShape);
              }
              this._pendingShape = null;
            }, Math.max(0, 100 - since));
          }
        }
      }
      // The shape message may carry authoritative geometry. Apply it even when
      // the cursor bitmap itself has not changed.
      if (Number.isFinite(Number(message.sourceWidth)) || Number.isFinite(Number(message.sourceHeight)) ||
          message.contentMode || message.outputWidth || message.outputHeight) {
        this.applyConfig({
          ...(this.config || {}),
          sourceWidth: message.sourceWidth,
          sourceHeight: message.sourceHeight,
          outputWidth: message.outputWidth,
          outputHeight: message.outputHeight,
          contentMode: message.contentMode,
        });
      }
      this.streaming = true;
      this._schedule();
    }

    _setShape(shape) {
      // Preload-then-swap: assigning img.src directly blanks the arrow
      // until the new PNG decodes (data-URI loads are async), which at
      // game cursor-change rates reads as violent flicker. Keep showing
      // the current shape until the new bitmap is decoded, then swap
      // atomically (shape + hotspot change together, no flash).
      const curSrc = this.image ? this.image.getAttribute('src') : null;
      if (!this.image || !shape.src || shape.src === curSrc || shape.src.startsWith('data:image/svg')) {
        this._applyShapeNow(shape);
        return;
      }
      this._shapeReq = shape;
      const img = new Image();
      img.onload = () => { if (this._shapeReq === shape) this._applyShapeNow(shape); };
      img.onerror = () => { if (this._shapeReq === shape) this._applyShapeNow(this.fallback); };
      img.src = shape.src;
    }

    _applyShapeNow(shape) {
      this.shape = shape;
      if (this.image && this.image.getAttribute('src') !== shape.src) this.image.src = shape.src;
      if (this.invert) {
        const invertSrc = shape.invertSrc || EMPTY_SRC;
        if (this.invert.getAttribute('src') !== invertSrc) this.invert.src = invertSrc;
      }
      this.lastSize = '';
      // lastTransform intentionally preserved: the position transform is
      // shape-independent; clearing it forced redundant style writes (and
      // a re-layout) on every hover-driven shape change in games.
    }

    // Record cumulative predicted travel for a relative batch sequence
    // (WarpDesk CursorRelSeqAt model): host echoes carry the last applied
    // seq, so reconciliation uses exact batch indices, not estimated lag.
    notePredSeq(seq) {
      if (!seq) return;
      if (!this._predBySeq) this._predBySeq = new Map();
      this._predBySeq.set(seq, { x: this._cumPred.x, y: this._cumPred.y });
      while (this._predBySeq.size > 2000) {
        const oldest = this._predBySeq.keys().next().value;
        this._predBySeq.delete(oldest);
      }
    }

    /* --- position ------------------------------------------------------ */

    applyRemoteCursorPosition(message) {
      if (!message) return;
      const nx = num(message.x, 0, 1, 0);
      const ny = num(message.y, 0, 1, 0);
      const now = performance.now();
      this.streaming = true;
      // Freshness: true = recent, false = queued/stale, null = cannot tell
      // (no seq from this host). Stale echoes still count as liveness
      // (visibility debounce, failsafe) but never move the arrow.
      const fresh = this._echoFreshness(Number(message.seq) || 0, now);
      const wasVisible = this.hostVisible;
      // Visibility debounce: SHOW immediately, hide only after 90ms of
      // continuous hidden reports. Games toggle CURSOR_SHOWING rapidly
      // (capture/release churn in menus); undebounced, the arrow strobes.
      if (message.visible === false) {
        if (this.hostVisible && !this._hideTimer) {
          this._hideTimer = setTimeout(() => {
            this._hideTimer = null;
            this.hostVisible = false;
            this._schedule();
          }, 90);
        }
      } else {
        if (this._hideTimer) { clearTimeout(this._hideTimer); this._hideTimer = null; }
        this.hostVisible = true;
      }
      const gain = Number(message.pointerGain);
      if (Number.isFinite(gain) && gain > 0 && !this.pointerLocked) {
        const target = num(gain, 0.02, 4, this.pointerGain);
        this.pointerGain += (target - this.pointerGain) * 0.05;
      }
      this.lastRemoteAt = now;
      this.lastRemoteSeq = Number(message.seq) || this.lastRemoteSeq;
      this._lastEcho = { x: nx, y: ny, t: now };

      // Locked mode - absolute placement while the host cursor is visible.
      //
      // The viewer draws the cursor locally and tells the host EXACTLY where
      // to put the OS cursor (a mouse-move fraction, SendInput ABSOLUTE).
      // There is no prediction, no pointer-speed gain and no echo-based
      // reconciliation on this path: the arrow and the real host cursor are
      // the same point by construction, so clicks can never drift off the
      // drawn arrow or get dragged back by a lagged echo.
      //
      // When the host cursor is hidden (game capture), input switches to raw
      // relative counts for the game and the overlay is hidden with the host
      // cursor. When the cursor comes back (menu / alt-tab) the virtual
      // pointer is re-anchored once to the host's actual position.
      if (this.pointerLocked) {
        const becameVisible = this.hostVisible && !wasVisible;
        if (!this.positionKnown) {
          this._snapTo(nx, ny);
        } else if (becameVisible) {
          // The game/OS just showed the cursor again. Its position is what
          // the user sees, so re-anchor the virtual pointer there once and
          // continue absolutely from it.
          this._snapTo(nx, ny);
        }
        // Echoes never move the arrow while the cursor stays visible: the
        // viewer is the authority for the visible cursor (it places the host
        // cursor absolutely at the arrow). Adopting echoes here was the
        // "overshoot then jump back to where the cursor really is" bug -
        // a lagged echo is a position from the past, not the present.
        if (fresh !== false) this._pushPosHist(now);
        this._schedule();
        return;
      }

      // Desktop mode: the local pointer is authoritative (setLocalPosition
      // drives the overlay, absolute moves drive the host). Echoes still
      // feed visibility/shape/gain; they never move the arrow: re-anchoring
      // to a lagged echo only produced visible pulls toward stale positions.
      const idle = !this.lastLocalAt || now - this.lastLocalAt > LOCAL_HOLD_MS;
      const usable = fresh !== false;
      if (!this.positionKnown) {
        if (!this.lastLocalAt) this._snapTo(nx, ny);
      } else if (idle) {
        // Local pointer owned by the viewer; ignore remote position.
      }
      if (usable) this._pushPosHist(now);
      this._schedule();
    }

    // Classify an echo by how far behind the publish sequence it is.
    // The publisher emits cursor-position messages at a fixed rate; the
    // rate is estimated from seq deltas over a 4s window (arrival time
    // only - host and viewer clocks are never compared), so an echo that
    // sat in a transport queue behind video is recognized as stale no
    // matter what caused the queueing. Returns true (fresh), false
    // (stale) or null (no seq / not enough data yet).
    _echoFreshness(seq, now) {
      if (!seq) return null;
      const win = this._echoSeqWin;
      const last = win[win.length - 1];
      if (last && seq < last.seq) win.length = 0; // publisher restarted
      win.push({ t: now, seq });
      while (win.length > 2 && now - win[0].t > 4000) win.shift();
      const first = win[0];
      const dSeq = seq - first.seq;
      const dt = now - first.t;
      if (dSeq >= 8 && dt >= 500) {
        const sample = dt / dSeq;
        this._echoInterval = this._echoInterval > 0
          ? this._echoInterval * 0.95 + sample * 0.05
          : sample;
      }
      if (!(this._echoInterval > 0)) { this._echoBacklogMs = 0; return null; }
      const expected = first.seq + dt / this._echoInterval;
      const backlogMs = Math.max(0, Math.min(5000, (expected - seq) * this._echoInterval));
      this._echoBacklogMs = backlogMs;
      return backlogMs <= 150;
    }

    // Consecutive-echo agreement counter for hosts without seq numbers:
    // a backlogged stream is a delayed replay that keeps moving, so only
    // echoes that repeat the same position a few times in a row count as
    // trustworthy truth.
    _echoAgreement(nx, ny) {
      const a = this._echoAgree;
      const tol = 0.004;
      if (Math.abs(nx - a.x) <= tol && Math.abs(ny - a.y) <= tol) a.n += 1;
      else { a.x = nx; a.y = ny; a.n = 1; }
      return a.n;
    }

    _snapTo(nx, ny) {
      this.x = nx;
      this.y = ny;
      this.positionKnown = true;
      this._target = { x: nx, y: ny };
      this._posHist.length = 0;
      this._cumPred.x = 0;
      this._cumPred.y = 0;
      this._prevEcho = null;
      this._gainPrevEcho = null;
      this._echoAgree.n = 0;
      if (this._predBySeq) this._predBySeq.clear();
      this._warpOffset.x = 0;
      this._warpOffset.y = 0;
    }

    _pushPosHist(now = performance.now()) {
      const h = this._posHist;
      h.push({ t: now, x: this.x, y: this.y, p: this._cumPred.x, q: this._cumPred.y });
      // Keep 3s of history: backlog-corrected sample instants can reach
      // ~1s into the past under tunnel queueing; the old 400ms/300-entry
      // window truncated them and corrupted gain/lag estimates.
      while (h.length > 2 && h[0].t < now - 3000) h.shift();
      if (h.length > 6000) h.splice(0, h.length - 6000);
    }

    // Lag-compensated target from an echo: the echo is host truth at
    // sample time (~now-25ms: publisher poll + HID/USBIP + network).
    // Predicted travel since then = _cumPred now minus _cumPred at the
    // sample instant (from history). target = truth-at-sample + that
    // travel. render() approaches the target exponentially, so NO part of
    // the echo path ever steps the arrow directly — this eliminates the
    // delayed-feedback ringing and echo-timing-jitter steps of the
    // previous per-echo correction schemes.
    _updateEchoTarget(nx, ny, now) {
      const ref = this._cumPredAt(now - this._lagMs);
      if (!ref) {
        this._target = { x: nx, y: ny };
        return;
      }
      const raw = {
        x: nx + (this._cumPred.x - ref.p),
        y: ny + (this._cumPred.y - ref.q),
      };
      const adj = { x: raw.x - this._warpOffset.x, y: raw.y - this._warpOffset.y };
      // Sudden truth jump while moving (>0.06 fraction ≈115px in one echo,
      // far beyond gain-error drift): a game cursor warp/recenter (common
      // in MSFS/COD menus and capture transitions) or the local user
      // grabbing the host mouse. Hold the predicted track instead of
      // yanking the arrow; the offset is kept until the next pause/snap
      // re-anchors to raw truth (idle branches zero it).
      if (this._target &&
          (Math.abs(adj.x - this._target.x) > 0.2 || Math.abs(adj.y - this._target.y) > 0.2)) {
        this._warpOffset.x += adj.x - this._target.x;
        this._warpOffset.y += adj.y - this._target.y;
        return;
      }
      // Per-echo target-delta clamp: genuine gain-error drift per echo is
      // tiny (<0.005 fraction even on hard flicks), while lag outliers
      // (echo arriving with a very different delay than estimated) would
      // jump the target by velocity*lagError (~0.1). Clamping the
      // correction component to 0.004/echo rejects those spikes; the
      // approach filter then spreads the remainder smoothly.
      if (this._target) {
        const lim = 0.004;
        adj.x = this._target.x + Math.max(-lim, Math.min(lim, adj.x - this._target.x));
        adj.y = this._target.y + Math.max(-lim, Math.min(lim, adj.y - this._target.y));
      }
      this._target = adj;
    }

    // Online pointer-gain learning (lock mode). Windows acceleration makes
    // the effective gain speed-dependent, so any scalar estimate diverges
    // while moving and echo corrections then drag the arrow to catch up.
    // For each echo interval, compare actual host travel (echo delta) with
    // predicted travel over the same sample window (_cumPred history,
    // lag-compensated) and scale the prediction gain toward the ratio.
    // Runs on every echo while moving (stale ones included, with
    // backlog-corrected sample instants); pauses and sign flips skip.
    _adaptGainFromEcho(nx, ny, now, relSeq) {
      const prev = this._gainPrevEcho;
      const backlogNow = this._echoBacklogMs || 0;
      this._gainPrevEcho = { t: now, x: nx, y: ny, backlog: backlogNow, relSeq: relSeq || 0 };
      const win = this._gainWindow || { sum: 0, count: 0 };
      const avgAbs = win.count > 0 ? win.sum / win.count : 0;
      this._gainWindow = { sum: 0, count: 0 };
      if (!prev) return;
      let predX = null;
      let predY = null;
      // Exact path: predicted travel between the two echo batch indices.
      if (relSeq && prev.relSeq && this._predBySeq) {
        const aSeq = this._predBySeq.get(relSeq);
        const bSeq = this._predBySeq.get(prev.relSeq);
        if (aSeq && bSeq) {
          predX = aSeq.x - bSeq.x;
          predY = aSeq.y - bSeq.y;
        }
      }
      if (predX === null) {
        // Fallback: sample instants corrected for transport backlog
        // (seq-derived): stale/burst echoes still yield correct travel.
        const lag = this._lagMs || 25;
        const aT = now - backlogNow - lag;
        const bT = prev.t - (prev.backlog || 0) - lag;
        const sampleDt = aT - bT;
        if (!(sampleDt >= 1 && sampleDt <= 120)) return;
        const a = this._cumPredAt(aT);
        const b = this._cumPredAt(bT);
        if (!a || !b) return;
        predX = a.p - b.p;
        predY = a.q - b.q;
      }
      const actX = nx - prev.x;
      const actY = ny - prev.y;
      const useX = Math.abs(predX) >= Math.abs(predY);
      const pred = useX ? predX : predY;
      const act = useX ? actX : actY;
      if (Math.abs(pred) < 0.003 || Math.sign(pred) !== Math.sign(act) || act === 0) return;
      const ratio = act / pred;
      if (!Number.isFinite(ratio) || ratio <= 0) return;
      const f = Math.max(0.9, Math.min(1.11, ratio));
      if (this._gainBuckets) {
        const bucket = avgAbs < 2 ? 'slow' : avgAbs < 8 ? 'mid' : avgAbs < 20 ? 'fast' : 'flick';
        const cur = this._gainBuckets[bucket] || this.pointerGain || 1;
        this._gainBuckets[bucket] = Math.max(0.02, Math.min(8, cur * Math.pow(f, 0.12)));
        this.pointerGain = this._gainBuckets.mid || this.pointerGain;
      } else {
        this.pointerGain = Math.max(0.02, Math.min(8, (this.pointerGain || 1) * Math.pow(f, 0.12)));
      }
    }

    // Cumulative prediction at a past instant (last history entry at or
    // before t; entries are chronological, scan from the recent end).
    _cumPredAt(t) {
      const hist = this._posHist;
      if (hist.length < 2) return null;
      for (let i = hist.length - 1; i >= 0; i -= 1) {
        if (hist[i].t <= t) return hist[i];
      }
      return hist[0];
    }

    // Score candidate lags by echo-interval prediction error and adopt a
    // clearly better one. For the correct lag, predicted travel between
    // the two sample instants matches the echo interval's true travel;
    // wrong lags misalign the windows and score worse — at any velocity.
    _updateLagEstimate(nx, ny, now) {
      const prev = this._prevEcho;
      this._prevEcho = { t: now, x: nx, y: ny };
      if (!prev || now - prev.t > 100) return;
      const errs = [];
      let minErr = Infinity;
      for (const lag of this._lagCandidates) {
        const a = this._cumPredAt(now - lag);
        const b = this._cumPredAt(prev.t - lag);
        if (!a || !b) { errs.push(null); continue; }
        const err = Math.abs((nx - prev.x) - (a.p - b.p)) + Math.abs((ny - prev.y) - (a.q - b.q));
        errs.push(err);
        if (err < minErr) minErr = err;
      }
      // No candidate fits this interval (gain-zone transition, teleport,
      // local grab): skip scoring rather than poison the estimate.
      if (!Number.isFinite(minErr) || minErr > 0.008) return;
      this._lagSamples += 1;
      this._lagCandidates.forEach((lag, i) => {
        const err = errs[i];
        if (err === null) return;
        const cur = this._lagScores.get(lag) || 0;
        this._lagScores.set(lag, this._lagSamples <= 2 ? err : cur * 0.88 + err * 0.12);
      });
      if (this._lagSamples >= 8) {
        let best = this._lagMs;
        let bestScore = Infinity;
        for (const lag of this._lagCandidates) {
          const s = this._lagScores.get(lag) ?? Infinity;
          if (s < bestScore) { best = lag; bestScore = s; }
        }
        const curScore = this._lagScores.get(this._lagMs) ?? Infinity;
        if (best !== this._lagMs && bestScore < curScore * 0.85) this._lagMs = best;
      }
    }

    setLocalPosition(clientX, clientY, overUi) {
      this.localOverUi = Boolean(overUi);
      if (this.localOverUi) {
        this._schedule();
        return;
      }
      const geometry = this._geometry();
      if (!geometry || geometry.contentWidth <= 0 || geometry.contentHeight <= 0) return;
      this.x = (clientX - geometry.contentX) / geometry.contentWidth;
      this.y = (clientY - geometry.contentY) / geometry.contentHeight;
      this.positionKnown = true;
      // Local absolute position is authoritative: restart echo tracking
      // here (pre-teleport history would poison lag compensation).
      this._warpOffset.x = 0;
      this._warpOffset.y = 0;
      this._target = { x: this.x, y: this.y };
      this._posHist.length = 0;
      this._cumPred.x = 0;
      this._cumPred.y = 0;
      this._echoAgree.n = 0;
      this._pushPosHist();
      this.lastLocalAt = performance.now();
      this._schedule();
    }

    addLocalDelta(dx, dy) {
      this.localOverUi = false;
      const geometry = this._geometry();
      if (!geometry || geometry.contentWidth <= 0 || geometry.contentHeight <= 0) return;
      // No pointer-gain scaling and no prediction: while the host cursor is
      // visible (the only time this overlay is drawn) the viewer sends this
      // exact fraction to the host as an ABSOLUTE placement, so one local
      // pixel of movement moves the host cursor one drawn pixel at any
      // speed. While the host cursor is hidden the overlay is hidden too and
      // untouched relative counts go to the game.
      const incX = (Number(dx) || 0) / geometry.contentWidth;
      const incY = (Number(dy) || 0) / geometry.contentHeight;
      this.x += incX;
      this.y += incY;
      this._cumPred.x += incX;
      this._cumPred.y += incY;
      if (this._target) {
        this._target.x += incX;
        this._target.y += incY;
      }
      // Clamp to the screen exactly like the host OS cursor: movement past
      // an edge is discarded, so reversing direction moves immediately.
      this.x = Math.max(0, Math.min(1, this.x));
      this.y = Math.max(0, Math.min(1, this.y));
      if (this._target) {
        this._target.x = Math.max(0, Math.min(1, this._target.x));
        this._target.y = Math.max(0, Math.min(1, this._target.y));
      }
      this._pushPosHist();
      this.positionKnown = true;
      this.lastLocalAt = performance.now();
      this._schedule();
    }

    resetRemoteCursorShape() {
      this._setShape(this.fallback);
      // A reset means the host is no longer publishing a cursor. Hide until a
      // fresh shape arrives; never leave a stale client arrow on screen.
      this.hostVisible = false;
      this.positionKnown = false;
      this.localOverUi = false;
      this.streaming = false;
      this._target = null;
      this._posHist.length = 0;
      this._cumPred.x = 0;
      this._cumPred.y = 0;
      this._warpOffset.x = 0;
      this._warpOffset.y = 0;
      if (this._hideTimer) { clearTimeout(this._hideTimer); this._hideTimer = null; }
      this.lastTransform = '';
      this._schedule();
    }

    /* --- geometry ------------------------------------------------------ */

    _view() {
      const canvas = this.canvas;
      if (!canvas) return null;
      const rect = canvas.getBoundingClientRect();
      const cw = canvas.width || 1920;
      const ch = canvas.height || 1080;
      if (!rect.width || !rect.height) return null;
      // The viewer sizes the canvas ELEMENT to the exact drawn-frame rect
      // (fitCanvasToStage: whole stage when aspects are close, centred
      // letterbox otherwise), so the element rect is the drawn rect in
      // both modes. No object-fit interpretation is involved — browsers
      // differ on object-fit handling for <canvas>, and mirroring the CSS
      // value here was a source of proportional left/right misalignment
      // whenever the browser rendered the canvas differently than the
      // computed style suggested.
      return {
        rect,
        scale: Math.min(rect.width / cw, rect.height / ch),
        drawWidth: rect.width,
        drawHeight: rect.height,
        left: rect.left,
        top: rect.top,
      };
    }

    _geometry() {
      // 16ms cache: _geometry() ran getBoundingClientRect on every pointer
      // event and forced synchronous layout under video load, bunching
      // input delivery. Layout cannot meaningfully change within a frame.
      const nowG = performance.now();
      if (this._geomCache && nowG - this._geomCacheAt < 16) return this._geomCache;
      const view = this._view();
      if (!view) return null;
      const canvas = this.canvas;
      const cfg = this.config || {
        sourceWidth: canvas?.width || 1920,
        sourceHeight: canvas?.height || 1080,
        contentMode: 'stretch',
      };
      const sourceWidth = Math.max(1, cfg.sourceWidth || canvas?.width || 1920);
      const sourceHeight = Math.max(1, cfg.sourceHeight || canvas?.height || 1080);

      if (cfg.contentMode === 'stretch') {
        // NVENC's scale_cuda path fills the encoded frame, even when the
        // source aspect differs. Map X and Y independently.
        const geom = {
          view,
          sourceWidth,
          sourceHeight,
          scaleX: view.drawWidth / sourceWidth,
          scaleY: view.drawHeight / sourceHeight,
          contentX: view.left,
          contentY: view.top,
          contentWidth: view.drawWidth,
          contentHeight: view.drawHeight,
        };
        this._geomCache = geom;
        this._geomCacheAt = nowG;
        return geom;
      }

      // Letterboxed output (CPU/QSV/MF or gfxcapture scale_aspect): the
      // content is centred inside the encoded frame. Work in frame
      // fractions first (content rect within the encoded frame, bars
      // included), then map that rect onto the drawn frame rect. This is
      // correct both when the viewer CSS letterboxes the frame (contain:
      // drawn rect preserves frame aspect) and when it stretches the frame
      // to fill the stage (fill: X/Y map independently) — the old code
      // assumed a uniform scale from the stage, which misplaced the cursor
      // in the fill case.
      const frameWidth = Math.max(1, cfg.outputWidth || canvas?.width || sourceWidth);
      const frameHeight = Math.max(1, cfg.outputHeight || canvas?.height || sourceHeight);
      const frameScale = Math.min(frameWidth / sourceWidth, frameHeight / sourceHeight);
      const contentFrameWidth = sourceWidth * frameScale;
      const contentFrameHeight = sourceHeight * frameScale;
      const contentWidth = (contentFrameWidth / frameWidth) * view.drawWidth;
      const contentHeight = (contentFrameHeight / frameHeight) * view.drawHeight;
      const geom = {
        view,
        sourceWidth,
        sourceHeight,
        scaleX: contentWidth / sourceWidth,
        scaleY: contentHeight / sourceHeight,
        contentX: view.left + ((frameWidth - contentFrameWidth) / 2 / frameWidth) * view.drawWidth,
        contentY: view.top + ((frameHeight - contentFrameHeight) / 2 / frameHeight) * view.drawHeight,
        contentWidth,
        contentHeight,
      };
      this._geomCache = geom;
      this._geomCacheAt = nowG;
      return geom;
    }

    /* --- render -------------------------------------------------------- */

    _shouldShow() {
      if (!this.streaming) return false;
      if (this.localOverUi) return false;
      // While Windows runs a window move/size loop the system cursor is glued
      // to the dragged window; drawing ours too shows a second, lagging copy.
      if (this.systemDragging) return false;
      if (!this.hostVisible) {
        // Failsafe: NO position reports at all for 1.5s while streaming
        // means the publisher/channel died mid-hide (e.g. cursor-shape.exe
        // exiting at a game-close transition). Show the arrow at its last
        // known position instead of leaving the viewer with no cursor
        // indefinitely. Normal game-hidden state keeps reporting
        // (visible=false, fresh lastRemoteAt) and stays hidden correctly.
        const stale = this.lastRemoteAt && performance.now() - this.lastRemoteAt > 1500;
        if (!stale) return false;
      }
      return true;
    }

    _schedule() {
      if (this.raf) return;
      this.raf = requestAnimationFrame(() => {
        this.raf = 0;
        this.render();
      });
    }

    render() {
      const image = this.image;
      if (!image) return;
      const show = this._shouldShow();
      if (!show) {
        if (image.style.visibility !== 'hidden') {
          image.style.visibility = 'hidden';
          image.style.opacity = '0';
          if (this.invert) {
            this.invert.style.visibility = 'hidden';
            this.invert.style.opacity = '0';
          }
        }
        return;
      }

      // Exponential approach to the echo target (tau=35ms): corrections
      // from lagged echoes are spread over ~100ms of frames instead of
      // stepping the arrow per echo. This is the anti-jitter/anti-ringing
      // core — the arrow's rendered position is a smooth function of both
      // prediction (instant, in addLocalDelta) and echo truth (filtered).
      const nowR = performance.now();
      if (this._target && this.positionKnown) {
        // Clamp dt to ~2 frames: after tab occlusion rAF stalls, and a
        // huge dt would make the approach jump in one frame on return.
        const dt = Math.min(34, Math.max(0, nowR - (this._lastRenderAt || nowR)));
        if (dt > 0) {
          // Fixed tau=30ms: measured best trade-off (matched movement is
          // pure prediction — approach is a no-op there; gain-zone flicks
          // lag transiently ~velocity*tau and settle on pause). Adaptive
          // tau variants introduced rate-switching irregularity.
          // Pointer-locked, use a much slower approach (tau 90ms, smaller
          // cap): echo corrections there must never read as jumps, while
          // prediction (addLocalDelta) still applies instantly on top.
          const tau = this.pointerLocked ? Math.max(this._approachTauMs || 30, 90) : (this._approachTauMs || 30);
          const f = 1 - Math.exp(-dt / tau);
          // Per-frame approach cap (~29px @1080p): when a clamped backlog
          // of corrections releases, the exponential step alone could move
          // the arrow tens of px in one frame (visible spike). Capping the
          // approach component (prediction still adds instantly on top)
          // spreads catch-up over a few frames at any refresh rate.
          const capStep = this.pointerLocked ? 0.006 : 0.015;
          const stepX = Math.max(-capStep, Math.min(capStep, (this._target.x - this.x) * f));
          const stepY = Math.max(-capStep, Math.min(capStep, (this._target.y - this.y) * f));
          this.x += stepX;
          this.y += stepY;
          const M = 0.012;
          this.x = Math.max(-M, Math.min(1 + M, this.x));
          this.y = Math.max(-M, Math.min(1 + M, this.y));
        }
      }
      this._lastRenderAt = nowR;

      const geometry = this._geometry();
      if (!geometry) return;
      const shape = this.shape || this.fallback;
      if (!this.positionKnown) {
        // No trustworthy position yet (right after a reset): hide rather
        // than teleporting the arrow to the screen centre.
        if (image.style.visibility !== 'hidden') {
          image.style.visibility = 'hidden';
          image.style.opacity = '0';
          if (this.invert) {
            this.invert.style.visibility = 'hidden';
            this.invert.style.opacity = '0';
          }
        }
        return;
      }

      const fixed = Boolean(shape.fixed);
      const scaleX = fixed ? 1 : geometry.scaleX;
      const scaleY = fixed ? 1 : geometry.scaleY;
      const width = Math.max(1, shape.width * scaleX);
      const height = Math.max(1, shape.height * scaleY);
      const hotX = shape.hotX * scaleX;
      const hotY = shape.hotY * scaleY;
      // Render position clamped to just past the edges: prediction state
      // stays unclamped (games recenter/warp and the arrow must track
      // through it), but the drawn arrow must never translate fully
      // off-stage — after a game exits, accumulated prediction can sit
      // far outside [0,1] and the cursor would simply be gone.
      const dxN = Math.max(0, Math.min(1, this.x));
      const dyN = Math.max(0, Math.min(1, this.y));
      const clientX = geometry.contentX + dxN * geometry.contentWidth;
      const clientY = geometry.contentY + dyN * geometry.contentHeight;
      // Cache the stage rect with the geometry window: reading it here forced
      // a synchronous layout on every rendered frame under video load.
      if (!this._stageRectCache || nowR - this._stageRectCacheAt >= 16) {
        this._stageRectCache = this.stage?.getBoundingClientRect() || { left: 0, top: 0 };
        this._stageRectCacheAt = nowR;
      }
      const stageRect = this._stageRectCache;
      const left = clientX - hotX - stageRect.left;
      const top = clientY - hotY - stageRect.top;

      const transform = `translate3d(${left.toFixed(3)}px, ${top.toFixed(3)}px, 0)`;
      const size = `${width.toFixed(3)}x${height.toFixed(3)}`;
      const invertSrc = shape.invertSrc || '';
      const hasInvert = Boolean(invertSrc && invertSrc !== EMPTY_SRC);

      if (transform !== this.lastTransform || size !== this.lastSize) {
        image.style.transform = transform;
        image.style.width = `${width.toFixed(3)}px`;
        image.style.height = `${height.toFixed(3)}px`;
        if (this.invert) {
          this.invert.style.transform = transform;
          this.invert.style.width = `${width.toFixed(3)}px`;
          this.invert.style.height = `${height.toFixed(3)}px`;
        }
        this.lastTransform = transform;
        this.lastSize = size;
      }

      if (image.style.visibility !== 'visible') image.style.visibility = 'visible';
      if (image.style.opacity !== '1') image.style.opacity = '1';
      image.style.display = 'block';

      if (this.invert) {
        if (hasInvert && this.invert.getAttribute('src') !== invertSrc) this.invert.src = invertSrc;
        this.invert.style.display = hasInvert ? 'block' : 'none';
        this.invert.style.visibility = hasInvert ? 'visible' : 'hidden';
        this.invert.style.opacity = hasInvert ? '1' : '0';
      }

      // Keep frames coming while the approach is still settling, so the
      // glide completes smoothly even if no further input/echo arrives.
      if (this._target && this.positionKnown &&
          (Math.abs(this._target.x - this.x) > 5e-5 || Math.abs(this._target.y - this.y) > 5e-5)) {
        this._schedule();
      }
    }

    renderCursorFrame() { this.render(); }

    status() {
      return {
        x: this.x,
        y: this.y,
        positionKnown: this.positionKnown,
        hostVisible: this.hostVisible,
        streaming: this.streaming,
        pointerLocked: this.pointerLocked,
        pointerGain: this.pointerGain,
        lastLocalAt: this.lastLocalAt,
        lastRemoteAt: this.lastRemoteAt,
        shape: {
          id: this.shape?.id,
          width: this.shape?.width,
          height: this.shape?.height,
          hotX: this.shape?.hotX,
          hotY: this.shape?.hotY,
          cursorType: this.shape?.cursorType,
        },
      };
    }
  }

  const overlay = new CursorOverlay();
  window.ScreenStreamCursor = overlay;

  // Compatibility aliases for the existing renderer/test harness.
  overlay.applyRemoteCursorShape = overlay.applyRemoteCursorShape.bind(overlay);
  overlay.applyRemoteCursorPosition = overlay.applyRemoteCursorPosition.bind(overlay);
  overlay.resetRemoteCursorShape = overlay.resetRemoteCursorShape.bind(overlay);
  overlay.renderCursorFrame = overlay.renderCursorFrame.bind(overlay);

  window.addEventListener('resize', () => {
    overlay.lastTransform = '';
    overlay.lastSize = '';
    overlay._schedule();
  });
})();
