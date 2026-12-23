'use strict';

const KIND = { SCREEN: 1, CAMERA: 2, MIC: 3, AUDIO: 4, INPUT: 5 };
const MAGIC_0 = 0x53;
const MAGIC_1 = 0x53;
const VERSION = 1;
const HEADER_SIZE = 16;
const TARGET_SAMPLE_RATE = 48000;

const $ = (id) => document.getElementById(id);
const dom = {
  stage: $('stage'),
  canvas: $('screenCanvas'),
  waiting: $('waiting'),
  waitingText: $('waitingText'),
  overlay: $('overlay'),
  overlayHost: $('overlayHost'),
  overlayError: $('overlayError'),
  code: $('codeInput'),
  name: $('nameInput'),
  transport: $('transportSelect'),
  connect: $('connectBtn'),
  secureNote: $('secureNote'),
  hostName: $('hostName'),
  connState: $('connState'),
  connDot: $('connDot'),
  transportBadge: $('transportBadge'),
  statResolution: $('statResolution'),
  statFps: $('statFps'),
  statBitrate: $('statBitrate'),
  statLatency: $('statLatency'),
  cursorLock: $('cursorLockBtn'),
  keyboard: $('keyboardBtn'),
  fullscreen: $('fullscreenBtn'),
  disconnect: $('disconnectBtn'),
  camera: $('cameraBtn'),
  mic: $('micBtn'),
  audio: $('audioBtn'),
  gamepad: $('gamepadBtn'),
  resolution: $('resolutionSelect'),
  bandwidth: $('bandwidthSelect'),
  micMeter: $('micMeter').querySelector('i'),
  controlHint: $('controlHint'),
  preview: $('cameraPreview'),
  toast: $('toast'),
  lanHint: $('lanHint'),
  lanHintGo: $('lanHintGo'),
  lanHintClose: $('lanHintClose'),
};

// No desynchronized: true here: it bypasses the compositor's vsync and tears
// visibly on a 60Hz stream. Vsync-aligned presentation costs at most a frame
// and is what kills the tearing.
const canvasContext = dom.canvas.getContext('2d', { alpha: false });

let ws = null;
let inputWs = null; // dedicated input-only socket (never queued behind relayed video)
let welcome = null;
// Cursor-drag coordination: the host flags real drags (window move/size loop
// or a captured drag). Combined with the held-button count so a late echo can
// never hide the mirrored cursor after release.
let heldButtons = 0;
let hostDragActive = false;
let connected = false;
let allowInput = true;
let inputEnabled = true;
let transport = 'websocket';
// Last measured viewer<->host ping RTT, sent with the health report so the
// host UI can show it per connected viewer.
let lastPingRtt = 0;
let pendingError = '';
let pingTimer = null;
let statsTimer = null;
let idleTimer = null;
let toastTimer = null;
let currentConfig = null;

let decoder = null;
let decoderCodec = '';
let decoderReady = false;
let decodeChain = Promise.resolve();
let decodeChainDepth = 0;
// Bumped on every codec reset. Units enqueued before a reset carry the old
// generation and skip themselves at decode time, which is what actually
// flushes a stale backlog after a reset (reassigning decodeChain never
// cancelled the already-chained units, and let two chains run the decoder
// concurrently with interleaved submissions).
let decodeGeneration = 0;
let needKeyframe = true;
let lastSps = null;
let decodeErrorShown = false;
let activeSource = 'ws';
let spliters = null;
// Video liveness: decode output is matched to the transport that submitted it
// so a P2P stream can be confirmed (or abandoned) without guessing. These also
// drive the watchdog that rebuilds a decoder stuck on a corrupt frame.
let lastDecodedAt = 0;
let lastVideoUnitAt = 0;
let lastVideoRecoveryAt = 0;
const submittedSources = [];
const submittedStamps = [];
// Content drops by reason: each one is a visible picture skip even when the
// present cadence stays 60fps (the counter can't see them). Diagnostics only.
const videoDrops = { age: 0, chain: 0, stale: 0, present: 0, other: 0 };
// Arrival vs presentation rate: a silent 30fps cap (display refresh,
// decode limit) reads as "60fps selected but feels like 30" with no
// explanation anywhere. Count what arrives and compare per second.
let arrivedThisSecond = 0;
let halfFpsStrikes = 0;
let halfFpsWarned = false;
// Host-side cadence, from the packet stamps themselves: distinguishes
// "the encoder really sends 30" from "60 arrives, viewer shows 30".
let lastUnitStamp = 0;
let stampGapSum = 0;
let stampGapCount = 0;

let p2p = null;
let lastP2PScreenAt = 0;
let p2pStartedAt = 0;
let p2pLastFrameAt = 0;
let p2pVideoConfirmed = false;
// HEVC negotiation: advertised only when this browser can decode it, and
// permanently disabled for the page if the real stream fails to configure.
let hevcSupported = null;
let hevcBlocked = false;
let camera = null;
let mic = null;

let framesThisSecond = 0;
let keyframes = 0;
let bytesThisSecond = 0;
let movePoint = null;
let lastPointer = null;
let keyState = new Set();
let cursorLockAuto = true;
let autoLockedByHost = false; // current pointer lock was requested by a host cursor-lock event
let hostUnlockTimer = null; // sustained host-unlock debounce (see 'cursor-lock' handler)
let resetInputState = () => {};

// Client-rendered cursor lives in src/renderer/cursor.js. It owns shape,
// hotspot, position prediction, visibility, and all cursor geometry.

function init() {
  const params = new URLSearchParams(location.search);
  const code = digits(params.get('code'));
  if (code) dom.code.value = formatCode(code);
  else dom.code.value = '';
  const urlTransport = params.get('transport');
  const urlName = params.get('name');
  if (['auto', 'p2p', 'websocket', 'tcp'].includes(urlTransport)) dom.transport.value = urlTransport;
  if (urlName) dom.name.value = String(urlName).slice(0, 40);
  // Static/CDN hosting (?ws=wss://host): the page is not served by the host,
  // so the PC's tunnel origin has to come from the URL. Same override the
  // site shell injects; ignored otherwise.
  const wsParam = params.get('ws');
  if (wsParam && /^wss?:\/\//i.test(wsParam)) window.SCREENSTREAM_WS_ORIGIN = wsParam.replace(/\/+$/, '');

  try {
    if (!urlName) dom.name.value = localStorage.getItem('screenstream.viewerName') || '';
    const savedTransport = localStorage.getItem('screenstream.transport');
    if (!['auto', 'p2p', 'websocket', 'tcp'].includes(urlTransport) && ['auto', 'p2p', 'websocket', 'tcp'].includes(savedTransport)) {
      dom.transport.value = savedTransport;
    }
    const savedBandwidth = localStorage.getItem('screenstream.bandwidth');
    if (savedBandwidth !== null && [...dom.bandwidth.options].some((option) => option.value === savedBandwidth)) dom.bandwidth.value = savedBandwidth;
  } catch {}

  if (!window.isSecureContext) {
    dom.secureNote.textContent = 'Camera and microphone are blocked on this HTTP page. Open the HTTPS link from the host window to use them.';
    dom.secureNote.classList.add('warn');
  }

  bindUi();
  bindInput();
  bindStageActivity();
  fitCanvasToStage();
  resetDecoder();

  statsTimer = setInterval(updateStats, 1000);
  setInterval(videoHealthCheck, 1000);
  window.addEventListener('beforeunload', () => {
    stopCamera();
    stopMic();
  });

  if (code.length === 6) {
    setTimeout(() => connect().catch((error) => showOverlayError(error.message)), 250);
  }
}

function bindUi() {
  dom.connect.addEventListener('click', () => connect().catch((error) => showOverlayError(error.message)));
  dom.code.addEventListener('input', () => {
    const value = digits(dom.code.value);
    dom.code.value = formatCode(value);
    dom.overlayError.classList.add('hidden');
  });
  dom.code.addEventListener('keydown', (event) => {
    if (event.key === 'Enter') connect().catch((error) => showOverlayError(error.message));
  });
  dom.name.addEventListener('keydown', (event) => {
    if (event.key === 'Enter') connect().catch((error) => showOverlayError(error.message));
  });
  dom.disconnect.addEventListener('click', () => disconnect(true));
  dom.fullscreen.addEventListener('click', toggleFullscreen);
  dom.lanHintGo?.addEventListener('click', () => {
    const url = dom.lanHint?.dataset.url;
    if (url) location.href = url;
  });
  dom.lanHintClose?.addEventListener('click', () => dom.lanHint?.classList.add('hidden'));
  const applyControlState = () => {
    dom.keyboard.textContent = inputEnabled ? 'Control: on' : 'Control: off';
    dom.keyboard.classList.toggle('active', inputEnabled);
    dom.keyboard.setAttribute('aria-pressed', String(inputEnabled));
    dom.stage.classList.toggle('controlling', inputEnabled && connected && allowInput);
  };
  dom.keyboard.addEventListener('click', () => {
    inputEnabled = !inputEnabled;
    applyControlState();
    toast(inputEnabled ? 'Mouse and keyboard control enabled.' : 'Mouse and keyboard control disabled.');
    if (!inputEnabled) { resetInputState(); sendJson({ type: 'input', event: { kind: 'release-all' } }); }
  });
  applyControlState();
  dom.cursorLock.addEventListener('click', () => toggleCursorLock());
  dom.camera.addEventListener('click', () => {
    if (camera) stopCamera();
    else startCamera().catch((error) => toast(error.message, true));
  });
  dom.mic.addEventListener('click', () => {
    if (mic) stopMic();
    else startMic().catch((error) => toast(error.message, true));
  });
  dom.audio?.addEventListener('click', () => toggleAudio());
  dom.gamepad?.addEventListener('click', () => {
    const on = window.ScreenStreamGamepad?.toggle?.() || false;
    dom.gamepad?.classList.toggle('on', on);
    toast(on ? 'Gamepad started.' : 'Gamepad stopped.');
  });
  dom.resolution?.addEventListener('change', () => applyResolution());
  dom.bandwidth?.addEventListener('change', () => {
    const value = dom.bandwidth.value;
    try { localStorage.setItem('screenstream.bandwidth', value); } catch {}
    sendJson({ type: 'bandwidth-request', maxrate: value });
  });
  document.addEventListener('fullscreenchange', () => {
    dom.fullscreen.textContent = document.fullscreenElement ? 'Exit fullscreen' : 'Fullscreen';
    fitCanvasToStage();
  });
  window.addEventListener('resize', () => fitCanvasToStage());
  // Return keyboard focus to the stage after a control-bar click, so Space/Enter
  // are forwarded to the host instead of re-activating the focused button.
  document.addEventListener('click', (event) => {
    const target = event.target;
    if (!(target instanceof Element)) return;
    const button = target.closest('.topbar button, .controlbar button');
    if (!button) return;
    try { button.blur(); } catch {}
    try { dom.stage.focus({ preventScroll: true }); } catch {}
  });
}

function bindStageActivity() {
  const wake = () => {
    dom.stage.classList.remove('idle');
    clearTimeout(idleTimer);
    if (connected) {
      idleTimer = setTimeout(() => {
        if (!dom.overlay.classList.contains('hidden')) return;
        dom.stage.classList.add('idle');
      }, 3200);
    }
  };
  window.addEventListener('mousemove', wake, { passive: true });
  window.addEventListener('pointerdown', wake, { passive: true });
  window.addEventListener('keydown', wake, { passive: true });
}

// HEVC decode capability probe (Chrome exposes HEVC hardware-only). The real
// codec string comes from the stream's SPS; this only decides whether to ask
// the host for HEVC at all.
async function probeHevc() {
  if (hevcBlocked) return false;
  if (hevcSupported !== null) return hevcSupported;
  hevcSupported = false;
  try {
    if (typeof VideoDecoder !== 'undefined') {
      const result = await VideoDecoder.isConfigSupported({
        codec: 'hvc1.1.6.L93.B0', codedWidth: 1920, codedHeight: 1080, optimizeForLatency: true,
      });
      hevcSupported = Boolean(result?.supported);
    }
  } catch {}
  return hevcSupported;
}

async function connect() {
  const code = digits(dom.code.value);
  if (code.length !== 6) {
    showOverlayError('Enter the six digit session code.');
    return;
  }
  pendingError = '';
  const name = dom.name.value.trim().slice(0, 40) || 'Guest';
  const transportChoice = dom.transport.value;
  const selectedTransport = transportChoice === 'tcp' ? 'websocket' : transportChoice;
  // Advertise HEVC only when this browser can actually decode it (Chrome
  // exposes it hardware-only): the host then encodes HEVC for viewers that
  // can, and keeps H.264 for everyone else.
  const hevc = await probeHevc();
  try {
    localStorage.setItem('screenstream.viewerName', name);
    localStorage.setItem('screenstream.transport', transportChoice);
  } catch {}

  disconnect(false);
  dom.overlayError.classList.add('hidden');
  dom.connect.disabled = true;
  dom.connect.textContent = 'Connecting';
  dom.waitingText.textContent = 'Connecting to the host';
  dom.waiting.classList.remove('hidden');
  dom.overlay.classList.add('hidden');
  setConnection('Connecting', 'warn');

  // The host's server is the relay endpoint. Normally that is this page's
  // own origin; when the site shell embeds the viewer it sets
  // window.SCREENSTREAM_WS_ORIGIN to the host origin (e.g.
  // 'wss://cam-y.tail3d5b15.ts.net') so the page stays on the site while
  // video/input flow directly to the PC.
  const scheme = location.protocol === 'https:' ? 'wss:' : 'ws:';
  const wsBase = window.SCREENSTREAM_WS_ORIGIN || `${scheme}//${location.host}`;
  const url = `${wsBase}/ws?role=viewer&code=${code}` +
    `&name=${encodeURIComponent(name)}&transport=${encodeURIComponent(selectedTransport)}` +
    `${hevc ? '&codec=hevc' : ''}`;

  try {
    ws = new WebSocket(url);
  } catch (error) {
    dom.connect.disabled = false;
    dom.connect.textContent = 'Connect';
    showOverlayError(error.message);
    throw error;
  }
  const socket = ws;
  ws.binaryType = 'arraybuffer';

  socket.onopen = () => {
    dom.connect.textContent = 'Connect';
    setConnection('Authenticating', 'warn');
    // Dedicated input socket on the same host (role=input): input frames
    // never sit behind relayed video in the proxy/browser send queue.
    try {
      if (inputWs) { try { inputWs.close(); } catch {} inputWs = null; }
      connectInputSocket(code);
    } catch {}
  };

  socket.onmessage = (event) => {
    if (typeof event.data === 'string') {
      let message;
      try { message = JSON.parse(event.data); } catch { return; }
      handleMessage(message);
    } else if (event.data instanceof ArrayBuffer) {
      handleBinary(new Uint8Array(event.data), 'ws');
    }
  };

  socket.onerror = () => {};

  socket.onclose = (event) => {
    if (ws !== socket) return;
    ws = null;
    connected = false;
    teardownP2P();
    stopCamera();
    stopMic();
    resetDecoder();
    dom.connect.disabled = false;
    dom.connect.textContent = 'Connect';
    dom.waiting.classList.add('hidden');
    dom.overlay.classList.remove('hidden');
    dom.overlayHost.textContent = welcome?.hostName ? `Host: ${welcome.hostName}` : 'Connect to a host';
    setConnection('Disconnected', 'err');
    const message = pendingError
      || (event.code === 4004 ? 'Incorrect session code.'
        : event.code === 4008 ? 'Too many attempts. Wait a minute and try again.'
          : event.code === 4005 ? 'The host ended the session.'
            : !event.wasClean ? 'The connection was lost.' : 'The host closed the session.');
    showOverlayError(message);
    pendingError = '';
  };
}

// Dedicated input socket with reconnect: if it dies mid-session (tunnel
// blip) input silently fell back to the video socket and stayed there,
// re-introducing the exact queueing this socket exists to avoid.
let inputWsRetry = 0;
let inputCode = '';
function connectInputSocket(code) {
  if (!ws || ws.readyState !== WebSocket.OPEN) return;
  inputCode = code;
  if (inputWs && (inputWs.readyState === WebSocket.OPEN || inputWs.readyState === WebSocket.CONNECTING)) return;
  const scheme = location.protocol === 'https:' ? 'wss:' : 'ws:';
  const wsBase = window.SCREENSTREAM_WS_ORIGIN || `${scheme}//${location.host}`;
  let iws;
  try { iws = new WebSocket(`${wsBase}/ws?role=input&code=${code}`); } catch { return; }
  inputWs = iws;
  iws.onopen = () => { inputWsRetry = 0; };
  iws.onerror = () => {};
  iws.onclose = () => {
    if (inputWs === iws) inputWs = null;
    if (!ws || ws.readyState !== WebSocket.OPEN) return;
    inputWsRetry += 1;
    const delay = Math.min(10000, 500 * (2 ** Math.min(inputWsRetry, 5)));
    setTimeout(() => connectInputSocket(code), delay);
  };
}

function disconnect(explicit) {
  if (inputWs) {
    try { inputWs.close(1000, 'viewer left'); } catch {}
    inputWs = null;
  }
  if (ws) {
    try { ws.close(1000, 'viewer left'); } catch {}
    ws = null;
  }
  connected = false;
  teardownP2P();
  stopCamera();
  stopMic();
  resetDecoder();
  if (pingTimer) clearInterval(pingTimer);
  pingTimer = null;
  clearTimeout(idleTimer);
  dom.stage.classList.remove('idle');
  dom.connect.disabled = false;
  dom.connect.textContent = 'Connect';
  dom.overlay.classList.remove('hidden');
  dom.waiting.classList.add('hidden');
  dom.hostName.textContent = 'ScreenStream';
  dom.overlayHost.textContent = 'Connect to a host';
  dom.secureNote.classList.toggle('warn', !window.isSecureContext);
  dom.transportBadge.textContent = 'TCP';
  dom.transportBadge.classList.remove('p2p');
  dom.statResolution.textContent = '--';
  dom.statFps.textContent = '0 fps';
  dom.statBitrate.textContent = '0 kbps';
  dom.statLatency.textContent = '-- ms';
  window.ScreenStreamCursor?.setStreaming?.(false);
  if (explicit) setConnection('Disconnected', 'err');
}

const PAGE_BUILD = '2026-12-17-cursor42';

function handleMessage(message) {
  switch (message.type) {
    case 'welcome': {
      // Auto-reload onto the host's viewer build if this page predates it:
      // an open tab otherwise keeps running stale cursor/video code.
      if (message.buildId && message.buildId !== PAGE_BUILD) {
        try {
          const key = 'ssBuildReloaded';
          if (sessionStorage.getItem(key) !== message.buildId) {
            sessionStorage.setItem(key, message.buildId);
            location.reload();
            return;
          }
        } catch {}
      }
      welcome = message;
      connected = true;
      allowInput = message.allowInput !== false;
      // Console hosts advertise no camera/mic support (Remote Play has no
      // camera tunnel and the RP helper has no mic uplink): remove the
      // buttons instead of letting them silently do nothing.
      const caps = message.capabilities || {};
      if (caps.camera === false) {
        if (camera) stopCamera();
        dom.camera.classList.add('hidden');
      } else {
        dom.camera.classList.remove('hidden');
      }
      if (caps.mic === false) {
        if (mic) stopMic();
        dom.mic.classList.add('hidden');
      } else {
        dom.mic.classList.remove('hidden');
      }
      dom.hostName.textContent = message.hostName || 'ScreenStream';
      dom.overlayHost.textContent = `Host: ${message.hostName || 'ScreenStream'}`;
      dom.hostName.textContent = message.hostName || 'ScreenStream';
      setConnection('Connected', 'on');
      dom.waitingText.textContent = 'Waiting for the host video';
      dom.waiting.classList.remove('hidden');
      dom.waiting.classList.remove('hidden');
      dom.overlay.classList.add('hidden');
      try { dom.stage.focus({ preventScroll: true }); } catch {}
      dom.transportBadge.textContent = 'TCP';
      dom.transportBadge.classList.remove('p2p');
      if (message.config) applyConfig(message.config);
      startPing();
      sendJson({ type: 'viewer-ready' });
      sendJson({ type: 'bandwidth-request', maxrate: dom.bandwidth?.value ?? '16M' });
      if (pingTimer) clearInterval(pingTimer);
      pingTimer = setInterval(() => sendJson({ type: 'ping', t: Date.now() }), 4000);
      break;
    }
    case 'pong':
      if (message.t) {
        lastPingRtt = Math.max(0, Date.now() - message.t);
        dom.statLatency.textContent = `${lastPingRtt} ms`;
      }
      break;
    case 'signal':
      handleSignal(message.data).catch(() => {});
      break;
    case 'transport':
      transport = message.transport;
      if (message.transport === 'p2p') {
        if (!p2pStartedAt) p2pStartedAt = Date.now();
        dom.transportBadge.textContent = 'P2P';
        dom.transportBadge.classList.add('p2p');
      } else {
        dom.transportBadge.textContent = 'TCP';
        dom.transportBadge.classList.remove('p2p');
        if (p2p) teardownP2P();
      }
      dom.connState.textContent = `Connected - ${dom.transportBadge.textContent}`;
      break;
    case 'lan-hint':
      // The host compared our public IP with its own: we share its network,
      // so its direct URL beats the tunnel. Offer, never force - camera and
      // mic need the HTTPS tunnel page.
      if (message.url && dom.lanHint) {
        dom.lanHint.dataset.url = message.url;
        dom.lanHint.classList.remove('hidden');
      }
      break;
    case 'config':
      if (message.config) applyConfig(message.config);
      break;
    case 'cursor-shape':
      window.ScreenStreamCursor?.applyRemoteCursorShape?.(message);
      break;
    case 'cursor-position':
      window.ScreenStreamCursor?.applyRemoteCursorPosition?.(message);
      if (typeof message.drag === 'boolean') {
        hostDragActive = message.drag;
        window.ScreenStreamCursor?.setSystemDragging?.(hostDragActive && heldButtons > 0);
      }
      break;
    case 'cursor-reset':
      window.ScreenStreamCursor?.resetRemoteCursorShape?.();
      break;
    case 'cursor-lock': {
      dom.stage.classList.toggle('host-cursor-locked', Boolean(message.locked));
      if (message.locked) {
        if (hostUnlockTimer) { clearTimeout(hostUnlockTimer); hostUnlockTimer = null; }
        if (cursorLockAuto && document.pointerLockElement !== dom.stage) {
          autoLockedByHost = true;
          requestStagePointerLock();
        }
      } else if (autoLockedByHost && document.pointerLockElement === dom.stage && !hostUnlockTimer) {
        // Host game released the cursor. If it STAYS released for 1.5s,
        // follow it out of pointer lock so the native cursor and chrome
        // come back instead of trapping the user with no visible cursor.
        // Brief menu flaps (cancelled by the next locked=true) don't trigger.
        hostUnlockTimer = setTimeout(() => {
          hostUnlockTimer = null;
          if (autoLockedByHost && document.pointerLockElement === dom.stage) document.exitPointerLock();
        }, 1500);
      }
      break;
    }
    case 'host-request':
      break;
    case 'error':
      pendingError = message.message || 'The host reported an error.';
      toast(pendingError, true);
      break;
    default:
      break;
  }
}

function startPing() {}

function applyResolution() {
  if (!dom.resolution) return;
  const value = dom.resolution.value;
  const [resPart, fpsPart] = value.split('@');
  const fps = 60; // 30 fps choice removed project-wide
  try { localStorage.setItem('screenstream.resolution', value); } catch {}
  if (resPart === 'native') {
    // Ask the host for its panel's physical size. Reusing the current encoded
    // size here (the old behaviour) meant "Native" could never move the
    // stream back up from a previously picked low resolution.
    sendJson({ type: 'resolution-request', native: true, width: 0, height: 0, fps });
    return;
  }
  const [w, h] = resPart.split('x').map(Number);
  if (!(Number.isFinite(w) && Number.isFinite(h) && w > 0 && h > 0)) return;
  sendJson({ type: 'resolution-request', width: w, height: h, fps });
}

// Size the canvas ELEMENT to the exact rect the frame should be drawn in,
// instead of delegating to CSS object-fit on a <canvas> (browsers differ on
// replaced-element handling for canvas, which silently desynced the picture
// from the cursor geometry in some viewers). When the stage aspect is close
// to the video aspect the drawn rect is the whole stage (no black bars,
// which made the picture look small/off to one side); when aspects differ a
// lot (e.g. a portrait phone) the rect is letterboxed and centred so the
// picture is not grotesquely stretched. The cursor overlay treats the canvas
// element rect as the drawn rect, so both stay in lockstep in every browser.
function fitCanvasToStage() {
  const canvas = dom.canvas;
  const stage = dom.stage;
  if (!canvas || !stage) return;
  const rect = stage.getBoundingClientRect();
  if (!rect.width || !rect.height) return;
  const vw = canvas.width || 1920;
  const vh = canvas.height || 1080;
  const ratio = (rect.width / rect.height) / (vw / vh);
  let dw;
  let dh;
  if (ratio >= 0.95 && ratio <= 1.053) {
    dw = rect.width;
    dh = rect.height;
  } else {
    const scale = Math.min(rect.width / vw, rect.height / vh);
    dw = vw * scale;
    dh = vh * scale;
  }
  canvas.style.width = `${dw.toFixed(2)}px`;
  canvas.style.height = `${dh.toFixed(2)}px`;
  canvas.style.left = `${((rect.width - dw) / 2).toFixed(2)}px`;
  canvas.style.top = `${((rect.height - dh) / 2).toFixed(2)}px`;
  canvas.style.right = 'auto';
  canvas.style.bottom = 'auto';
  canvas.style.objectFit = 'fill';
  window.ScreenStreamCursor?._schedule?.();
}

function applyConfig(config) {
  currentConfig = config || currentConfig;
  // Presentation interval comes from the host's real fps, never from measured
  // stamp gaps: dropped frames inflate gaps, which used to inflate the
  // interval (and with it the presenter lead) progressively until restart.
  const fps = Number(currentConfig?.fps) || 60;
  presentIntervalMs = Math.min(50, Math.max(8, 1000 / fps));
  if (config.width && config.height) {
    dom.statResolution.textContent = `${config.width}x${config.height}`;
  }
  if (config.fps) dom.statFps.textContent = `0 / ${config.fps} fps`;
  const badge = $('modeBadge');
  if (badge && config.width && config.height && config.fps) {
    badge.textContent = `${config.height >= 1000 ? Math.round(config.height / 100) / 10 + 'k' : config.height}p${config.fps}`;
  }
  // Keep the dropdown honest: the host keeps the last picked output across
  // viewers, so a reconnecting viewer would otherwise see 1920x1080 selected
  // while actually streaming at (say) 720p. Sync when the streamed size is a
  // standard option; snapped sizes simply leave the selection untouched.
  if (dom.resolution && config.width && config.height && config.fps) {
    const wanted = `${config.width}x${config.height}@${config.fps}`;
    if ([...dom.resolution.options].some((option) => option.value === wanted)) {
      dom.resolution.querySelector('option[data-host]')?.remove();
      dom.resolution.value = wanted;
    } else {
      // The host streams a size that is not a preset (snapped/odd panel size):
      // show the REAL value instead of leaving a stale preset selected. A
      // stale selection is why re-picking 60 fps sometimes did nothing - the
      // select's value never changed, so no change event was fired.
      let custom = dom.resolution.querySelector('option[data-host]');
      if (!custom) {
        custom = document.createElement('option');
        custom.dataset.host = '1';
        dom.resolution.appendChild(custom);
      }
      custom.value = wanted;
      custom.textContent = `${config.width}\u00d7${config.height} \u00b7 ${config.fps} fps (host)`;
      dom.resolution.value = wanted;
    }
  }
  window.ScreenStreamCursor?.applyConfig?.(currentConfig || {});
  fitCanvasToStage();
}

function handleBinary(bytes, source) {
  bytesThisSecond += bytes.byteLength;
  if (bytes.byteLength < HEADER_SIZE) return;
  if (bytes[0] !== MAGIC_0 || bytes[1] !== MAGIC_1 || bytes[2] !== VERSION) return;
  const kind = bytes[3];
  if (kind === KIND.AUDIO) {
    const timestamp = Number(new DataView(bytes.buffer, bytes.byteOffset + 8, 8).getBigInt64(0, true));
    handleAudio(timestamp, bytes.subarray(HEADER_SIZE));
    return;
  }
  if (kind !== KIND.SCREEN) return;
  // Packet header carries the host's send timestamp. feedScreen uses it
  // only relative to a per-source rolling baseline (see ageExcessMs), so
  // clock skew/transit cancel out and only queueing excess drops frames.
  const serverTimestampMs = Number(new DataView(bytes.buffer, bytes.byteOffset + 8, 8).getBigInt64(0, true));
  feedScreen(source, bytes.subarray(HEADER_SIZE), serverTimestampMs);
}

// Latency bound: displayed freshness is judged by AGE EXCESS over a
// per-source rolling baseline (minimum host-timestamp age seen in a 10s
// window), never by absolute cross-clock age. Absolute age conflates
// clock skew (any magnitude) and constant transit delay with genuine
// queueing backlog — dropping on it made skewed/distant viewers
// permanently black. Baseline-relative excess cancels skew+transit and
// measures only accumulated upstream queueing (encoder VBV, relay/P2P
// buffers, tunnel): that is the "2000ms delay" failure. Deltas past the
// bound are dropped and the codec reset once per episode (generation
// bump flushes queued stale units); keyframes always pass here — they
// are the resync point. Local queue age (decodeUnit waitedMs + chain
// depth) additionally guards bursts at this viewer itself.
const AGE_EXCESS_LIMIT_MS = 250;
// Console (embedded PS4) streams arrive with loss-shaped jitter and very
// long GOPs: shedding deltas at 250ms excess shatters reference chains
// and smears until the next IDR. Tolerate much more backlog there; the
// IDR recovery loop (decode-error/age triggers) bounds the damage.
const CONSOLE_AGE_EXCESS_LIMIT_MS = 1500;
let ageStateBySource = {};
const lastStampBySource = {};
function ageExcessMs(source, serverTimestampMs) {
  if (!serverTimestampMs) return 0;
  const now = Date.now();
  const age = now - serverTimestampMs;
  if (!Number.isFinite(age)) return 0;
  let st = ageStateBySource[source];
  if (!st) st = ageStateBySource[source] = { min: null, at: 0, episode: false };
  if (st.min === null || now - st.at > 10000) {
    st.min = age;
    st.at = now;
  } else if (age < st.min) {
    st.min = age;
  }
  return age - st.min;
}

function feedScreen(source, payload, serverTimestampMs = 0) {
  if (!spliters) resetDecoder();
  const splitter = spliters[source];
  if (!splitter) return;
  lastVideoUnitAt = Date.now();
  // Join watchdog: if we still need a keyframe 1s after units started
  // arriving, ask the host for one (long-GOP sources may not send IDR
  // for many seconds; seated viewers are unaffected after first frame).
  if (needKeyframe && Date.now() - lastDecodeForceKeyAt > 1000) {
    lastDecodeForceKeyAt = Date.now();
    sendJson({ type: 'force-keyframe' });
  }
  const units = splitter.push(payload);
  arrivedThisSecond += units.length;
  for (const unit of units) {
    unit.arrivedAt = Date.now();
    unit.stamp = serverTimestampMs || 0;
    if (serverTimestampMs) lastStampBySource[source] = serverTimestampMs;
    if (unit.stamp && lastUnitStamp && unit.stamp > lastUnitStamp && unit.stamp - lastUnitStamp < 500) {
      stampGapSum += unit.stamp - lastUnitStamp;
      stampGapCount += 1;
    }
    if (unit.stamp) lastUnitStamp = unit.stamp;
    // Harvest parameter sets from ANY unit (even ones we skip below):
    // mid-stream joiners depend on SPS/PPS re-emission to configure the
    // decoder before the next IDR arrives.
    if (unit.sps) lastSps = unit.sps;
    if (activeSource !== source) {
      if (!unit.key) { videoDrops.other += 1; continue; }
      activeSource = source;
      needKeyframe = true;
      presentEpoch = null;
      lastPresentStamp = 0;
    }
    if (!unit.key) {
      if (ageExcessMs(source, serverTimestampMs) > (currentConfig?.source === 'console' ? CONSOLE_AGE_EXCESS_LIMIT_MS : AGE_EXCESS_LIMIT_MS)) {
        const st = ageStateBySource[source];
        if (st && !st.episode) {
          st.episode = true;
          resetVideoCodec();
          sendJson({ type: 'force-keyframe' });
        }
        videoDrops.age += 1;
        continue;
      }
    } else {
      // Unlatch the age-excess episode only once the path has actually
      // recovered: a keyframe arriving WHILE still overloaded used to clear
      // the latch, so the next over-limit delta forced yet another IDR -
      // IDR churn sustaining the congestion. Decode errors and P2P gaps
      // still request keyframes independently.
      const st = ageStateBySource[source];
      if (st && ageExcessMs(source, serverTimestampMs) < AGE_EXCESS_LIMIT_MS * 0.5) st.episode = false;
    }
    if (needKeyframe && !unit.key) continue;
    // Bound the decode promise chain: during a post-stall burst the chain
    // can hold hundreds of units that would drain as seconds of stale
    // frames. Drop deltas beyond a small depth; the next keyframe (0.5s
    // GOP) resyncs.
    if (decodeChainDepth > 16 && !unit.key) { needKeyframe = true; decodeGeneration += 1; videoDrops.chain += 1; requestForceKeyframe(); continue; }
    needKeyframe = false;
    if (unit.key) keyframes += 1;
    decodeChainDepth += 1;
    const gen = decodeGeneration;
    decodeChain = decodeChain
      .then(() => decodeUnit(unit, source, gen))
      .catch((error) => handleDecodeError(error))
      .finally(() => { decodeChainDepth = Math.max(0, decodeChainDepth - 1); });
  }
}

async function decodeUnit(unit, source = activeSource, gen = decodeGeneration) {
  // A codec reset since this unit was enqueued invalidates it: the decoder
  // it was meant for is closed, and the next post-reset keyframe resyncs.
  // Generation flush (delta dropped upstream): queued deltas skip, but a
  // queued keyframe still decodes — it is independent of the dropped
  // references and is the resync point the flush is waiting for.
  if (gen !== decodeGeneration && !unit.key) return;
  // Re-check LOCAL queue age at decode time: units queued in the promise
  // chain during a burst may be seconds old by the time they actually
  // decode. Rendering them is the "huge lag, then back to normal" catch-up
  // after a stall. Keyframes are exempt at ANY queue depth: one frame's
  // decode cost is the resync point, and dropping a keyframe behind a
  // backlog trapped the viewer until the next natural GOP IDR (measured
  // post-spike 12-frames-then-freeze cycles). The presenter drops expired
  // frames by stamp after decode, so a late keyframe costs a decode, not
  // a stale picture.
  const waitedMs = unit.arrivedAt ? Date.now() - unit.arrivedAt : 0;
  if (waitedMs > 300 && !unit.key) {
    needKeyframe = true;
    videoDrops.stale += 1;
    // Flush the queued chain: deltas already enqueued behind this one
    // reference the frame we just dropped — decoding them renders
    // corruption (the post-spike distortion). Generation bump makes them
    // skip; queued keyframes still decode (see gen check above).
    decodeGeneration += 1;
    requestForceKeyframe();
    return;
  }
  if (unit.sps) lastSps = unit.sps;
  // Reconfigure whenever not ready (e.g. after a stale reset), not only on
  // null/codec-change — otherwise a reset decoder drops every unit forever.
  const unitCodec = unit.hevc ? hevcCodecFromSps(unit.sps || lastSps) : codecFromSps(unit.sps || lastSps);
  if (!decoder || !decoderReady || (unit.sps && unitCodec !== decoderCodec)) {
    const ok = await configureDecoder(unit);
    if (!ok) return;
  }
  if (gen !== decodeGeneration && !unit.key) return;
  if (!decoder || !decoderReady) return;
  // Backpressure (Chromium WebCodecs guidance): feed the decoder only when it
  // has room, waiting for 'dequeue' instead of piling chunks into its queue.
  // Short timeout guard (8ms, not 50ms): a missed dequeue event must not
  // quantize the decode cadence by up to a frame+ per unit under load.
  // Total wait is capped: if the decoder's output pool is starved (it stops
  // dequeuing when the app holds too many VideoFrames — e.g. presenter
  // stalled by an occluded tab), an unbounded wait traps the whole decode
  // chain behind this unit until the next GOP. Submitting anyway unblocks
  // the chain; the presenter discards expired frames by stamp.
  const dqWaitStart = Date.now();
  while (decoder && decoder.decodeQueueSize > 1 && Date.now() - dqWaitStart < 120) {
    await new Promise((resolve) => {
      const timer = setTimeout(resolve, 8);
      try {
        decoder.addEventListener('dequeue', () => { clearTimeout(timer); resolve(); }, { once: true });
      } catch { clearTimeout(timer); resolve(); }
    });
    if (gen !== decodeGeneration && !unit.key) return;
    if (!decoder || !decoderReady) return;
  }
  const chunk = new EncodedVideoChunk({
    type: unit.key ? 'key' : 'delta',
    timestamp: unit.timestamp,
    data: unit.data,
  });
  submittedSources.push(source);
  submittedStamps.push(unit.stamp || 0);
  try {
    decoder.decode(chunk);
  } catch (error) {
    submittedSources.pop();
    submittedStamps.pop();
    handleDecodeError(error);
    throw error;
  }
}

async function configureDecoder(unit) {
  if (typeof VideoDecoder === 'undefined') {
    toast('This browser does not support WebCodecs video decoding.', true);
    return false;
  }
  const hevc = Boolean(unit?.hevc);
  const sps = unit?.sps || lastSps;
  const codec = hevc ? hevcCodecFromSps(sps) : codecFromSps(sps);
  if (decoder && decoderCodec === codec && decoderReady) return true;

  dropPendingFrame();
  if (decoder) {
    try { decoder.close(); } catch {}
    decoder = null;
  }
  decoderReady = false;
  decoderCodec = codec;

  // HEVC: Chrome's platform decoder takes Annex-B directly (verified against
  // a real NVENC stream); the H.264-only avc.format hint must not be sent.
  const configs = hevc
    ? [{ codec, optimizeForLatency: true }]
    : [{ codec, optimizeForLatency: true, avc: { format: 'annexb' } }, { codec, optimizeForLatency: true }];
  for (const config of configs) {
    try {
      const support = await VideoDecoder.isConfigSupported(config);
      if (!support?.supported) continue;
      decoder = new VideoDecoder({
        output: onDecodedFrame,
        error: (error) => handleDecodeError(error),
      });
      decoder.configure(config);
      decoderReady = true;
      decodeErrorShown = false;
      return true;
    } catch {}
  }
  if (hevc) {
    // Advertised HEVC but the real stream cannot be decoded: reconnect once as
    // H.264 (the host restarts its encoder when the viewer set changes).
    hevcBlocked = true;
    toast('HEVC could not start in this browser. Reconnecting with H.264.', true);
    setTimeout(() => {
      disconnect(false);
      connect().catch(() => {});
    }, 600);
    return false;
  }
  toast(`This browser cannot decode ${codec}. Try a Chromium-based browser.`, true);
  return false;
}

// Decoded frames wait here for their vsync slot, presented on a clock mapped
// from host capture stamps (just over one frame interval ahead of arrival).
// Present-as-arrive passed network/encode jitter straight to the screen:
// with variable frame sizes (full-motion content) arrival intervals swing
// wide, which showed as repeat/drop judder even at a steady 60fps counter.
// The stamp clock absorbs that variance; a frame arriving well past its due
// slot is dropped (or the clock rebased, on a persistent step delay) instead
// of bursting through. Upstream age drops bound the queue; the max below is
// the final guard.
const presentQueue = [];
const PRESENT_QUEUE_MAX = 6;
let presentRafId = 0;
let presentWakeTimer = 0;
// Host-stamp -> local performance.now mapping. Differences only, so clock
// skew between machines cancels (same trick as ageExcessMs).
let presentEpoch = null; // {host0, local0}
let presentIntervalMs = 1000 / 60;
let lastPresentStamp = 0;
let presentEarlyStreak = 0;
let presentLateStreak = 0;
// Queue depth: sustained depth while idle is pure added latency (the frame
// is waiting for its slot, not for the network).
let presentQueueMax = 0;
let lastPresentWaitMs = 0; // queue delay of the most recent presented frame (diagnostics)
// Interaction window: shortly after local input, present frames as early as
// half an interval instead of waiting for their smoothed slot. The user is
// watching for the RESULT of their action, so responsiveness beats jitter
// absorption for that moment; idle viewing keeps full smoothing.
let inputActiveUntil = 0;

function dropPendingFrame() {
  presentEpoch = null;
  presentEarlyStreak = 0;
  presentLateStreak = 0;
  lastPresentStamp = 0;
  if (presentWakeTimer) { clearTimeout(presentWakeTimer); presentWakeTimer = 0; }
  if (presentRafId) { cancelAnimationFrame(presentRafId); presentRafId = 0; }
  while (presentQueue.length) {
    const item = presentQueue.shift();
    try { item.frame.close(); } catch {}
  }
}

function schedulePresent() {
  if (!presentRafId) presentRafId = requestAnimationFrame(presentPendingFrame);
  // rAF pauses entirely when the tab/window is occluded or hidden. Without
  // a fallback the presenter stops closing VideoFrames, the decoder's
  // output pool starves, and the decode chain traps until the next GOP —
  // the post-spike freeze cycle. A timer wake-up (throttled to ~1s in
  // hidden tabs, still enough to drain the pool) keeps frames moving; the
  // rAF path normally beats it by a wide margin when visible.
  if (!presentWakeTimer) {
    presentWakeTimer = setTimeout(() => {
      presentWakeTimer = 0;
      if (presentRafId) { cancelAnimationFrame(presentRafId); presentRafId = 0; }
      presentPendingFrame();
    }, 100);
  }
}

// Vsync-aligned presentation: decoded frames are presented only on the
// display refresh boundary (rAF). Drawing immediately in the decode callback
// presented frames at network/decode jitter times, mid-scanout - visible as
// tearing/judder on the viewer while the host (DWM vsync) looked clean.
function presentPendingFrame() {
  presentRafId = 0;
  if (presentWakeTimer) { clearTimeout(presentWakeTimer); presentWakeTimer = 0; }
  // Wait for the head frame's due slot when it is early; a late frame
  // presents at once. The clock NEVER moves later: rebasing on lateness used
  // to add the delay permanently (smooth but seconds-behind video after a
  // congestion blip) and oscillated against the recovery re-anchor. A
  // persistent early or late streak re-anchors the epoch to the live stream
  // instead, so smoothing resumes at the real cadence with a small lead.
  while (presentQueue.length) {
    const head = presentQueue[0];
    if (!head.stamp) break;
    const now = performance.now();
    // Never hold a frame to its due slot for long: an epoch gone wrong (or
    // a long occlusion) must not starve the decoder pool behind it.
    if (head.tArrive && now - head.tArrive > 1000) break;
    // Interaction (typing, clicking): present as soon as decoded, and keep
    // only one frame queued behind it. The user is waiting for the RESULT of
    // their action; jitter absorption is worth nothing in that moment, but a
    // burst must not fill the queue either - always show the newest picture.
    if (now < inputActiveUntil) {
      while (presentQueue.length > 2) {
        const stale = presentQueue.shift();
        try { stale.frame.close(); } catch {}
      }
      break;
    }
    // Backlog trim: a queue deeper than 3 is pure added delay - typically
    // one burst that never drains, because arrivals ~= presents keeps any
    // depth forever. Keep the newest frames and present now.
    if (presentQueue.length > 3) {
      while (presentQueue.length > 2) {
        const stale = presentQueue.shift();
        videoDrops.present += 1;
        try { stale.frame.close(); } catch {}
      }
      break;
    }
    if (!presentEpoch) {
      // Small lead: enough to cover ordinary jitter, small enough that idle
      // sessions are not permanently a frame or two behind (measured 32ms
      // idle vs 15ms while interacting with a 0.75-interval lead).
      const lead = Math.min(30, Math.max(6, presentIntervalMs * 0.25));
      presentEpoch = { host0: head.stamp, local0: now + lead };
    }
    const due = presentEpoch.local0 + (head.stamp - presentEpoch.host0);
    const lateMs = now - due;
    // Round to the NEAREST refresh, not the next one: waiting whenever lateMs
    // is even slightly negative added up to a full interval (~16ms) per frame
    // on average - pure latency for no smoothness gain (the frame is already
    // decoded; half an interval early is as close to its slot as half an
    // interval late).
    if (lateMs < -presentIntervalMs * 0.5) {
      // Every wait here means the frame is presented one refresh later,
      // exactly at its due time - and the NEXT frame lands in the same phase,
      // so waiting forever halves the present rate to 30fps with zero drops
      // and a shallow queue (nothing else notices). Three waits in a row
      // prove the clock is ahead of the stream: re-anchor instead.
      presentEarlyStreak += 1;
      if (presentEarlyStreak >= 3) {
        presentEarlyStreak = 0;
        presentEpoch = { host0: head.stamp, local0: now + Math.max(4, presentIntervalMs * 0.25) };
        if (presentEpoch.local0 + (head.stamp - presentEpoch.host0) > now) { schedulePresent(); return; }
      } else {
        schedulePresent();
        return;
      }
    } else {
      presentEarlyStreak = 0;
      // Persistent lateness (the path got slower): re-anchor with a small
      // lead so smoothing resumes at the real cadence instead of being lost
      // for the rest of the session. Never add more than half an interval.
      presentLateStreak = lateMs > presentIntervalMs ? presentLateStreak + 1 : 0;
      if (presentLateStreak >= 20) {
        presentLateStreak = 0;
        presentEpoch = { host0: head.stamp, local0: now + Math.min(20, Math.max(6, presentIntervalMs * 0.5)) };
      }
      if (lateMs > presentIntervalMs * 2.5 && presentQueue.length > 2) {
        const stale = presentQueue.shift();
        videoDrops.present += 1;
        try { stale.frame.close(); } catch {}
        continue;
      }
    }
    break;
  }
  const item = presentQueue.shift();
  if (!item) return;
  lastPresentWaitMs = item.tArrive ? Math.round(performance.now() - item.tArrive) : 0;
  const frame = item.frame;
  const source = item.source;
  try {
    if (source === 'p2p') {
      p2pLastFrameAt = Date.now();
      if (!p2pVideoConfirmed) {
        // The first P2P frame actually presented. Only now may the server
        // stop the WebSocket relay; until this point it is the safety net.
        p2pVideoConfirmed = true;
        sendJson({ type: 'p2p-video', active: true });
      }
    }
    if (dom.canvas.width !== frame.displayWidth || dom.canvas.height !== frame.displayHeight) {
      dom.canvas.width = frame.displayWidth || 1920;
      dom.canvas.height = frame.displayHeight || 1080;
      fitCanvasToStage();
      // DOM writes stay out of the steady-state per-frame path.
      dom.statResolution.textContent = `${dom.canvas.width}x${dom.canvas.height}`;
    }
    canvasContext.drawImage(frame, 0, 0, dom.canvas.width, dom.canvas.height);
    framesThisSecond += 1;
    if (!dom.waiting.classList.contains('hidden')) dom.waiting.classList.add('hidden');
  } finally {
    try { frame.close(); } catch {}
  }
  if (presentQueue.length) schedulePresent();
}

function onDecodedFrame(frame) {
  try {
    lastDecodedAt = Date.now();
    const source = submittedSources.shift() || activeSource;
    const stamp = submittedStamps.shift() || 0;
    if (stamp) lastPresentStamp = stamp;
    presentQueue.push({ frame, source, stamp, tArrive: performance.now() });
    presentQueueMax = Math.max(presentQueueMax, presentQueue.length);
    while (presentQueue.length > PRESENT_QUEUE_MAX) {
      const old = presentQueue.shift();
      videoDrops.present += 1;
      try { old.frame.close(); } catch {}
    }
    frame = null; // ownership transferred to the queue
    schedulePresent();
  } finally {
    if (frame) { try { frame.close(); } catch {} }
  }
}

let lastDecodeForceKeyAt = 0;
// Throttled force-IDR request shared by every "drop and resync" path, so a
// stale-drop sets needKeyframe AND gets its keyframe coming immediately
// instead of waiting for the join watchdog's 1s check.
function requestForceKeyframe(minGapMs = 400) {
  const now = Date.now();
  if (now - lastDecodeForceKeyAt > minGapMs) {
    lastDecodeForceKeyAt = now;
    try { sendJson({ type: 'force-keyframe' }); } catch {}
  }
}

function handleDecodeError(error) {
  resetVideoCodec();
  // Ask the host for a fresh IDR right away (throttled): without this the
  // viewer sits black until the next natural GOP keyframe, and for
  // long-GOP sources (embedded PS4) that is seconds of frozen garbage.
  requestForceKeyframe();
  if (!decodeErrorShown) {
    decodeErrorShown = true;
    toast(`Video decode paused: ${error?.message || 'waiting for a keyframe'}.`, true);
  }
}

// Rebuild the codec without touching transport/splitters. Keeps the current
// source selected; the next IDR resyncs. Bumping decodeGeneration makes
// every unit enqueued before this reset skip itself at decode time; the
// chain itself is left alone so submissions stay strictly sequential (and
// decodeChainDepth stays balanced via each unit's finally).
function resetVideoCodec() {
  decodeGeneration += 1;
  dropPendingFrame();
  needKeyframe = true;
  decoderReady = false;
  decoderCodec = '';
  submittedSources.length = 0;
  submittedStamps.length = 0;
  lastDecodedAt = Date.now();
  if (decoder) {
    try { decoder.close(); } catch {}
    decoder = null;
  }
}

function resetDecoder() {
  resetP2PReorder();
  resetVideoCodec();
  ageStateBySource = {};
  lastSps = null;
  activeSource = 'ws';
  p2pVideoConfirmed = false;
  p2pStartedAt = 0;
  p2pLastFrameAt = 0;
  spliters = { ws: new AnnexBSplitter(), p2p: new AnnexBSplitter() };
}

async function handleSignal(data) {
  if (!data) return;
  if (data.sdp && data.sdp.type === 'offer') {
    if (p2p && p2pVideoConfirmed) sendJson({ type: 'p2p-video', active: false });
    teardownP2P();
    const pc = new RTCPeerConnection({ iceServers: welcome?.iceServers || [] });
    p2p = { pc, screen: null, media: null, mediaOpen: false, input: null, inputOpen: false, pending: [] };

    pc.ondatachannel = (event) => {
      const channel = event.channel;
      channel.binaryType = 'arraybuffer';
      if (channel.label === 'screen') {
        p2p.screen = channel;
        channel.onmessage = (message) => {
          if (!(message.data instanceof ArrayBuffer)) return;
          const bytes = new Uint8Array(message.data);
          lastP2PScreenAt = Date.now();
          bytesThisSecond += bytes.byteLength;
          // Host prefixes each slice with 8-byte LE capture timestamp +
          // 4-byte LE sequence. The channel is unordered/unreliable
          // (maxRetransmits=0): slices may arrive out of order or not at
          // all, so they go through the reorder buffer (feedP2PSlice),
          // which reassembles the byte stream in sequence order and
          // skips lost slices after a short gap timeout (the resulting
          // corrupt AU triggers the existing decoder-error -> IDR resync).
          if (bytes.byteLength > 12) {
            const view = new DataView(bytes.buffer, bytes.byteOffset, 12);
            let stamp = 0;
            try {
              const candidate = Number(view.getBigInt64(0, true));
              const now = Date.now();
              if (candidate > 0 && candidate < now + 60000 && now - candidate < 3600000) stamp = candidate;
            } catch {}
            const seq = view.getUint32(8, true);
            feedP2PSlice(seq, bytes.subarray(12), stamp);
          }
        };
      } else if (channel.label === 'audio') {
        p2p.audio = channel;
        channel.binaryType = 'arraybuffer';
        channel.onmessage = (message) => {
          if (!(message.data instanceof ArrayBuffer)) return;
          handleBinary(new Uint8Array(message.data), 'p2p-audio');
        };
      } else if (channel.label === 'media') {
        p2p.media = channel;
        channel.onopen = () => { if (p2p) p2p.mediaOpen = true; };
        channel.onclose = () => { if (p2p) p2p.mediaOpen = false; };
      } else if (channel.label === 'input') {
        p2p.input = channel;
        channel.onopen = () => { if (p2p) p2p.inputOpen = true; };
        channel.onclose = () => { if (p2p) p2p.inputOpen = false; };
      }
    };

    pc.onicecandidate = (event) => {
      if (p2p?.pc !== pc) return; // stale peer from a previous negotiation
      if (event.candidate) sendSignal({ candidate: event.candidate.toJSON ? event.candidate.toJSON() : event.candidate });
    };
    pc.onconnectionstatechange = () => {
      // Identity guard: the 'closed' event of a torn-down pc is dispatched
      // asynchronously and could otherwise kill the NEW session that
      // replaced it (onP2PFailure acts on the global p2p).
      if (p2p?.pc !== pc) return;
      if (['failed', 'closed'].includes(pc.connectionState)) onP2PFailure();
    };

    await pc.setRemoteDescription(data.sdp);
    for (const candidate of p2p.pending.splice(0)) {
      try { await pc.addIceCandidate(candidate); } catch {}
    }
    const answer = await pc.createAnswer();
    await pc.setLocalDescription(answer);
    sendSignal({ sdp: pc.localDescription });
    return;
  }
  if (data.candidate) {
    if (!p2p) return;
    if (p2p.pc.remoteDescription) {
      try { await p2p.pc.addIceCandidate(data.candidate); } catch {}
    } else {
      p2p.pending.push(data.candidate);
    }
  }
}

function onP2PFailure() {
  if (!p2p) return;
  sendJson({ type: 'p2p-video', active: false });
  p2pVideoConfirmed = false;
  p2pStartedAt = 0;
  teardownP2P();
  transport = 'websocket';
  dom.transportBadge.textContent = 'TCP';
  dom.transportBadge.classList.remove('p2p');
  if (connected) toast('P2P is unavailable. Using the WebSocket relay.');
}

// P2P is only an optimization. The relay keeps sending until a P2P frame has
// actually been decoded on this viewer, so falling back is always seamless.
function fallbackToRelay(reason) {
  p2pVideoConfirmed = false;
  p2pStartedAt = 0;
  sendJson({ type: 'p2p-video', active: false });
  teardownP2P();
  transport = 'websocket';
  dom.transportBadge.textContent = 'TCP';
  dom.transportBadge.classList.remove('p2p');
  dom.connState.textContent = 'Connected - TCP';
  if (connected && reason) toast(reason);
}

function videoHealthCheck() {
  if (!connected) return;
  const now = Date.now();
  const receiving = lastVideoUnitAt && now - lastVideoUnitAt < 1500;

  // Receiving coded video but no decoded output: the decoder is stuck.
  if (receiving && now - lastDecodedAt > 1500 && now - lastVideoRecoveryAt > 2000) {
    lastVideoRecoveryAt = now;
    resetVideoCodec();
    requestForceKeyframe();
  }

  // P2P was selected but has not rendered a frame. Switch back before the
  // user is left looking at a black canvas with only the cursor moving. This
  // runs even when nothing at all is arriving, not just when frames are late.
  if (activeSource === 'p2p' && p2pStartedAt && now - p2pStartedAt > 3500) {
    const lastP2PFrame = p2pLastFrameAt || p2pStartedAt;
    if (now - lastP2PFrame > 3500) {
      fallbackToRelay('P2P video stalled; using the WebSocket relay.');
    }
  }
}

/* ---------- P2P slice reassembly (unordered channel) ----------
   The screen channel is unordered/unreliable (maxRetransmits=0): on lossy
   networks frames arrive without SCTP head-of-line stalls, at the cost of
   occasional missing slices. This buffer restores byte order per sequence
   and skips gaps after 75ms (the corrupt AU then triggers the existing
   decoder-error -> forced-IDR resync). Bounded: oldest slices drop when
   the buffer exceeds cap — never queue unboundedly. */
let p2pReorder = { next: null, buf: new Map(), gapTimer: null };
let p2pGaps = 0;
let p2pDroppedLate = 0;
let p2pGapLastForceAt = 0;

function resetP2PReorder() {
  if (p2pReorder.gapTimer) { clearTimeout(p2pReorder.gapTimer); p2pReorder.gapTimer = null; }
  p2pReorder = { next: null, buf: new Map(), gapTimer: null };
}

// A slice gap means every following frame references missing data, and the
// splitter is holding a partial AU cut across the hole. Freeze on the last
// good picture instead of rendering corruption: reset codec AND splitter
// (a partial AU can even carry an IDR header — decoding it renders garbage),
// then ask for an IDR. Shared by the gap timer and the buffer-overflow jump.
function onP2PGap() {
  p2pGaps += 1;
  if (spliters) spliters.p2p = new AnnexBSplitter();
  resetVideoCodec();
  const now = Date.now();
  if (now - p2pGapLastForceAt > 600) {
    p2pGapLastForceAt = now;
    try { sendJson({ type: 'force-keyframe' }); } catch {}
  }
}

function drainP2PReorder() {
  const R = p2pReorder;
  while (R.buf.has(R.next)) {
    const entry = R.buf.get(R.next);
    R.buf.delete(R.next);
    R.next += 1;
    feedScreen('p2p', entry.payload, entry.stamp);
  }
  if (R.buf.size && !R.gapTimer) {
    R.gapTimer = setTimeout(() => {
      R.gapTimer = null;
      if (!R.buf.size) return;
      let min = Infinity;
      for (const k of R.buf.keys()) if (k < min) min = k;
      if (min > R.next) {
        R.next = min;
        onP2PGap();
      }
      drainP2PReorder();
    }, 75);
  }
}

function feedP2PSlice(seq, payload, stamp) {
  const R = p2pReorder;
  if (R.next === null) R.next = seq;
  if (seq < R.next) { p2pDroppedLate += 1; return; }
  if (!R.buf.has(seq)) R.buf.set(seq, { payload, stamp });
  if (R.buf.size > 512) {
    // Overflow (session stall): jump to the oldest buffered slice. This is
    // a gap like any other — same freeze/resync treatment, or the slices
    // after the hole decode as corruption.
    let min = Infinity;
    for (const k of R.buf.keys()) if (k < min) min = k;
    R.next = min;
    onP2PGap();
  }
  drainP2PReorder();
}

function teardownP2P() {
  resetP2PReorder();
  p2pVideoConfirmed = false;
  p2pStartedAt = 0;
  p2pLastFrameAt = 0;
  lastP2PScreenAt = 0;
  if (!p2p) return;
  const current = p2p;
  p2p = null;
  try { current.screen?.close(); } catch {}
  try { current.media?.close(); } catch {}
  try { current.input?.close(); } catch {}
  try { current.pc?.close(); } catch {}
  activeSource = 'ws';
  if (spliters) spliters.p2p = new AnnexBSplitter();
}

function sendSignal(data) {
  sendJson({ type: 'signal', data });
}

function sendJson(message) {
  // Input travels on its own path, never queued behind relayed video:
  // P2P input channel first, then the dedicated input socket, then the
  // main socket as last resort. This is the WarpDesk separation that
  // stops tunnel/proxy batching from bursting mouse motion.
  if (message && message.type === 'input' && message.event) {
    inputActiveUntil = performance.now() + 600;
    // P2P input shares one SCTP association with video, but bypassing to the
    // relay too eagerly is worse than sharing: 64KB is ordinary pacing
    // backlog, and on a WAN the relay can have a much higher RTT than the
    // direct path. Only route around when the queue is near the shed cap
    // (real congestion), where input would otherwise wait behind video.
    const p2pCongested = (p2p?.screen?.bufferedAmount || 0) > 384 * 1024;
    if (p2p?.inputOpen && p2p.input?.readyState === 'open' && !p2pCongested) {
      try {
        p2p.input.send(pack(KIND.INPUT, new TextEncoder().encode(JSON.stringify(message.event))));
        return;
      } catch {}
    }
    if (inputWs && inputWs.readyState === WebSocket.OPEN) {
      // Input messages are tiny: any real backlog on this socket means it is
      // not draining (half-open connection after a tunnel/network drop, no
      // close event yet). It would silently swallow input until the browser
      // notices - rebuild it now instead.
      if ((inputWs.bufferedAmount || 0) > 64 * 1024 && inputCode) {
        try { inputWs.close(); } catch {}
        inputWs = null;
        connectInputSocket(inputCode);
      } else {
        try { inputWs.send(JSON.stringify(message)); return; } catch {}
      }
    }
  }
  if (ws && ws.readyState === WebSocket.OPEN) {
    try { ws.send(JSON.stringify(message)); } catch {}
  }
}

// Gamepad renderer (src/renderer/gamepad.js) reuses the viewer transport.
window.ScreenStreamSendJson = sendJson;

function sendMedia(kind, data) {
  const packet = pack(kind, data);
  if (p2p?.mediaOpen && p2p.media?.readyState === 'open') {
    try { p2p.media.send(packet); return; } catch {}
  }
  if (ws && ws.readyState === WebSocket.OPEN) {
    try { ws.send(packet); } catch {}
  }
}


/* ---------- Input ---------- */

function bindInput() {
  const canControl = () => connected && inputEnabled && allowInput && dom.overlay.classList.contains('hidden');
  window.ScreenStreamCanControl = canControl;
  // Clicks on viewer chrome (top bar, control bar, overlay) are local UI, not host input.
  // Without this guard the stage handler hijacks them with pointer lock, so buttons never receive clicks.
  const fromUi = (target) => {
    try {
      return target instanceof Element && Boolean(
        target.closest('.topbar, .controlbar, .overlay, button, input, select, textarea, label, a')
      );
    } catch { return false; }
  };

  // FPS look: coalesce raw pointer events (up to mouse polling rate) into one
  // summed delta per frame. Per-event packets arrive in bursts and spin the camera.
  let relDx = 0;
  let relDy = 0;
  let relSeq = 0;
  let relScheduled = false;
  let lockAcquiredAt = 0;
  // Pointer-lock delta spikes: browsers occasionally report a huge
  // movementX/Y (lock transitions, driver hiccups, DPI changes). A single
  // spike spins the camera for a frame - the "jumps when aiming" report.
  // Clamp to a bound relative to recent motion instead of dropping, so a
  // genuine fast flick still passes (a flick is many events; a spike is one).
  let relMagEma = 0;
  const filterRelDelta = (dx, dy) => {
    const mag = Math.abs(dx) + Math.abs(dy);
    if (!mag) return { dx, dy };
    const bound = Math.max(600, relMagEma * 12);
    if (relMagEma > 0 && mag > bound) {
      const scale = bound / mag;
      return { dx: dx * scale, dy: dy * scale };
    }
    relMagEma = relMagEma ? relMagEma * 0.95 + mag * 0.05 : mag;
    return { dx, dy };
  };
  const flushRel = () => {
    relScheduled = false;
    if (!relDx && !relDy) return;
    const overlay = window.ScreenStreamCursor;
    const geometry = overlay?._geometry?.();
    // Host cursor visible (desktop / menu / cursor-visible game): the local
    // virtual pointer is authoritative and the host cursor is placed
    // ABSOLUTELY at it. No prediction, no pointer gain, no acceleration -
    // the arrow and the real cursor are the same point at every speed, so
    // clicks always land exactly where the arrow is.
    if (overlay && overlay.usesAbsolutePlacement?.() && geometry) {
      relDx = 0;
      relDy = 0;
      const x = Math.max(0, Math.min(1, overlay.x));
      const y = Math.max(0, Math.min(1, overlay.y));
      sendJson({ type: 'input', event: { kind: 'mouse-move', x, y } });
      return;
    }
    // Host cursor hidden (game capture): send the raw mouse deltas
    // untouched. The game draws its own cursor/crosshair from these counts;
    // scaling them by the viewer window size made in-game sensitivity depend
    // on how big the viewer tab was.
    const dx = Math.max(-32767, Math.min(32767, relDx));
    const dy = Math.max(-32767, Math.min(32767, relDy));
    relDx = 0;
    relDy = 0;
    relSeq += 1;
    sendJson({ type: 'input', event: { kind: 'mouse-move-rel', dx, dy, seq: relSeq, t: Math.round(performance.now()) } });
  };
  const scheduleRelFlush = () => {
    if (relScheduled) return;
    relScheduled = true;
    // Microtask flush: batches everything that arrived in this task and sends
    // before the next one. The old 6ms timer (+rAF hedge) sat in the middle
    // of the input path for no batching benefit - pointer events are already
    // coalesced by the browser, and input has its own socket.
    queueMicrotask(flushRel);
  };

  // Absolute moves flush on a microtask (same as relative moves): measured
  // dispatch->send was 8-9ms under the old 8ms timer — the largest
  // viewer-side input delay. A microtask batches everything from this
  // task into one send without waiting for a timer or rAF, and cannot
  // bunch under decode load the way rAF did.
  let moveQueued = false;
  const flushAbsMove = () => {
    moveQueued = false;
    if (!movePoint) return;
    const point = movePoint;
    movePoint = null;
    sendJson({ type: 'input', event: { kind: 'mouse-move', x: point.x, y: point.y } });
  };

  dom.stage.addEventListener('pointermove', (event) => {
    // Draw locally first: the pointer must never wait for the host echo.
    const locked = document.pointerLockElement === dom.stage;
    // Sum coalesced events: browsers may deliver several raw samples as
    // one pointermove; using only the delivered event's movementX dropped
    // the intermediate deltas (host and arrow both under-moved, then
    // lurched on the next delivered event).
    let moveDX = event.movementX || 0;
    let moveDY = event.movementY || 0;
    if (locked && typeof event.getCoalescedEvents === 'function') {
      try {
        const coalesced = event.getCoalescedEvents();
        if (coalesced && coalesced.length > 1) {
          moveDX = 0;
          moveDY = 0;
          for (const ce of coalesced) {
            moveDX += ce.movementX || 0;
            moveDY += ce.movementY || 0;
          }
        }
      } catch {}
    }
    // Chromium emits one absurd spike movement on lock acquisition: drop
    // only that (huge first delta), not all movement for 150ms.
    const lockSpike = locked && lockAcquiredAt && performance.now() - lockAcquiredAt < 150 &&
      Math.abs(moveDX) + Math.abs(moveDY) > 250;
    // Every later spike (lock churn, driver hiccup) is clamped rather than
    // dropped, keeping the direction and a plausible magnitude.
    if (locked && !lockSpike) {
      const filtered = filterRelDelta(moveDX, moveDY);
      moveDX = filtered.dx;
      moveDY = filtered.dy;
    }
    const overlay = window.ScreenStreamCursor;
    if (overlay && !lockSpike) {
      if (locked) overlay.addLocalDelta(moveDX, moveDY);
      else overlay.setLocalPosition(event.clientX, event.clientY, fromUi(event.target));
    }

    if (fromUi(event.target)) return;
    if (!canControl()) return;
    if (locked) {
      if (lockSpike) return;
      relDx += moveDX;
      relDy += moveDY;
      if (relDx || relDy) scheduleRelFlush();
      return;
    }
    const point = normalizePoint(event);
    if (!point) return;
    movePoint = point;
    if (moveQueued) return;
    moveQueued = true;
    queueMicrotask(flushAbsMove);
  });

  // Button transitions go through one deduped sender shared by the Pointer
  // Events path and the compat mouse-events fallback below. Some engines
  // suppress pointerdown for a second button pressed while the first is
  // held ("can't click while holding right click"); mousedown still fires
  // there. When both families deliver, the Set makes the second a no-op.
  const buttonsSentDown = new Set();
  const sendButton = (button, down) => {
    const b = Number(button);
    if (!Number.isFinite(b)) return;
    if (down) {
      if (buttonsSentDown.has(b)) return;
      buttonsSentDown.add(b);
    } else {
      if (!buttonsSentDown.has(b)) return;
      buttonsSentDown.delete(b);
    }
    heldButtons = buttonsSentDown.size;
    // Release always restores the mirror, even if a late host echo still
    // claims a drag (that was the "hides after the drag ended" bug).
    if (!heldButtons) window.ScreenStreamCursor?.setSystemDragging?.(false);
    sendJson({ type: 'input', event: { kind: 'mouse-button', button: b, down: Boolean(down) } });
  };

  dom.stage.addEventListener('pointerdown', (event) => {
    if (fromUi(event.target)) return;
    if (!canControl()) return;
    event.preventDefault();
    dom.stage.focus({ preventScroll: true });
    try { dom.stage.setPointerCapture(event.pointerId); } catch {}
    lastPointer = event.pointerId;
    // Land the pending move BEFORE the button reaches the host. Absolute
    // moves are coalesced (rAF/50ms), so without this the button was sent
    // first and the click landed wherever the cursor had last been flushed
    // — behind the pointer during lateral movement. In lock mode, flush
    // the queued relative delta ahead of the button instead.
    if (document.pointerLockElement === dom.stage) {
      flushRel();
    } else {
      const point = normalizePoint(event);
      if (point) sendJson({ type: 'input', event: { kind: 'mouse-move', x: point.x, y: point.y } });
      // The exact click point was just sent; cancel any queued coalesced move
      // so its microtask cannot resend a stale point after the button.
      movePoint = null;
      moveQueued = false;
    }
    // Click-to-lock always (user preference): clicking the video enters
    // pointer lock so the chrome hides and the stream goes fullscreen-
    // immersive, in games and on the desktop alike. Desktop absolute
    // movement before the click (and after Esc) is unaffected.
    if (document.pointerLockElement !== dom.stage && cursorLockAuto) {
      requestStagePointerLock();
    }
    sendButton(event.button, true);
  });

  const release = (event) => {
    // A button we sent down must always get its up, even if control state
    // changed mid-hold (lock exit, overlay) — otherwise it sticks on host.
    if (!canControl() && !lastPointer && !buttonsSentDown.has(Number(event.button))) return;
    event.preventDefault();
    // Flush any pending move ahead of button-up so drags drop at the
    // release point, not at the last coalesced position.
    if (document.pointerLockElement === dom.stage) flushRel();
    else flushAbsMove();
    sendButton(event.button, false);
    if (lastPointer === event.pointerId) lastPointer = null;
  };
  dom.stage.addEventListener('pointerup', release);

  // Compat-event fallback (see sendButton note): same move-then-button
  // ordering as the pointer path, deduped against it.
  dom.stage.addEventListener('mousedown', (event) => {
    if (fromUi(event.target)) return;
    if (!canControl()) return;
    event.preventDefault();
    if (document.pointerLockElement === dom.stage) {
      flushRel();
    } else {
      const point = normalizePoint(event);
      if (point) sendJson({ type: 'input', event: { kind: 'mouse-move', x: point.x, y: point.y } });
      // The exact click point was just sent; cancel any queued coalesced move
      // so its microtask cannot resend a stale point after the button.
      movePoint = null;
      moveQueued = false;
    }
    sendButton(event.button, true);
  });
  dom.stage.addEventListener('mouseup', (event) => {
    if (!canControl() && !buttonsSentDown.has(Number(event.button))) return;
    if (document.pointerLockElement === dom.stage) flushRel();
    else flushAbsMove();
    sendButton(event.button, false);
  });

  dom.stage.addEventListener('contextmenu', (event) => event.preventDefault());

  dom.stage.addEventListener('wheel', (event) => {
    if (fromUi(event.target)) return;
    if (!canControl()) return;
    event.preventDefault();
    sendJson({
      type: 'input',
      event: { kind: 'wheel', deltaY: event.deltaY, deltaX: event.deltaX },
    });
  }, { passive: false });

  const MODIFIER_NAME = { Control: 'ctrl', Shift: 'shift', Alt: 'alt', Meta: 'meta' };
  const MODIFIER_CODE = { ctrl: 'ControlLeft', shift: 'ShiftLeft', alt: 'AltLeft', meta: 'MetaLeft' };
  const modState = { ctrl: false, shift: false, alt: false, meta: false };

  const emitKey = (code, down, repeat) => {
    if (down) {
      if (!keyState.has(code)) keyState.add(code);
    } else {
      keyState.delete(code);
    }
    sendJson({ type: 'input', event: { kind: 'key', code, down, repeat: Boolean(repeat) } });
    // Console sessions also route the keyboard to the virtual gamepad, so
    // the PS4 can be driven by keyboard while Chiaki is tucked away. PC
    // hosts ignore it, so don't pay a second message per keystroke there.
    if (currentConfig?.source === 'console') {
      sendJson({ type: 'keyboard', code, down: Boolean(down) });
    }
  };

  // Some browsers/targets report a held modifier only as ctrlKey/shiftKey/altKey/metaKey
  // on the letter event, with no standalone modifier keydown. Reconcile both directions.
  const syncModifiers = (event) => {
    const held = { ctrl: !!event.ctrlKey, shift: !!event.shiftKey, alt: !!event.altKey, meta: !!event.metaKey };
    for (const name of Object.keys(held)) {
      if (held[name] && !modState[name]) {
        modState[name] = true;
        emitKey(MODIFIER_CODE[name], true, false);
      } else if (!held[name] && modState[name]) {
        modState[name] = false;
        emitKey(MODIFIER_CODE[name], false, false);
      }
    }
  };

  const resetModifiers = () => {
    for (const name of Object.keys(modState)) {
      if (modState[name]) emitKey(MODIFIER_CODE[name], false, false);
      modState[name] = false;
    }
  };
  resetInputState = () => { keyState.clear(); resetModifiers(); buttonsSentDown.clear(); heldButtons = 0; window.ScreenStreamCursor?.setSystemDragging?.(false); sendJson({ type: 'keyboard-clear' }); };

  const forwardKey = (event, down) => {
    if (!canControl()) return false;
    if (event.isComposing) return false;
    const locked = document.pointerLockElement === dom.stage;
    if (!locked && isTypingTarget(event.target)) return false;
    const resolved = resolveKeyCode(event);
    if (resolved === 'F11') return false; // allow browser fullscreen
    if (resolved === 'F12') return false; // allow devtools
    if (!resolved) return false;
    const code = resolved;
    const modifier = MODIFIER_NAME[event.key];
    if (modifier) {
      modState[modifier] = down;
      emitKey(code, down, event.repeat);
    } else if (down) {
      syncModifiers(event);
      emitKey(code, true, event.repeat);
    } else {
      emitKey(code, false, false);
      syncModifiers(event);
    }
    if (code !== 'Escape') event.preventDefault();
    return true;
  };

  window.addEventListener('keydown', (event) => { forwardKey(event, true); });
  window.addEventListener('keyup', (event) => { forwardKey(event, false); });

  document.addEventListener('visibilitychange', () => {
    if (document.hidden) { flushAbsMove(); flushRel(); }
  });

  window.addEventListener('blur', () => {
    if (!connected) return;
    flushRel();
    keyState.clear();
    resetModifiers();
    sendJson({ type: 'input', event: { kind: 'release-all' } });
    buttonsSentDown.clear();
    sendJson({ type: 'keyboard-clear' });
  });

  document.addEventListener('pointerlockchange', () => {
    const locked = document.pointerLockElement === dom.stage;
    lockAcquiredAt = locked ? performance.now() : 0;
    window.ScreenStreamCursor?.setPointerLocked?.(locked);
    if (!locked) {
      autoLockedByHost = false;
      if (hostUnlockTimer) { clearTimeout(hostUnlockTimer); hostUnlockTimer = null; }
      flushRel();
      // Lock exit mid-hold (Esc while ADS): release held buttons on host.
      for (const b of [...buttonsSentDown]) sendButton(b, false);
    }
    dom.stage.classList.toggle('cursor-locked', locked);
    // Unlock: chrome fades back immediately AND gets a fresh idle window
    // (don't stay idle-hidden until the next mousemove, and don't let a
    // stale pre-lock timer re-hide it moments later — the user released
    // specifically to use the controls).
    if (!locked) {
      dom.stage.classList.remove('idle');
      clearTimeout(idleTimer);
      idleTimer = setTimeout(() => {
        if (!dom.overlay.classList.contains('hidden')) return;
        dom.stage.classList.add('idle');
      }, 3200);
    }
    dom.cursorLock.classList.toggle('active', locked);
    dom.cursorLock.textContent = locked ? 'Cursor locked' : 'Cursor lock';
    dom.controlHint.textContent = locked
      ? 'Cursor locked - press Esc to release, then use the top bar.'
      : 'Click the video, then use the remote mouse and keyboard.';
    if (!locked) { resetModifiers(); sendJson({ type: 'input', event: { kind: 'release-all' } }); sendJson({ type: 'keyboard-clear' }); }
    else toast('Cursor locked. Press Esc to release.');
  });
  document.addEventListener('pointerlockerror', () => toast('Cursor lock could not start.', true));
}

// Lock mode is relative input. Ask for unadjusted (raw) movement so the
// viewer's own Windows pointer speed/acceleration is not baked into the
// deltas before they are sent: the host applies the game's sensitivity (or,
// for a visible host cursor, the viewer places it absolutely). Falls back to
// ordinary pointer lock on browsers without unadjustedMovement.
function requestStagePointerLock() {
  const el = dom.stage;
  try {
    const request = el.requestPointerLock({ unadjustedMovement: true });
    if (request && typeof request.catch === 'function') {
      request.catch(() => {
        try { const fallback = el.requestPointerLock(); if (fallback && fallback.catch) fallback.catch(() => {}); } catch {}
      });
    }
  } catch {
    try { const fallback = el.requestPointerLock(); if (fallback && fallback.catch) fallback.catch(() => {}); } catch {}
  }
}

function toggleCursorLock() {
  if (document.pointerLockElement === dom.stage) {
    document.exitPointerLock();
    return;
  }
  if (!connected || !inputEnabled || !allowInput) { toast('Enable control first.', true); return; }
  requestStagePointerLock();
}

function normalizePoint(event) {
  // The host expects a fraction across the *source* picture, not across the
  // encoded frame. In fit/letterbox mode the encoded frame contains black
  // bars, so mapping over the full frame placed the host cursor at the wrong
  // spot (the overlay then snapped away from the local mouse). Use the same
  // content rectangle the cursor overlay uses.
  const overlay = window.ScreenStreamCursor;
  const geometry = overlay?._geometry?.();
  if (geometry && geometry.contentWidth > 0 && geometry.contentHeight > 0) {
    return {
      x: Math.min(1, Math.max(0, (event.clientX - geometry.contentX) / geometry.contentWidth)),
      y: Math.min(1, Math.max(0, (event.clientY - geometry.contentY) / geometry.contentHeight)),
    };
  }
  const rect = dom.canvas.getBoundingClientRect();
  if (!rect.width || !rect.height) return null;
  // fitCanvasToStage sizes the canvas element itself to the drawn-frame
  // rect, so the element rect IS the drawn rect (fill or letterboxed).
  const dw = rect.width;
  const dh = rect.height;
  const ox = rect.left;
  const oy = rect.top;
  const x = (event.clientX - ox) / dw;
  const y = (event.clientY - oy) / dh;
  return {
    x: Math.min(1, Math.max(0, x)),
    y: Math.min(1, Math.max(0, y)),
  };
}

function isTypingTarget(target) {
  if (!target) return false;
  const tag = target.tagName;
  return tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || target.isContentEditable;
}

// Some browsers and embedded webviews omit KeyboardEvent.code. Derive an equivalent
// code from key/keyCode so keys are never silently dropped.
const KEY_NAME_FALLBACK = {
  ' ': 'Space', Spacebar: 'Space', Escape: 'Escape', Esc: 'Escape', Enter: 'Enter',
  Tab: 'Tab', Backspace: 'Backspace', Delete: 'Delete', Insert: 'Insert',
  Home: 'Home', End: 'End', PageUp: 'PageUp', PageDown: 'PageDown',
  ArrowUp: 'ArrowUp', ArrowDown: 'ArrowDown', ArrowLeft: 'ArrowLeft', ArrowRight: 'ArrowRight',
  '-': 'Minus', '=': 'Equal', '[': 'BracketLeft', ']': 'BracketRight', '\\': 'Backslash',
  ';': 'Semicolon', "'": 'Quote', '`': 'Backquote', ',': 'Comma', '.': 'Period', '/': 'Slash',
  Control: 'ControlLeft', Shift: 'ShiftLeft', Alt: 'AltLeft', Meta: 'MetaLeft',
};
const KEYCODE_FALLBACK = {
  8: 'Backspace', 9: 'Tab', 13: 'Enter', 16: 'ShiftLeft', 17: 'ControlLeft', 18: 'AltLeft',
  27: 'Escape', 32: 'Space', 33: 'PageUp', 34: 'PageDown', 35: 'End', 36: 'Home',
  37: 'ArrowLeft', 38: 'ArrowUp', 39: 'ArrowRight', 40: 'ArrowDown', 45: 'Insert', 46: 'Delete',
  91: 'MetaLeft', 92: 'MetaRight',
};

function resolveKeyCode(event) {
  const raw = typeof event.code === 'string' ? event.code : '';
  if (raw && raw !== 'Unidentified') return raw;
  const key = typeof event.key === 'string' ? event.key : '';
  if (key && key !== 'Unidentified' && key !== 'Dead') {
    if (key.length === 1) {
      if (/[a-zA-Z]/.test(key)) return `Key${key.toUpperCase()}`;
      if (/[0-9]/.test(key)) return `Digit${key}`;
    }
    if (/^F([1-9]|1[0-9]|2[0-4])$/.test(key)) return key;
    if (key === 'Control' || key === 'Shift' || key === 'Alt' || key === 'Meta') {
      return event.location === 2 ? `${key}Right` : `${key}Left`;
    }
    if (KEY_NAME_FALLBACK[key]) return KEY_NAME_FALLBACK[key];
  }
  return KEYCODE_FALLBACK[event.keyCode] || '';
}

/* ---------- Camera ---------- */

async function startCamera() {
  if (!window.isSecureContext) {
    throw new Error('Camera requires the HTTPS link. Open the secure URL shown in the host window.');
  }
  if (camera) return;
  if (typeof VideoEncoder === 'undefined') {
    throw new Error('This browser cannot encode H.264 video. Use a current Chromium-based browser.');
  }

  const stream = await navigator.mediaDevices.getUserMedia({
    video: {
      width: { ideal: 1280 },
      height: { ideal: 720 },
      frameRate: { ideal: 30, max: 30 },
    },
    audio: false,
  });

  const track = stream.getVideoTracks()[0];
  const settings = track.getSettings();
  const width = even(settings.width || 1280);
  const height = even(settings.height || 720);
  const fps = Math.max(1, Math.min(30, Math.round(settings.frameRate || 30)));

  const config = await pickEncoderConfig(width, height, fps);
  if (!config) {
    stream.getTracks().forEach((item) => item.stop());
    throw new Error('No supported H.264 encoder profile was found in this browser.');
  }

  const encoder = new VideoEncoder({
    output: (chunk) => {
      if (!camera || camera.encoder !== encoder) return;
      const data = new Uint8Array(chunk.byteLength);
      chunk.copyTo(data);
      sendMedia(KIND.CAMERA, data);
    },
    error: (error) => {
      toast(`Camera encoder stopped: ${error.message}`, true);
      stopCamera();
    },
  });
  encoder.configure({ ...config, latencyMode: 'realtime' });

  camera = {
    stream,
    track,
    encoder,
    width,
    height,
    fps,
    frameIndex: 0,
    stopped: false,
    reader: null,
    timer: null,
    canvasFallback: null,
  };

  dom.preview.srcObject = stream;
  dom.preview.classList.add('on');
  dom.preview.play().catch(() => {});
  dom.camera.classList.add('on');
  sendJson({ type: 'camera-info', width, height, fps });
  toast(`Camera started at ${width}x${height}.`);

  if ('MediaStreamTrackProcessor' in window) {
    try {
      const processor = new MediaStreamTrackProcessor({ track });
      const reader = processor.readable.getReader();
      camera.reader = reader;
      (async () => {
        while (camera && !camera.stopped) {
          const { value, done } = await reader.read();
          if (done || !value) break;
          encodeCameraFrame(value);
        }
      })().catch(() => {});
      return;
    } catch {}
  }

  const video = document.createElement('video');
  video.muted = true;
  video.playsInline = true;
  video.srcObject = stream;
  await video.play().catch(() => {});
  const fallbackCanvas = document.createElement('canvas');
  fallbackCanvas.width = width;
  fallbackCanvas.height = height;
  const context = fallbackCanvas.getContext('2d', { alpha: false });
  camera.canvasFallback = { video, canvas: fallbackCanvas };
  camera.timer = setInterval(() => {
    if (!camera || camera.stopped) return;
    if (video.readyState < 2) return;
    context.drawImage(video, 0, 0, width, height);
    try {
      const frame = new VideoFrame(fallbackCanvas, { timestamp: performance.now() * 1000 });
      encodeCameraFrame(frame);
    } catch {}
  }, Math.max(15, Math.round(1000 / fps)));
}

function encodeCameraFrame(frame) {
  if (!camera || camera.stopped) {
    frame.close();
    return;
  }
  try {
    if (camera.encoder.encodeQueueSize > 2) {
      frame.close();
      return;
    }
    const keyFrame = camera.frameIndex % Math.max(1, camera.fps * 2) === 0;
    camera.frameIndex += 1;
    camera.encoder.encode(frame, { keyFrame });
  } finally {
    frame.close();
  }
}

function stopCamera() {
  const current = camera;
  camera = null;
  if (!current) return;
  current.stopped = true;
  if (current.timer) clearInterval(current.timer);
  if (current.reader) {
    try { current.reader.cancel(); } catch {}
  }
  try { current.encoder.close(); } catch {}
  try { current.stream.getTracks().forEach((track) => track.stop()); } catch {}
  dom.preview.srcObject = null;
  dom.preview.classList.remove('on');
  dom.camera.classList.remove('on');
  sendJson({ type: 'camera-stop' });
}

async function pickEncoderConfig(width, height, fps) {
  const codecs = ['avc1.640028', 'avc1.4D401F', 'avc1.42E01F'];
  for (const codec of codecs) {
    const base = {
      codec,
      width,
      height,
      bitrate: 4_000_000,
      framerate: fps,
      avc: { format: 'annexb' },
    };
    try {
      const support = await VideoEncoder.isConfigSupported(base);
      if (support?.supported) return base;
    } catch {}
    try {
      const support = await VideoEncoder.isConfigSupported({ ...base, avc: undefined });
      if (support?.supported) return { ...base, avc: undefined };
    } catch {}
  }
  return null;
}

/* ---------- Microphone ---------- */

async function startMic() {
  if (!window.isSecureContext) {
    throw new Error('The microphone requires the HTTPS link. Open the secure URL shown in the host window.');
  }
  if (mic) return;

  const stream = await navigator.mediaDevices.getUserMedia({
    audio: {
      channelCount: 1,
      echoCancellation: false,
      noiseSuppression: false,
      autoGainControl: false,
      sampleRate: TARGET_SAMPLE_RATE,
    },
    video: false,
  });

  const AudioContextClass = window.AudioContext || window.webkitAudioContext;
  if (!AudioContextClass) {
    stream.getTracks().forEach((track) => track.stop());
    throw new Error('Web Audio is unavailable in this browser.');
  }

  const context = new AudioContextClass({ sampleRate: TARGET_SAMPLE_RATE, latencyHint: 'interactive' });
  await context.resume().catch(() => {});
  const source = context.createMediaStreamSource(stream);
  const processor = context.createScriptProcessor(2048, 1, 1);
  const silent = context.createGain();
  silent.gain.value = 0;

  processor.onaudioprocess = (event) => {
    if (!mic) return;
    const input = event.inputBuffer.getChannelData(0);
    const samples = context.sampleRate === TARGET_SAMPLE_RATE
      ? input
      : resample(input, context.sampleRate, TARGET_SAMPLE_RATE);
    const pcm = new Int16Array(samples.length);
    let sum = 0;
    for (let index = 0; index < samples.length; index += 1) {
      const value = Math.max(-1, Math.min(1, samples[index]));
      pcm[index] = value < 0 ? value * 0x8000 : value * 0x7fff;
      sum += value * value;
    }
    const rms = Math.sqrt(sum / samples.length);
    updateMicMeter(rms);
    sendMedia(KIND.MIC, new Uint8Array(pcm.buffer));
  };

  source.connect(processor);
  processor.connect(silent);
  silent.connect(context.destination);

  mic = { stream, context, source, processor, silent, level: 0 };
  dom.mic.classList.add('on');
  sendJson({ type: 'mic-start' });
  toast('Microphone started.');
}

function stopMic() {
  const current = mic;
  mic = null;
  if (!current) return;
  current.processor.onaudioprocess = null;
  try { current.source.disconnect(); } catch {}
  try { current.processor.disconnect(); } catch {}
  try { current.silent.disconnect(); } catch {}
  try { current.context.close(); } catch {}
  try { current.stream.getTracks().forEach((track) => track.stop()); } catch {}
  dom.mic.classList.remove('on');
  dom.micMeter.style.width = '0%';
  sendJson({ type: 'mic-stop' });
}

function updateMicMeter(rms) {
  if (!mic) return;
  const value = Math.min(100, Math.max(0, rms * 340));
  dom.micMeter.style.width = `${value.toFixed(0)}%`;
}

function resample(input, fromRate, toRate) {
  const ratio = toRate / fromRate;
  const length = Math.max(1, Math.round(input.length * ratio));
  const output = new Float32Array(length);
  for (let index = 0; index < length; index += 1) {
    const position = index / ratio;
    const left = Math.floor(position);
    const right = Math.min(input.length - 1, left + 1);
    const mix = position - left;
    output[index] = input[left] * (1 - mix) + input[right] * mix;
  }
  return output;
}

/* ---------- Helpers ---------- */

function diagnostics() {
  const now = audioCtx?.currentTime ?? 0;
  return {
    connected,
    transport,
    activeSource,
    wsBufferedAmount: ws?.bufferedAmount ?? 0,
    p2pScreenBufferedAmount: p2p?.screen?.bufferedAmount ?? 0,
    p2pAudioBufferedAmount: p2p?.audio?.bufferedAmount ?? 0,
    videoDecoderQueueSize: decoder?.decodeQueueSize ?? 0,
    decodeChainDepth,
    needKeyframe,
    framesThisSecond,
    keyframes,
    kindAudio: KIND.AUDIO,
    audioPackets,
    audioDecodedFrames,
    audioMuted,
    audioCtxState: audioCtx?.state ?? 'none',
    audioDecoderQueueSize: audioDecoder?.decodeQueueSize ?? 0,
    audioNextTime,
    audioNextTimeMinusNow: audioNextTime - now,
    audioLead,
    audioLateness,
    scheduledAudioSources: scheduledAudioSources.size,
    p2pGaps,
    p2pDroppedLate,
    presentWaitMs: lastPresentWaitMs,
    presentQueueLen: presentQueue.length,
    presentQueueMax,
    videoDrops: { ...videoDrops },
    sourceFps: stampGapCount ? Math.round(1000 / (stampGapSum / stampGapCount)) : 0,
    arrivedThisSecond,
  };
}

window.ScreenStreamDiagnostics = { snapshot: diagnostics };

function updateStats() {
  if (connected) {
    const fps = framesThisSecond;
    const arrived = arrivedThisSecond;
    const sourceFps = stampGapCount ? Math.round(1000 / (stampGapSum / stampGapCount)) : 0;
    framesThisSecond = 0;
    arrivedThisSecond = 0;
    stampGapSum = 0;
    stampGapCount = 0;
    dom.statFps.textContent = `${fps} fps`;
    dom.statBitrate.textContent = `${Math.round((bytesThisSecond * 8) / 1000)} kbps`;
    bytesThisSecond = 0;
    reportVideoHealth(fps);
    presentQueueMax = presentQueue.length;
    // Code is arriving at (roughly) full rate but only half of it ever
    // reaches the screen: that is the "60fps selected, feels like 30" case.
    // Say so once, with the numbers, instead of staying silent.
    if (arrived > 40 && fps < arrived * 0.6) halfFpsStrikes += 1;
    else halfFpsStrikes = 0;
    if (halfFpsStrikes >= 3 && !halfFpsWarned) {
      halfFpsWarned = true;
      const dropped = videoDrops.age + videoDrops.chain + videoDrops.stale + videoDrops.present + videoDrops.other;
      toast(`Host sends ~${sourceFps || arrived} fps; ${arrived} arrive; only ${fps} presented (${dropped} dropped) - display refresh or decode limit on this viewer.`, true);
    }
  } else {
    framesThisSecond = 0;
    bytesThisSecond = 0;
    arrivedThisSecond = 0;
    halfFpsStrikes = 0;
  }
}

// Congestion feedback to the host once a second. The relay socket's
// bufferedAmount lives mostly in kernel/tunnel buffers the host cannot
// see, so host ABR was effectively blind on the WebSocket transport; the
// viewer is the only place that sees accumulated queueing (age excess
// over the rolling baseline). The host uses this to lower the encoder
// rate during congestion and restore it when the path clears.
function reportVideoHealth(fps) {
  if (!ws || ws.readyState !== WebSocket.OPEN) return;
  const stamp = lastStampBySource[activeSource] || 0;
  if (!stamp) return;
  const excess = Math.round(ageExcessMs(activeSource, stamp));
  // rtt is measured locally from this viewer's ping/pong: the host shows it
  // next to this viewer's presented fps in the connection badge.
  try { ws.send(JSON.stringify({ type: 'video-health', excess, fps, rtt: lastPingRtt })); } catch {}
}

function setConnection(label, state) {
  dom.connState.textContent = label;
  dom.connDot.className = 'dot';
  if (state === 'on') dom.connDot.classList.add('on');
  else if (state === 'warn') dom.connDot.classList.add('warn');
  else if (state === 'err') dom.connDot.classList.add('err');
  dom.stage.classList.toggle('controlling', state === 'on' && inputEnabled && allowInput);
}

function showOverlayError(message) {
  dom.overlayError.textContent = message;
  dom.overlayError.classList.remove('hidden');
}

function toast(message, danger = false) {
  if (!message) return;
  dom.toast.textContent = message;
  dom.toast.className = `toast${danger ? ' error' : ''}`;
  dom.toast.classList.remove('hidden');
  if (toastTimer) clearTimeout(toastTimer);
  toastTimer = setTimeout(() => dom.toast.classList.add('hidden'), 4200);
}

async function toggleFullscreen(event) {
  event?.preventDefault?.();
  event?.stopPropagation?.();
  try {
    if (document.fullscreenElement) {
      await document.exitFullscreen();
      return;
    }
    // Fullscreen the document, not #stage: the stage is already fixed/inset 0,
    // so fullscreening it looks identical and appears to "do nothing".
    const target = document.documentElement;
    if (typeof target.requestFullscreen === 'function') await target.requestFullscreen();
    else if (typeof target.webkitRequestFullscreen === 'function') target.webkitRequestFullscreen();
    else if (typeof dom.stage?.requestFullscreen === 'function') await dom.stage.requestFullscreen();
    else throw new Error('Fullscreen is unavailable in this browser.');
  } catch (error) {
    toast(error?.message || 'Fullscreen is unavailable in this browser.', true);
  }
}

function pack(kind, payload) {
  const body = payload instanceof Uint8Array ? payload : new Uint8Array(payload);
  const packet = new Uint8Array(HEADER_SIZE + body.byteLength);
  packet[0] = MAGIC_0;
  packet[1] = MAGIC_1;
  packet[2] = VERSION;
  packet[3] = kind;
  const view = new DataView(packet.buffer);
  view.setUint32(4, sequence++ >>> 0, true);
  view.setBigInt64(8, BigInt(Date.now()), true);
  packet.set(body, HEADER_SIZE);
  return packet;
}
let sequence = 0;

function codecFromSps(sps) {
  if (!sps || sps.length < 4) return 'avc1.64002A';
  return `avc1.${hex(sps[1])}${hex(sps[2])}${hex(sps[3])}`;
}

// HEVC SPS -> RFC 6381 codec string
// (hvc1.<space><profile>.<compat>.<tier><level>.<constraints>). Mirrors the
// profile_tier_level layout; emulation-prevention bytes are removed first and
// the compatibility flags are printed bit-reversed, as the string form wants.
function hevcCodecFromSps(sps) {
  if (!sps || sps.length < 10) return 'hvc1.1.6.L93.B0';
  const raw = sps.subarray(2);
  const cleaned = [];
  for (let i = 0; i < raw.length; i += 1) {
    if (i + 2 < raw.length && raw[i] === 0 && raw[i + 1] === 0 && raw[i + 2] === 3) { cleaned.push(0, 0); i += 2; }
    else cleaned.push(raw[i]);
  }
  const bytes = Uint8Array.from(cleaned);
  let bit = 0;
  const read = (n) => {
    let value = 0;
    for (let k = 0; k < n; k += 1) {
      const byte = bytes[bit >> 3] || 0;
      value = (value << 1) | ((byte >> (7 - (bit & 7))) & 1);
      bit += 1;
    }
    return value;
  };
  read(4); // sps_video_parameter_set_id
  read(3); // sps_max_sub_layers_minus1
  read(1); // sps_temporal_id_nesting_flag
  const space = read(2);
  const tier = read(1);
  const profile = read(5);
  let compat = 0;
  for (let i = 0; i < 32; i += 1) compat = ((compat << 1) | read(1)) >>> 0;
  const constraints = [];
  for (let i = 0; i < 6; i += 1) constraints.push(read(8));
  const level = read(8);
  if (!level) return 'hvc1.1.6.L93.B0';
  let reversed = 0;
  for (let value = compat, i = 0; i < 32; i += 1) { reversed = (reversed << 1) | (value & 1); value >>>= 1; }
  const constraintHex = constraints.map((b) => b.toString(16).toUpperCase().padStart(2, '0')).join('').replace(/(00)+$/, '');
  const spaceChar = ['', 'A', 'B', 'C'][space] || '';
  return `hvc1.${spaceChar}${profile}.${(reversed >>> 0).toString(16).toUpperCase()}.${tier ? 'H' : 'L'}${level}${constraintHex ? `.${constraintHex}` : ''}`;
}

function hex(value) {
  return Number(value || 0).toString(16).padStart(2, '0').toUpperCase();
}

function digits(value) {
  return String(value || '').replace(/\D/g, '').slice(0, 6);
}

function formatCode(value) {
  const clean = digits(value);
  if (clean.length <= 3) return clean;
  return `${clean.slice(0, 3)} ${clean.slice(3)}`;
}

function even(value) {
  const number = Math.max(2, Math.round(Number(value) || 0));
  return number % 2 === 0 ? number : number - 1;
}

class AnnexBSplitter {
  constructor() {
    this.buffer = new Uint8Array(0);
    this.timestamp = 0;
    // Byte offset (in buffer) of the AUD that starts the unit being
    // accumulated, or -1 when no unit is pending.
    this.start = -1;
    // 'h264' | 'hevc', locked from the first AUD seen (see scan()).
    this.codec = '';
    // Length-framed HEVC mode (host sends declared AU boundaries).
    this.framed = false;
  }

  push(chunk) {
    const prevLen = this.buffer.length;
    const merged = new Uint8Array(this.buffer.length + chunk.length);
    merged.set(this.buffer, 0);
    merged.set(chunk, this.buffer.length);
    this.buffer = merged;

    // Length-framed HEVC from the host: [magic 'S','H'][flags][0][u32 LE
    // length][payload]. No Annex-B scanning at all - the frame boundary is
    // declared, and the flags carry keyframe/SPS presence. Detected by the
    // magic, which can never start an Annex-B stream (those start with 0x00).
    if (!this.framed && !this.codec && this.buffer.length >= 2 && this.buffer[0] === 0x53 && this.buffer[1] === 0x48) {
      this.framed = true;
    }
    if (this.framed) return this._pushFramed();

    // Incremental AUD / end-of-AU scan: the retained buffer starts at the
    // pending unit's AUD (or just past the last consumed marker), so only the
    // boundary + newly appended region needs scanning. Rescanning the whole
    // growing frame on every push was O(frame^2) on the viewer's main
    // thread - jitter that hit P2P and relay alike, worst on keyframes.
    // H.264: AUD type 9 starts a unit, end_of_sequence 10 ends it. HEVC:
    // AUD 35 starts, EOS 36 / EOB 37 end. The codec is locked from the first
    // AUD (the streams never mix), so a PPS byte can never be mistaken for
    // an HEVC delimiter.
    const boundaries = [];
    const scan = (index) => {
      const byte = merged[index + 3];
      if (!this.codec) {
        if ((byte & 0x1f) === 9) this.codec = 'h264';
        else if (((byte >> 1) & 0x3f) === 35) this.codec = 'hevc';
        else return;
      }
      if (this.codec === 'hevc') {
        const type = (byte >> 1) & 0x3f;
        if (type === 35) boundaries.push({ index, kind: 'start' });
        else if (type === 36 || type === 37) boundaries.push({ index, kind: 'end' });
      } else {
        const type = byte & 0x1f;
        if (type === 9) boundaries.push({ index, kind: 'start' });
        else if (type === 10) boundaries.push({ index, kind: 'end' });
      }
    };
    if (merged.length >= 4 && merged[0] === 0 && merged[1] === 0 && merged[2] === 1) scan(0);
    for (let index = Math.max(0, prevLen - 3); index + 4 <= merged.length; index += 1) {
      if (merged[index] === 0 && merged[index + 1] === 0 && merged[index + 2] === 1) {
        if (index !== 0) scan(index);
        index += 3;
      }
    }

    const units = [];
    let consumedTo = 0;
    for (const boundary of boundaries) {
      if (boundary.kind === 'start') {
        if (this.start >= 0 && boundary.index > this.start) units.push(this._analyze(this.buffer.subarray(this.start, boundary.index)));
        this.start = boundary.index;
      } else {
        if (this.start >= 0 && boundary.index > this.start) units.push(this._analyze(this.buffer.subarray(this.start, boundary.index)));
        this.start = -1;
      }
      consumedTo = boundary.index + 4;
    }
    const keepFrom = this.start >= 0 ? this.start : Math.max(consumedTo, 0);
    this.buffer = keepFrom > 0 ? this.buffer.subarray(keepFrom).slice() : this.buffer;
    if (this.start >= 0) this.start -= keepFrom;
    if (this.buffer.length > 32 * 1024 * 1024) { this.buffer = new Uint8Array(0); this.start = -1; }
    return units.filter(Boolean);
  }

  // Length-framed HEVC: consume every complete unit, keep the partial tail.
  // A bad magic or an absurd length means the stream desynced (lost bytes);
  // resync on the next magic pair, and let the 32MB guard below reset if the
  // payload scan lands somewhere hopeless.
  _pushFramed() {
    const units = [];
    let off = 0;
    while (off + 8 <= this.buffer.length) {
      if (this.buffer[off] !== 0x53 || this.buffer[off + 1] !== 0x48) {
        let next = -1;
        for (let i = off + 1; i + 1 < this.buffer.length; i += 1) {
          if (this.buffer[i] === 0x53 && this.buffer[i + 1] === 0x48) { next = i; break; }
        }
        off = next >= 0 ? next : this.buffer.length - 1;
        continue;
      }
      const flags = this.buffer[off + 2];
      const length = this.buffer[off + 4] | (this.buffer[off + 5] << 8) | (this.buffer[off + 6] << 16) | (this.buffer[off + 7] << 24);
      if (length <= 0 || length > 16 * 1024 * 1024) { off += 1; continue; }
      if (off + 8 + length > this.buffer.length) break;
      units.push(this._analyzeFramed(this.buffer.subarray(off + 8, off + 8 + length), flags));
      off += 8 + length;
    }
    this.buffer = off > 0 ? this.buffer.subarray(off).slice() : this.buffer;
    if (this.buffer.length > 32 * 1024 * 1024) { this.buffer = new Uint8Array(0); }
    return units.filter(Boolean);
  }

  // Framed units already carry their boundary and key/SPS flags; only the
  // (rare) SPS-bearing AU is scanned, for the codec string.
  _analyzeFramed(data, flags) {
    let sps = null;
    if (flags & 2) {
      for (let index = 0; index + 3 < data.length; index += 1) {
        if (data[index] === 0 && data[index + 1] === 0 && data[index + 2] === 1) {
          const type = (data[index + 3] >> 1) & 0x3f;
          if (type === 33) { sps = data.subarray(index + 3, Math.min(data.length, index + 3 + 96)); break; }
          index += 2;
        }
      }
    }
    this.timestamp += 16666;
    return { data, key: Boolean(flags & 1), sps, hevc: true, timestamp: this.timestamp };
  }

  _analyze(data) {
    if (!data || data.length < 4) return null;
    let key = false;
    let sps = null;
    const hevc = this.codec === 'hevc';
    for (let index = 0; index + 3 < data.length; index += 1) {
      if (data[index] === 0 && data[index + 1] === 0 && data[index + 2] === 1) {
        if (hevc) {
          const type = (data[index + 3] >> 1) & 0x3f;
          if (type === 33 && !sps) sps = data.subarray(index + 3, Math.min(data.length, index + 3 + 96));
          if (type >= 16 && type <= 21) key = true; // IRAP: BLA/IDR/CRA
        } else {
          const type = data[index + 3] & 0x1f;
          if (type === 7 && !sps) sps = data.subarray(index + 3, Math.min(data.length, index + 3 + 48));
          if (type === 5) key = true;
        }
        index += 2;
      }
    }
    this.timestamp += 16666;
    return { data, key, sps, hevc, timestamp: this.timestamp };
  }
}

init();

/* ---------- Host sound (Opus) ---------- */
let audioCtx = null;
// One decoder per channel layout, routed by the Opus TOC stereo bit.
// PS4 audio mixes stereo frames with mono DTX frames; some Chrome builds
// hard-error when a packet's layout differs from the decoder config
// (reset loop -> silence/garble), so never feed a packet to a decoder
// configured for the other layout. No config flipping on errors.
const audioDecoders = { 1: null, 2: null };
const audioConfiguring = { 1: null, 2: null };
let audioDecoder = null; // last-used decoder (diagnostics compat)
let audioReady = false;
let audioMuted = false; // viewer on/off; no host toggle
let audioNextTime = 0;
let scheduledAudioSources = new Set();
let audioPackets = 0;
let audioDecodedFrames = 0;
// Adaptive jitter lead: a fixed 80ms lead underruns when the relay queues
// video ahead of audio (tunnel bursts), which is audible as gaps. The lead
// grows with observed lateness and decays when the path is clean again.
let audioLead = 0.08;
let audioLateness = 0;
let audioMaster = null;

function audioMasterGain() {
  if (!audioCtx) return null;
  if (!audioMaster) {
    audioMaster = audioCtx.createGain();
    audioMaster.gain.value = 1;
    audioMaster.connect(audioCtx.destination);
  }
  return audioMaster;
}

function opusPacketChannels(data) {
  return data && data.length ? (((data[0] >> 2) & 1) + 1) : 1;
}

async function getAudioDecoder(channels) {
  const ch = channels === 2 ? 2 : 1;
  if (audioDecoders[ch]) { audioDecoder = audioDecoders[ch]; return audioDecoders[ch]; }
  if (audioConfiguring[ch]) return audioConfiguring[ch];
  if (typeof AudioDecoder === 'undefined') return null;
  audioConfiguring[ch] = (async () => {
    if (!audioCtx) audioCtx = new AudioContext({ sampleRate: 48000, latencyHint: 'interactive' });
    try { await audioCtx.resume(); } catch {}
    if (audioDecoders[ch]) return audioDecoders[ch];
    const dec = new AudioDecoder({
      output: onAudioData,
      error: (error) => {
        try { dec.close(); } catch {}
        if (audioDecoders[ch] === dec) audioDecoders[ch] = null;
        if (audioDecoder === dec) { audioDecoder = null; audioReady = false; }
        console.error('[ScreenStream] AudioDecoder failed', error);
      },
    });
    dec.configure({ codec: 'opus', sampleRate: 48000, numberOfChannels: ch, optimizeForLatency: true });
    audioDecoders[ch] = dec;
    audioDecoder = dec;
    audioReady = true;
    return dec;
  })();
  try {
    return await audioConfiguring[ch];
  } finally {
    audioConfiguring[ch] = null;
  }
}

// Compat for toggleAudio: eagerly prepare the stereo decoder.
async function configureAudioDecoder() {
  return Boolean(await getAudioDecoder(2));
}

function handleAudio(timestamp, data) {
  if (audioMuted || !data || !data.length) return;
  audioPackets += 1;
  const ch = opusPacketChannels(data);
  const dec = audioDecoders[ch];
  if (!dec) {
    getAudioDecoder(ch).then((d) => { if (d) handleAudio(timestamp, data); }).catch(() => {});
    return;
  }
  audioDecoder = dec;
  try {
    dec.decode(new EncodedAudioChunk({ type: 'key', timestamp, data }));
  } catch (error) { console.error('[ScreenStream] AudioDecoder.decode failed', error); }
}

function onAudioData(audio) {
  try {
    if (!audioCtx) return;
    audioDecodedFrames += 1;
    const frames = audio.numberOfFrames;
    const channels = audio.numberOfChannels || 1;
    const buf = audioCtx.createBuffer(channels, frames, audio.sampleRate || 48000);
    // copyTo needs the options argument in current Chrome, and stereo
    // opus may arrive interleaved (planeIndex invalid -> throws). Handle
    // both layouts; a failed frame is skipped, never fatal to scheduling.
    const planar = !audio.format || audio.format.includes('planar');
    let interleaved = null;
    if (!planar) {
      try {
        interleaved = new Float32Array(frames * channels);
        // Chrome requires planeIndex even for interleaved output.
        audio.copyTo(interleaved, { planeIndex: 0 });
      } catch { interleaved = null; }
    }
    for (let c = 0; c < channels; c++) {
      const ch = new Float32Array(frames);
      try {
        if (interleaved) {
          for (let i = 0; i < frames; i++) ch[i] = interleaved[i * channels + c];
        } else {
          audio.copyTo(ch, { planeIndex: c });
        }
      } catch { continue; }
      try { buf.copyToChannel(ch, c); } catch {}
    }
    const src = audioCtx.createBufferSource();
    src.buffer = buf;
    const master = audioMasterGain();
    if (master) src.connect(master);
    else src.connect(audioCtx.destination);
    // Scheduling: adaptive lead absorbs measured network/decode jitter. A
    // backlog is trimmed - never hard-cancelled - and the master gain fades
    // across the trim so dropping queued packets cannot click.
    const now = audioCtx.currentTime;
    if (audioNextTime > 0 && now > audioNextTime) {
      audioLateness = Math.min(0.20, Math.max(audioLateness, now - audioNextTime));
    } else {
      audioLateness *= 0.995;
    }
    audioLead = Math.max(0.06, Math.min(0.25, 0.08 + audioLateness));
    const LEAD = audioLead;
    const MAX_QUEUE = 0.30;
    if (audioNextTime < now + LEAD) audioNextTime = now + LEAD;
    if (audioNextTime > now + MAX_QUEUE) {
      if (master) {
        try {
          master.gain.cancelScheduledValues(now);
          master.gain.setValueAtTime(master.gain.value, now);
          master.gain.linearRampToValueAtTime(0.0001, now + 0.01);
          master.gain.linearRampToValueAtTime(1, now + 0.05);
        } catch {}
      }
      for (const source of [...scheduledAudioSources]) {
        if ((source._startAt || 0) > now + 0.02) {
          try { source.stop(); } catch {}
          scheduledAudioSources.delete(source);
        }
      }
      audioNextTime = now + LEAD; // phase-continuous trim, not a reset
    }
    const start = audioNextTime;
    src.start(start);
    src._startAt = start;
    scheduledAudioSources.add(src);
    src.onended = () => scheduledAudioSources.delete(src);
    audioNextTime = start + buf.duration;
  } finally {
    audio.close();
  }
}

function cancelScheduledAudio() {
  for (const source of scheduledAudioSources) {
    try { source.stop(); } catch {}
  }
  scheduledAudioSources.clear();
}

function toggleAudio() {
  audioMuted = !audioMuted;
  cancelScheduledAudio();
  if (dom.audio) {
    dom.audio.classList.toggle('active', !audioMuted);
    dom.audio.textContent = audioMuted ? 'Sound off' : 'Sound';
    dom.audio.title = audioMuted ? 'Unmute sound' : 'Mute sound';
    dom.audio.setAttribute('aria-pressed', String(!audioMuted));
  }
  // User gesture satisfies Chromium autoplay policy; resume on unmute.
  if (!audioMuted) { configureAudioDecoder().catch(() => {}); audioCtx?.resume?.().catch(() => {}); audioNextTime = audioCtx?.currentTime || 0; }
  else { audioNextTime = 0; audioCtx?.suspend?.().catch(() => {}); }
}

// Resume audio on any user gesture (autoplay policy), without requiring the toggle.
document.addEventListener('pointerdown', () => { audioCtx?.resume?.().catch(() => {}); }, { capture: true, passive: true });
document.addEventListener('keydown', () => { audioCtx?.resume?.().catch(() => {}); }, { capture: true, passive: true });