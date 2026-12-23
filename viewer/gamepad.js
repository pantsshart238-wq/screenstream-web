'use strict';

(() => {
  const BUTTONS = {
    A: 0x1000, B: 0x2000, X: 0x4000, Y: 0x8000,
    LB: 0x0100, RB: 0x0200, BACK: 0x0020, START: 0x0010,
    LEFT_THUMB: 0x0040, RIGHT_THUMB: 0x0080,
    DPAD_UP: 0x0001, DPAD_DOWN: 0x0002, DPAD_LEFT: 0x0004, DPAD_RIGHT: 0x0008, GUIDE: 0x0400,
  };
  const BUTTON_MAP = { 0: BUTTONS.A, 1: BUTTONS.B, 2: BUTTONS.X, 3: BUTTONS.Y, 4: BUTTONS.LB, 5: BUTTONS.RB, 8: BUTTONS.BACK, 9: BUTTONS.START, 10: BUTTONS.LEFT_THUMB, 11: BUTTONS.RIGHT_THUMB, 12: BUTTONS.DPAD_UP, 13: BUTTONS.DPAD_DOWN, 14: BUTTONS.DPAD_LEFT, 15: BUTTONS.DPAD_RIGHT, 16: BUTTONS.GUIDE };
  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, Number(v) || 0));
  const s16 = (v) => Math.round(clamp(v, -1, 1) * 32767);
  const trigger = (v) => Math.round(clamp(v, 0, 1) * 255);
  const axis = (v, deadzone = 0.12) => { let n=clamp(v,-1,1); if (Math.abs(n)<deadzone) return 0; n=(Math.abs(n)-deadzone)/(1-deadzone)*Math.sign(n); return clamp(n,-1,1); };
  const pressedValue = (button) => { if (!button) return 0; const v=typeof button.value==='number' ? button.value : (button.pressed ? 1 : 0); return clamp(v,0,1); };

  let timer = null;
  let enabled = false;
  let lastSent = '';
  let lastConnected = false;
  let activeGamepadIndex = null;

  function canSend() { try { return window.ScreenStreamCanControl ? window.ScreenStreamCanControl() : true; } catch { return true; } }
  function sendJson(message) { window.ScreenStreamSendJson?.(message); }
  function release() { sendJson({ type:'gamepad', state: { buttons:0,leftTrigger:0,rightTrigger:0,leftX:0,leftY:0,rightX:0,rightY:0 } }); lastSent=''; }
  function convert(gp) {
    const buttons = gp.buttons || [];
    const axes = gp.axes || [];
    let wButtons=0;
    for (const [index,bit] of Object.entries(BUTTON_MAP)) { const v=pressedValue(buttons[Number(index)]); if (v>=0.35 || buttons[Number(index)]?.pressed) wButtons |= bit; }
    const leftTrigger = Math.max(pressedValue(buttons[6]), clamp(axes[4] ?? 0,0,1));
    const rightTrigger = Math.max(pressedValue(buttons[7]), clamp(axes[5] ?? 0,0,1));
    return {
      buttons: wButtons,
      leftTrigger: trigger(leftTrigger),
      rightTrigger: trigger(rightTrigger),
      leftX: s16(axis(axes[0] ?? 0)),
      leftY: s16(-axis(axes[1] ?? 0)),
      rightX: s16(axis(axes[2] ?? 0)),
      rightY: s16(-axis(axes[3] ?? 0)),
    };
  }
  function poll() {
    if (!enabled || !canSend()) { if (lastSent) release(); return; }
    const pads = navigator.getGamepads ? navigator.getGamepads() : [];
    let gp = null;
    if (activeGamepadIndex != null && pads[activeGamepadIndex]) gp = pads[activeGamepadIndex];
    if (!gp) gp = [...pads].find(Boolean) || null;
    if (!gp) { if (lastConnected) release(); lastConnected=false; return; }
    lastConnected = true;
    activeGamepadIndex = gp.index;
    const state = convert(gp);
    const key = JSON.stringify(state);
    if (key === lastSent) return;
    lastSent = key;
    sendJson({ type:'gamepad', state });
  }
  function start() {
    if (enabled) return;
    enabled = true;
    if (!timer) timer = setInterval(poll, 1000 / 60);
  }
  function stop() { enabled=false; if (timer) clearInterval(timer); timer=null; release(); }
  function toggle() { if (enabled) stop(); else start(); return enabled; }
  function status() { return { enabled, connected:lastConnected, activeGamepadIndex }; }
  function scan() {
    const pads = navigator.getGamepads ? navigator.getGamepads() : [];
    return [...pads].filter(Boolean).map((gp) => ({
      index: gp.index, id: gp.id, mapping: gp.mapping || '', connected: gp.connected,
      buttons: gp.buttons?.length || 0, axes: gp.axes?.length || 0,
      buttonValues: [...(gp.buttons || [])].map((b) => ({ value: b.value, pressed: b.pressed })),
      axesValues: [...(gp.axes || [])],
    }));
  }

  window.addEventListener('gamepadconnected', () => start());
  window.addEventListener('gamepaddisconnected', () => release());
  window.ScreenStreamGamepad = { start, stop, toggle, release, status, convert, scan };
})();
