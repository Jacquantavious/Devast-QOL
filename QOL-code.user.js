// ==UserScript==
// @name         Devast.io QOL + Join/Leave Tracker (Team Chat + Coordinates + Day/Night Timer + Map Markers)
// @updateURL    https://raw.githubusercontent.com/Jacquantavious/Devast-QOL/main/QOL-code.user.js
// @downloadURL  https://raw.githubusercontent.com/Jacquantavious/Devast-QOL/main/QOL-code.user.js
// @namespace    devast-all-in-one
// @version      1.2
// @description  Team chat, coordinates, day/night timer, map markers, join/leave tracker, and team roster with servers [T]. Optimized build.
// @match        *://devast.io/*
// @match        *://*.devast.io/*
// @run-at       document-start
// @grant        GM_xmlhttpRequest
// @grant        GM_registerMenuCommand
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        unsafeWindow
// @sandbox      JavaScript
// @connect      ntfy.sh
// ==/UserScript==
(function () {
  "use strict";

  var W = typeof unsafeWindow !== "undefined" ? unsafeWindow : window;
  var doc = W.document, rApply = Reflect.apply;

  var SHOW_TILES = true;
  var TILE_SIZE = 100;
  var POS_ID = 0x14;
  var POS_LEN = 22;
  var AUTO_KEY = true;
  var FIXED_KEY = 0xb5;
  var IN_GAME_MS = 4000;
  var RELAY = "ntfy.sh";
  var MAX_LINES = 4;
  var FADE_MS = 30000;
  var MAX_LEN = 200;
  var LOG_LEFT = 10;
  var LOG_TOP = 268;
  var POLL_MS = 2000;
  var CODE_LEFT = 70;
  var CODE_TOP = 205;
  var DEATH_ID = 0x1b;
  var DEATH_COOLDOWN_MS = 5000;
  var PHASE_SEC = 480;
  var RATE = 180 / PHASE_SEC;
  var POS_FULL = { x: 282, y: 859 };
  var POS_WIN = { x: 282, y: 745 };
  var MAP_IMG_MATCH = "borderBigMinimap2";
  var MAP_CLEAR_X = 1270;
  var MAP_CLEAR_Y = 240;
  var MAP_CLEAR_SIZE = 60;
  var MAX_ENTRIES = 10;
  var TOGGLE_KEY = "KeyJ";
  var ROSTER_KEY = "KeyT";
  var JOIN_COLOR = "#3fdc5a";
  var LEAVE_COLOR = "#ff4d4d";

  function noop() {}
  function pad(n) { return String(n).padStart(2, "0"); }
  function setText(el, s) { if (el._s !== s) { el._s = s; el.textContent = s; } }
  function setDisp(el, d) { if (el._d !== d) { el._d = d; el.style.display = d; } }
  function placeBox(el, l, t, fs) {
    if (el._l !== l || el._tp !== t || el._f !== fs) {
      el._l = l; el._tp = t; el._f = fs;
      el.style.left = l + "px"; el.style.top = t + "px"; el.style.fontSize = fs + "px";
    }
  }

  var coordBox = null, lastCoordText = "-:-";
  var teamCodeBox = null;
  var angle = null, lastDraw = 0, canvas = null, phaseIsNight = false, days = 0, nights = 0;
  var aliveStart = null, aliveLostAt = 0;
  var lastX = null, lastY = null, lastDeath = 0, onDeath = null;
  var jlEntries = [];
  var jlPlayers = {};
  var jlHidden = false;

  // ---- server tracking (for team roster) ----
  var myServer = "", lastOrigin = "";
  var rosterToggle = null;
  function serverName(origin) {
    var h = String(origin).replace(/^wss?:\/\//i, "").split("/")[0].split(":")[0];
    return /^\d+\.\d+/.test(h) ? h : h.split(".")[0];
  }

  var myId = null, idVotes = {}, idLastSeen = 0, heldKeys = {}, moveUntil = 0;
  var MOVE_RE = /^(Key[WASD]|Arrow(Up|Down|Left|Right))$/;
  function isTyping(el) { var t = el && el.tagName; return t === "INPUT" || t === "TEXTAREA" || t === "SELECT" || !!(el && el.isContentEditable); }
  W.addEventListener("keydown", function (e) {
    if (MOVE_RE.test(e.code) && !isTyping(e.target)) heldKeys[e.code] = true;
  }, true);
  W.addEventListener("keyup", function (e) {
    if (heldKeys[e.code]) { delete heldKeys[e.code]; moveUntil = performance.now() + 300; }
  }, true);
  W.addEventListener("blur", function () { heldKeys = {}; }, false);
  function isMoving() { return performance.now() < moveUntil || Object.keys(heldKeys).length > 0; }

  var lastWs = 0, shown = false;
  function inGame() { return Date.now() - lastWs < IN_GAME_MS; }
  function syncVis() {
    try {
      var v = inGame();
      if (v && !shown) { if (aliveStart === null || Date.now() - aliveLostAt > 15000) aliveStart = Date.now(); }
      else if (!v && shown) aliveLostAt = Date.now();
      shown = v;
      if (coordBox) {
        coordBox.style.display = v ? "" : "none";
        if (!v && lastCoordText !== "-:-") { lastCoordText = "-:-"; coordBox.textContent = "-:-"; }
      }
      if (teamCodeBox) teamCodeBox.style.display = (v && teamCodeBox.textContent) ? "" : "none";
    } catch (e) {}
  }
  setInterval(syncVis, 1000);

  function makeCoordBox() {
    coordBox = doc.createElement("div");
    coordBox.style.cssText = [
      "position:fixed", "top:8px", "left:8px", "z-index:2147483647",
      "color:#fff", "font:bold 18px monospace",
      "text-shadow:0 0 3px #000,0 0 3px #000,1px 1px 2px #000",
      "pointer-events:none", "user-select:none"
    ].join(";");
    coordBox.textContent = "-:-";
    lastCoordText = "-:-";
    coordBox.style.display = inGame() ? "" : "none";
    (doc.body || doc.documentElement).appendChild(coordBox);
  }
  function ensureCoordBox() {
    if (coordBox && coordBox.isConnected) return;
    if (doc.body || doc.documentElement) makeCoordBox();
  }
  doc.addEventListener("DOMContentLoaded", ensureCoordBox);
  function showCoords(x, y) {
    var t = SHOW_TILES ? Math.floor(x / TILE_SIZE) + ":" + Math.floor(y / TILE_SIZE) : x + ":" + y;
    if (t === lastCoordText && coordBox && coordBox.isConnected) return;
    ensureCoordBox();
    if (!coordBox) return;
    lastCoordText = t;
    coordBox.textContent = t;
  }

  var jlLabel = doc.createElement("div");
  jlLabel.textContent = "Join/leave[J]";
  jlLabel.style.cssText = [
    "position:fixed",
    "left:8px",
    "top:358px",
    "font:16px monospace",
    "color:#fff",
    "text-shadow:0 0 3px #000,0 0 3px #000",
    "pointer-events:none",
    "z-index:2147483647"
  ].join(";");

  var jlBox = doc.createElement("div");
  jlBox.style.cssText = [
    "position:fixed",
    "left:8px",
    "top:490px",
    "font:16px monospace",
    "color:#fff",
    "background:rgba(0,0,0,0.5)",
    "padding:4px 6px",
    "border-radius:4px",
    "white-space:pre",
    "pointer-events:none",
    "z-index:2147483647",
    "display:none"
  ].join(";");

  function jlMount() {
    var root = doc.body || doc.documentElement;
    root.appendChild(jlLabel);
    root.appendChild(jlBox);
  }
  if (doc.body) jlMount();
  else doc.addEventListener("DOMContentLoaded", jlMount);

  function fallbackCopy(text) {
    var prev = doc.activeElement;
    var ta = doc.createElement("textarea");
    ta.value = text;
    ta.style.cssText = "position:fixed;left:-9999px;top:0;opacity:0";
    (doc.body || doc.documentElement).appendChild(ta);
    ta.select();
    var ok = false;
    try { ok = doc.execCommand("copy"); } catch (e) {}
    ta.remove();
    if (prev && prev.focus) { try { prev.focus(); } catch (e) {} }
    return ok;
  }

  function copyText(text, btn) {
    function done(ok) {
      btn.textContent = ok ? "copied" : "failed";
      clearTimeout(btn._t);
      btn._t = setTimeout(function () { btn.textContent = "copy"; }, 1000);
    }
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(text).then(
          function () { done(true); },
          function () { done(fallbackCopy(text)); }
        );
        return;
      }
    } catch (e) {}
    done(fallbackCopy(text));
  }

  function timeText(e) {
    var s = Math.max(0, Math.floor((Date.now() - e.time) / 1000));
    return e.sign + e.name + "#" + e.id + ": " + pad(Math.floor(s / 60)) + ":" + pad(s % 60) + " ago";
  }

  function jlRebuild() {
    jlLabel.style.opacity = jlHidden ? "0.5" : "1";
    while (jlBox.firstChild) jlBox.removeChild(jlBox.firstChild);
    if (jlHidden || !jlEntries.length) { jlBox.style.display = "none"; return; }

    var header = doc.createElement("div");
    header.textContent = "Join/Leave";
    header.style.cssText = "color:#ccc;border-bottom:1px solid rgba(255,255,255,0.3);margin-bottom:2px";
    jlBox.appendChild(header);

    jlEntries.forEach(function (e) {
      var line = doc.createElement("div");
      line.style.cssText = "display:flex;align-items:center;gap:6px";

      var span = doc.createElement("span");
      span.style.color = e.sign === "+" ? JOIN_COLOR : LEAVE_COLOR;
      span.textContent = timeText(e);
      e.timeEl = span;

      var btn = doc.createElement("button");
      btn.type = "button";
      btn.textContent = "copy";
      btn.style.cssText = [
        "pointer-events:auto",
        "cursor:pointer",
        "font:12px monospace",
        "color:#fff",
        "background:rgba(255,255,255,0.15)",
        "border:1px solid rgba(255,255,255,0.4)",
        "border-radius:3px",
        "padding:0 5px",
        "line-height:16px"
      ].join(";");

      if (e.name === "") {
        btn.disabled = true;
        btn.title = "No name to copy";
        btn.style.opacity = "0.3";
        btn.style.cursor = "default";
      } else {
        btn.title = "Copy name";
        btn.addEventListener("click", function () { copyText(e.name, btn); });
      }

      ["mousedown", "mouseup", "click", "pointerdown", "pointerup", "dblclick", "contextmenu"]
        .forEach(function (type) {
          btn.addEventListener(type, function (ev) { ev.stopPropagation(); });
        });

      line.appendChild(span);
      line.appendChild(btn);
      jlBox.appendChild(line);
    });

    jlBox.style.display = "block";
  }

  setInterval(function () {
    if (jlHidden || doc.hidden) return;
    jlEntries.forEach(function (e) {
      if (e.timeEl) setText(e.timeEl, timeText(e));
    });
  }, 1000);

  function addEntry(sign, id, name) {
    jlEntries.push({ sign: sign, id: id, name: name, time: Date.now(), timeEl: null });
    while (jlEntries.length > MAX_ENTRIES) jlEntries.shift();
    jlRebuild();
  }

  function handleText(data) {
    if (data.charCodeAt(0) !== 91 || data.charCodeAt(1) !== 49) return;
    var c2 = data.charCodeAt(2);
    if (!(c2 === 44 || (c2 === 54 && data.charCodeAt(3) === 44))) return;
    var msg;
    try { msg = JSON.parse(data); } catch (e) { return; }
    if (!Array.isArray(msg)) return;

    if (msg[0] === 16 && msg[1] && Array.isArray(msg[1].players)) {
      jlPlayers = {};
      msg[1].players.forEach(function (p) { jlPlayers[p[0]] = p[1]; });
      return;
    }

    if (msg[0] === 1 && typeof msg[3] === "string") {
      jlPlayers[msg[1]] = msg[3];
      addEntry("+", msg[1], msg[3]);
    }
  }

  function handlePacket(buf) {
    var len = buf.byteLength;
    if (len !== 2 && len !== 3 && len !== POS_LEN) return;
    var b = new Uint8Array(buf);

    if (len === 2) {
      if (b[0] !== 5) return;
      var rid = b[1];
      var rname = jlPlayers[rid] !== undefined ? jlPlayers[rid] : "";
      delete jlPlayers[rid];
      addEntry("-", rid, rname);
      return;
    }

    if (len === POS_LEN) {
      if (b[0] !== POS_ID) return;
      var K = AUTO_KEY ? b[1] : FIXED_KEY;
      var id = ((b[2] ^ K) << 8) | (b[3] ^ K);
      if (myId !== null && id !== myId) return;
      var nowP = Date.now();
      if (myId !== null && nowP - idLastSeen > 20000) { myId = null; idVotes = {}; }
      if (myId === null) {
        if (!isMoving()) return;
        idVotes[id] = (idVotes[id] || 0) + 1;
        var best = -1, bestN = 0, second = 0, total = 0;
        for (var kid in idVotes) {
          var cnt = idVotes[kid]; total += cnt;
          if (cnt > bestN) { second = bestN; bestN = cnt; best = +kid; } else if (cnt > second) second = cnt;
        }
        if (bestN >= 12 && bestN >= second * 2) { myId = best; idLastSeen = nowP; }
        else { if (total > 150) idVotes = {}; return; }
        if (id !== myId) return;
      } else if (id !== myId) return;
      idLastSeen = nowP;
      if (aliveStart === null) aliveStart = nowP;
      var x = (b[10] ^ K) | ((b[11] ^ K) << 8);
      var y = (b[12] ^ K) | ((b[13] ^ K) << 8);
      lastX = Math.floor(x / TILE_SIZE);
      lastY = Math.floor(y / TILE_SIZE);
      showCoords(x, y);
      return;
    }

    if (b[0] === DEATH_ID && b[1] === 0x00 && b[2] === 0x00) {
      var now = Date.now();
      if (now - lastDeath < DEATH_COOLDOWN_MS) return;
      lastDeath = now;
      if (onDeath) onDeath(lastX, lastY);
      myId = null; idVotes = {};
      aliveStart = null;
    }
  }

  var handledEv = new WeakSet();

  try {
    var ME = W.MessageEvent.prototype;
    var dataDesc = Object.getOwnPropertyDescriptor(ME, "data");
    if (dataDesc && typeof dataDesc.get === "function") {
      Object.defineProperty(ME, "data", {
        configurable: dataDesc.configurable,
        enumerable: dataDesc.enumerable,
        set: dataDesc.set,
        get: new Proxy(dataDesc.get, {
          apply: function (f, self, args) {
            var v = rApply(f, self, args);
            try {
              var og = self && self.origin;
              if (typeof og === "string" && og.charCodeAt(0) === 119 && og.charCodeAt(1) === 115 &&
                  !/ntfy\.sh/i.test(og) && !handledEv.has(self)) {
                handledEv.add(self);
                if (og !== lastOrigin) { lastOrigin = og; myServer = serverName(og); }
                lastWs = Date.now();
                if (!shown) syncVis();
                if (typeof v === "string") {
                  handleText(v);
                } else if (v && typeof v === "object") {
                  if (typeof v.byteLength === "number") {
                    handlePacket(v);
                  } else if (typeof v.size === "number" && typeof v.arrayBuffer === "function") {
                    var sz = v.size;
                    if (sz === 2 || sz === 3 || sz === POS_LEN) v.arrayBuffer().then(handlePacket).catch(noop);
                  }
                }
              }
            } catch (e) {}
            return v;
          }
        })
      });
    }
  } catch (e) {}

  var draw0 = null, hookedDraw = false;
  var imgSkip = new WeakSet();

  function classify(img) {
    var src = img.src;
    if (typeof src !== "string") { imgSkip.add(img); return 0; }
    if (!src) return 0;
    if (src.endsWith("clock-hand.png")) return 1;
    if (src.indexOf(MAP_IMG_MATCH) !== -1) return 3;
    if (/clock/i.test(src) && !/hand/i.test(src)) return /night/i.test(src) ? 4 : 2;
    imgSkip.add(img);
    return 0;
  }

  function clockDraw(ctx, kind) {
    if (kind === 1) {
      canvas = ctx.canvas;
      var m = ctx.getTransform();
      var d = Math.atan2(m.b, m.a) * 180 / Math.PI;
      d = ((d % 360) + 360) % 360;
      if (d > 270) d = 0;
      d = Math.min(180, d);
      if (angle !== null && d < angle - 90) {
        if (phaseIsNight) nights++; else days++;
      }
      angle = d;
      lastDraw = performance.now();
    } else if (angle !== null && angle > 10 && angle < 170) {
      phaseIsNight = (kind === 4);
    }
  }

  var mapMarkers = [];
  var mapRect = null, mapCanvas = null, mapSeen = 0;
  function mapIsOpen() { return !!mapRect && performance.now() - mapSeen < 250; }

  function mapDraw(ctx, args) {
    var img = args[0];
    var iw = img.naturalWidth || img.width, ih = img.naturalHeight || img.height;
    if (!iw || !ih) return;
    var sx = 0, sy = 0, sw = iw, sh = ih, dx, dy, dw, dh, n = args.length;
    if (n === 3) { dx = args[1]; dy = args[2]; dw = iw; dh = ih; }
    else if (n === 5) { dx = args[1]; dy = args[2]; dw = args[3]; dh = args[4]; }
    else { sx = args[1]; sy = args[2]; sw = args[3]; sh = args[4]; dx = args[5]; dy = args[6]; dw = args[7]; dh = args[8]; }
    if (!(sw > 0 && sh > 0 && dw > 0 && dh > 0)) return;

    var m = ctx.getTransform();
    var full = sw >= iw * 0.98 && sh >= ih * 0.98;
    if (full) {
      mapRect = { x: m.a * dx + m.c * dy + m.e, y: m.b * dx + m.d * dy + m.f, w: dw * m.a, h: dh * m.d };
      mapCanvas = ctx.canvas;
      mapSeen = performance.now();
    }

    if (!mapMarkers.length) return;

    var sc = Math.max(Math.abs(m.a), 0.01);
    var kx = dw / sw, ky = dh / sh;
    ctx.save();
    ctx.beginPath(); ctx.rect(dx, dy, dw, dh); ctx.clip();
    for (var i = 0; i < mapMarkers.length; i++) {
      var mk = mapMarkers[i];
      var x = dx + (mk.fx * iw - sx) * kx, y = dy + (mk.fy * ih - sy) * ky, r = (full ? 5 : 4) / sc;
      if (x < dx - 5 || x > dx + dw + 5 || y < dy - 5 || y > dy + dh + 5) continue;
      ctx.fillStyle = "red"; ctx.strokeStyle = "black"; ctx.lineWidth = 2 / sc;
      ctx.beginPath(); ctx.arc(x, y, r, 0, 6.2832); ctx.fill(); ctx.stroke();
      if (mk.text) {
        ctx.font = "bold " + (14 / sc) + "px Arial, sans-serif";
        ctx.lineWidth = 3 / sc;
        ctx.strokeStyle = "#fff"; ctx.strokeText(mk.text, x + r * 2, y + r);
        ctx.fillStyle = "#000"; ctx.fillText(mk.text, x + r * 2, y + r);
      }
    }
    ctx.restore();
  }

  var mapInput = null, mapInputMk = null, mapSwallowUntil = 0;
  function closeMapInput() { if (mapInput) { mapInput.remove(); mapInput = null; } mapInputMk = null; }
  function commitMapInput() {
    if (mapInput && mapInputMk) {
      mapInputMk.text = mapInput.value.trim();
      if (!mapInputMk.text) { var i = mapMarkers.indexOf(mapInputMk); if (i > -1) mapMarkers.splice(i, 1); }
    }
    closeMapInput();
  }
  function cancelMapInput() {
    if (mapInputMk && !mapInputMk.text) { var i = mapMarkers.indexOf(mapInputMk); if (i > -1) mapMarkers.splice(i, 1); }
    closeMapInput();
  }
  function openMapInput(mk, cx, cy) {
    closeMapInput();
    mapInputMk = mk;
    mapInput = doc.createElement("input");
    mapInput.type = "text"; mapInput.maxLength = 40; mapInput.placeholder = "Label...";
    mapInput.autocomplete = "off"; mapInput.spellcheck = false;
    mapInput.style.cssText = "position:fixed;left:" + (cx + 12) + "px;top:" + (cy - 12) + "px;z-index:2147483647;" +
      "font:14px Arial,sans-serif;border:2px solid #000;border-radius:6px;padding:3px 6px;width:140px;" +
      "background:#fff;color:#000;outline:none;box-sizing:border-box;";
    ["mousedown", "mouseup", "click", "pointerdown", "pointerup", "wheel", "contextmenu"].forEach(function (n) {
      mapInput.addEventListener(n, function (ev) { ev.stopPropagation(); }, false);
    });
    doc.body.appendChild(mapInput);
    mapInput.focus();
  }

  function isEnterKey(e) { return e.key === "Enter" || (e.keyCode || e.which) === 13; }
  ["keydown", "keypress", "keyup"].forEach(function (type) {
    W.addEventListener(type, function (e) {
      try {
        if (mapInput && e.target === mapInput) {
          e.stopImmediatePropagation();
          if (type === "keydown") {
            if (isEnterKey(e)) { e.preventDefault(); mapSwallowUntil = performance.now() + 600; commitMapInput(); }
            else if (e.key === "Escape") { e.preventDefault(); mapSwallowUntil = performance.now() + 600; cancelMapInput(); }
          }
          return;
        }
        if (performance.now() < mapSwallowUntil && (isEnterKey(e) || e.key === "Escape")) {
          e.stopImmediatePropagation(); e.preventDefault();
        }
      } catch (err) {}
    }, true);
  });

  W.addEventListener("contextmenu", function (e) {
    try {
      if (!mapIsOpen() || e.target !== mapCanvas) return;
      var cr = mapCanvas.getBoundingClientRect();
      var px = (e.clientX - cr.left) * mapCanvas.width / cr.width;
      var py = (e.clientY - cr.top) * mapCanvas.height / cr.height;
      var fx = (px - mapRect.x) / mapRect.w, fy = (py - mapRect.y) / mapRect.h;
      if (fx < 0 || fx > 1 || fy < 0 || fy > 1) return;
      e.preventDefault();
      for (var i = 0; i < mapMarkers.length; i++) {
        var d = Math.hypot((mapMarkers[i].fx - fx) * mapRect.w, (mapMarkers[i].fy - fy) * mapRect.h);
        if (d < 10) { mapMarkers.splice(i, 1); closeMapInput(); return; }
      }
      var mk = { fx: fx, fy: fy, text: "" };
      mapMarkers.push(mk);
      openMapInput(mk, e.clientX, e.clientY);
    } catch (err) {}
  }, true);

  var MAP_CLEAR_IMG = "data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAHgAAAB4CAYAAAA5ZDbSAAAAGXRFWHRTb2Z0d2FyZQBBZG9iZSBJbWFnZVJlYWR5ccllPAAAA3BpVFh0WE1MOmNvbS5hZG9iZS54bXAAAAAAADw/eHBhY2tldCBiZWdpbj0i77u/IiBpZD0iVzVNME1wQ2VoaUh6cmVTek5UY3prYzlkIj8+IDx4OnhtcG1ldGEgeG1sbnM6eD0iYWRvYmU6bnM6bWV0YS8iIHg6eG1wdGs9IkFkb2JlIFhNUCBDb3JlIDUuNi1jMDY3IDc5LjE1Nzc0NywgMjAxNS8wMy8zMC0yMzo0MDo0MiAgICAgICAgIj4gPHJkZjpSREYgeG1sbnM6cmRmPSJodHRwOi8vd3d3LnczLm9yZy8xOTk5LzAyLzIyLXJkZi1zeW50YXgtbnMjIj4gPHJkZjpEZXNjcmlwdGlvbiByZGY6YWJvdXQ9IiIgeG1sbnM6eG1wTU09Imh0dHA6Ly9ucy5hZG9iZS5jb20veGFwLzEuMC9tbS8iIHhtbG5zOnN0UmVmPSJodHRwOi8vbnMuYWRvYmUuY29tL3hhcC8xLjAvc1R5cGUvUmVzb3VyY2VSZWYjIiB4bWxuczp4bXA9Imh0dHA6Ly9ucy5hZG9iZS5jb20veGFwLzEuMC8iIHhtcE1NOk9yaWdpbmFsRG9jdW1lbnRJRD0ieG1wLmRpZDpjNWY4NTRmNi0xNDgyLTRhOTQtYTJkNy1hZGUyZjBmZjE1YjgiIHhtcE1NOkRvY3VtZW50SUQ9InhtcC5kaWQ6RTVDMUM5OUJFNkJBMTFFODlCQjRGNDc4NDExODRFNjUiIHhtcE1NOkluc3RhbmNlSUQ9InhtcC5paWQ6RTVDMUM5OUFFNkJBMTFFODlCQjRGNDc4NDExODRFNjUiIHhtcDpDcmVhdG9yVG9vbD0iQWRvYmUgUGhvdG9zaG9wIENDIDIwMTUgKE1hY2ludG9zaCkiPiA8eG1wTU06RGVyaXZlZEZyb20gc3RSZWY6aW5zdGFuY2VJRD0ieG1wLmlpZDo2OEI4MkI3OTg4RjcxMUU4OEVEMTk5QTRBNTFEMUREQSIgc3RSZWY6ZG9jdW1lbnRJRD0ieG1wLmRpZDo2OEI4MkI3QTg4RjcxMUU4OEVEMTk5QTRBNTFEMUREQSIvPiA8L3Jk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";
  var mapClearBtn = null;
  function buildMapClearBtn() {
    if (mapClearBtn || !doc.body) return;
    mapClearBtn = doc.createElement("img");
    mapClearBtn.src = MAP_CLEAR_IMG;
    mapClearBtn.title = "Clear all map markers";
    mapClearBtn.draggable = false;
    mapClearBtn.style.cssText = "position:fixed;display:none;z-index:2147483647;cursor:pointer;user-select:none;";
    ["mousedown", "mouseup", "pointerdown", "pointerup", "wheel", "contextmenu"].forEach(function (n) {
      mapClearBtn.addEventListener(n, function (ev) { ev.stopPropagation(); }, false);
    });
    mapClearBtn.addEventListener("click", function (ev) {
      ev.stopPropagation();
      mapMarkers.length = 0;
      closeMapInput();
    }, false);
    doc.body.appendChild(mapClearBtn);
  }

  var mapClearHold = false, mapClearHoldT = 0;
  function holdMapClear() {
    if (mapClearBtn && mapClearBtn._d === "block") {
      mapClearHold = true;
      mapClearHoldT = performance.now();
      setDisp(mapClearBtn, "none");
    }
  }
  W.addEventListener("keydown", function (e) {
    if (e.repeat || e.ctrlKey || e.altKey || e.metaKey) return;
    if (isTyping(e.target)) return;
    if ((e.key || "").toLowerCase() !== "m") return;
    if (mapClearHold) { mapClearHold = false; return; }
    holdMapClear();
  }, true);
  W.addEventListener("mousedown", function (e) {
    try {
      if (e.button !== 0 || !mapRect || !mapCanvas || e.target !== mapCanvas) return;
      if (!mapClearBtn || mapClearBtn._d !== "block") return;
      var cr = mapCanvas.getBoundingClientRect();
      var px = (e.clientX - cr.left) * mapCanvas.width / cr.width;
      var py = (e.clientY - cr.top) * mapCanvas.height / cr.height;
      var outside = px < mapRect.x || px > mapRect.x + mapRect.w || py < mapRect.y || py > mapRect.y + mapRect.h;
      if (outside) holdMapClear();
    } catch (err) {}
  }, true);

  function updateMapClearBtn(rect) {
    buildMapClearBtn();
    if (!mapClearBtn) return;
    var open = mapIsOpen() && mapCanvas && mapCanvas.isConnected;
    if (!open) mapClearHold = false;
    else if (mapClearHold && performance.now() - mapClearHoldT > 3000) mapClearHold = false;
    if (!open || mapClearHold) { setDisp(mapClearBtn, "none"); return; }
    var r = rect(mapCanvas);
    var kx = r.width / mapCanvas.width, ky = r.height / mapCanvas.height;
    var l = r.left + MAP_CLEAR_X * kx, t = r.top + MAP_CLEAR_Y * ky;
    var w = MAP_CLEAR_SIZE * kx, h = MAP_CLEAR_SIZE * ky;
    if (mapClearBtn._l !== l || mapClearBtn._tp !== t || mapClearBtn._w !== w || mapClearBtn._h !== h) {
      mapClearBtn._l = l; mapClearBtn._tp = t; mapClearBtn._w = w; mapClearBtn._h = h;
      mapClearBtn.style.left = l + "px";
      mapClearBtn.style.top = t + "px";
      mapClearBtn.style.width = w + "px";
      mapClearBtn.style.height = h + "px";
    }
    setDisp(mapClearBtn, "block");
  }

  var drawHandler = {
    apply: function (f, self, args) {
      var img = args[0], kind = 0;
      if (img && typeof img === "object" && !imgSkip.has(img)) {
        try { kind = classify(img); } catch (e) {}
      }
      if (kind === 0) return rApply(f, self, args);
      if (kind === 3) {
        var r = rApply(f, self, args);
        try { mapDraw(self, args); } catch (e) {}
        return r;
      }
      try { clockDraw(self, kind); } catch (e) {}
      return rApply(f, self, args);
    }
  };

  function hookGameCanvas() {
    if (hookedDraw) return true;
    var c = doc.getElementById("can");
    if (!c || !c.getContext) return false;
    var x = c.getContext("2d");
    if (!x) return false;
    draw0 = x.drawImage;
    x.drawImage = new Proxy(draw0, drawHandler);
    hookedDraw = true;
    return true;
  }
  function hookPrototype() {
    if (hookedDraw) return;
    try {
      var proto = W.CanvasRenderingContext2D.prototype;
      var d = Object.getOwnPropertyDescriptor(proto, "drawImage");
      draw0 = d.value;
      Object.defineProperty(proto, "drawImage", { configurable: d.configurable, enumerable: d.enumerable, writable: d.writable, value: new Proxy(draw0, drawHandler) });
      hookedDraw = true;
    } catch (e) {}
  }
  if (doc.readyState === "loading") doc.addEventListener("DOMContentLoaded", hookGameCanvas, false); else hookGameCanvas();
  W.addEventListener("load", function () { if (!hookGameCanvas()) hookPrototype(); }, false);

  function isFullscreen() {
    return !!doc.fullscreenElement ||
      (W.innerWidth >= screen.width - 2 && W.innerHeight >= screen.height - 2);
  }
  var clockBox = doc.createElement("div");
  clockBox.style.cssText = "position:fixed;z-index:2147483647;color:#fff;font-family:monospace;font-weight:bold;" +
    "text-shadow:1px 1px 2px #000,-1px -1px 2px #000;pointer-events:none;white-space:pre;line-height:1.3;display:none";
  function attachClock() { doc.documentElement.appendChild(clockBox); }
  if (doc.documentElement) attachClock(); else doc.addEventListener("DOMContentLoaded", attachClock);

  var aliveBox = doc.createElement("div");
  aliveBox.style.cssText = clockBox.style.cssText;
  function attachAlive() { doc.documentElement.appendChild(aliveBox); }
  if (doc.documentElement) attachAlive(); else doc.addEventListener("DOMContentLoaded", attachAlive);

  setInterval(function () {
    if (doc.hidden) return;
    var rc = null, rr = null;
    function rect(c) { if (c !== rc) { rc = c; rr = c.getBoundingClientRect(); } return rr; }
    var pos = isFullscreen() ? POS_FULL : POS_WIN;

    try {
      if (angle === null || !canvas) setDisp(clockBox, "none");
      else {
        var r = rect(canvas);
        var sx = r.width / canvas.width, sy = r.height / canvas.height;
        placeBox(clockBox, r.left + pos.x * sx, r.top + pos.y * sy, 16 * sy);
        setDisp(clockBox, "block");

        var age = (performance.now() - lastDraw) / 1000;
        var est = Math.min(180, angle + (age > 2 ? 0 : age * RATE));
        var left = Math.ceil((180 - est) / RATE);
        setText(clockBox,
          "Next-" + pad(Math.floor(left / 60)) + ":" + pad(left % 60) + "\n" +
          "Days: " + days + "  Nights: " + nights);
      }
    } catch (e) {}

    try {
      var cv = canvas || doc.getElementById("can");
      if (!cv || !inGame()) setDisp(aliveBox, "none");
      else {
        var ra = rect(cv);
        var ax = ra.width / cv.width, ay = ra.height / cv.height;
        var fs = 16 * ay;
        var secs = aliveStart === null ? 0 : Math.max(0, Math.floor((Date.now() - aliveStart) / 1000));
        placeBox(aliveBox, ra.left + pos.x * ax, ra.top + pos.y * ay - fs * 1.3, fs);
        setText(aliveBox, "Alive- " + pad(Math.floor(secs / 60)) + ":" + pad(secs % 60));
        setDisp(aliveBox, "block");
      }
    } catch (e) {}

    try { updateMapClearBtn(rect); } catch (e) {}
  }, 100);

  var teamKey = null;
  W.addEventListener("keydown", function (e) {
    if (e.altKey && e.code === "KeyR") { days = 0; nights = 0; }

    if (e.code === TOGGLE_KEY && !e.repeat && !e.ctrlKey && !e.altKey && !e.metaKey &&
        !isTyping(e.target) && !isTyping(doc.activeElement)) {
      jlHidden = !jlHidden;
      jlRebuild();
    }

    if (e.code === ROSTER_KEY && !e.repeat && !e.ctrlKey && !e.altKey && !e.metaKey &&
        !isTyping(e.target) && !isTyping(doc.activeElement) && rosterToggle) {
      rosterToggle();
    }

    if (teamKey) { try { teamKey(e); } catch (err) {} }
  }, true);

  if (typeof GM_registerMenuCommand === "function") {
    GM_registerMenuCommand("Map markers: clear all", function () { mapMarkers.length = 0; closeMapInput(); });
  }

  function init() {
    var teamCode = GM_getValue("teamCode", "");
    var nick = GM_getValue("nick", "") || "Player" + Math.floor(1000 + Math.random() * 9000);
    var teamOn = GM_getValue("teamOn", false);
    var cid = GM_getValue("cid", "") || Math.random().toString(36).slice(2);

    GM_setValue("nick", nick);
    GM_setValue("cid", cid);

    teamCodeBox = doc.createElement("div");
    teamCodeBox.style.cssText =
      "position:fixed;left:" + CODE_LEFT + "px;top:" + CODE_TOP + "px;z-index:2147483000;" +
      "pointer-events:none;user-select:none;white-space:nowrap;" +
      "font:bold 14px/1.3 Arial,sans-serif;color:#3ddc84;" +
      "text-shadow:-1px -1px 0 #000,1px -1px 0 #000,-1px 1px 0 #000,1px 1px 0 #000;display:none;";
    teamCodeBox.textContent = teamCode;
    doc.body.appendChild(teamCodeBox);
    function refreshCodeLabel() {
      teamCodeBox.textContent = teamCode;
      syncVis();
    }

    var teamLog = doc.createElement("div");
    Object.assign(teamLog.style, {
      position: "fixed",
      left: LOG_LEFT + "px",
      top: LOG_TOP + "px",
      width: "300px",
      zIndex: 2147483000,
      pointerEvents: "none",
      font: "bold 14px/1.3 Arial, sans-serif",
      color: "#fff",
      textShadow: "-1px -1px 0 #000, 1px -1px 0 #000, -1px 1px 0 #000, 1px 1px 0 #000"
    });
    doc.body.appendChild(teamLog);

    function addLine(name, text, isMineMsg, system) {
      var line = doc.createElement("div");
      line.style.cssText = "margin-top:3px;word-wrap:break-word;transition:opacity 1s;";
      if (system) {
        line.style.color = "#aaa";
        line.style.fontWeight = "normal";
        line.textContent = text;
      } else {
        var tag = doc.createElement("span");
        tag.textContent = "[TEAM] ";
        tag.style.color = "#3ddc84";
        var who = doc.createElement("span");
        who.textContent = name + ": ";
        who.style.color = isMineMsg ? "#ffd54f" : "#7ec8ff";
        var msg = doc.createElement("span");
        msg.textContent = text;
        line.append(tag, who, msg);
      }
      teamLog.appendChild(line);
      while (teamLog.children.length > MAX_LINES) teamLog.removeChild(teamLog.firstChild);
      setTimeout(function () { line.style.opacity = "0"; }, FADE_MS);
      setTimeout(function () { if (line.parentNode) line.parentNode.removeChild(line); }, FADE_MS + 1100);
    }
    var sys = function (t) { addLine("", t, false, true); };

    function topic() {
      var c = teamCode.toLowerCase().replace(/[^a-z0-9_-]/g, "").slice(0, 50);
      return c ? "devastteam_" + c : "";
    }

    var ws = null;
    var retry = 0;
    var lastTime = Math.floor(Date.now() / 1000) - 2;
    var seen = new Set();
    var announced = false;
    var fallbackNoted = false;
    var pollBusy = false;
    var pollFails = 0, pollWait = 0;

    // ---- team roster (who is on the team + which server) ----
    var roster = {}, rosterOn = false, announcedServer = "", historyLoaded = false;

    var rosterBox = doc.createElement("div");
    rosterBox.style.cssText =
      "position:fixed;top:8px;left:50%;transform:translateX(-50%);z-index:2147483647;" +
      "font:14px monospace;color:#fff;background:rgba(0,0,0,0.6);padding:4px 10px;" +
      "border-radius:4px;white-space:pre;pointer-events:none;display:none;";
    doc.body.appendChild(rosterBox);

    function ago(ms) {
      var s = Math.max(0, Math.floor((Date.now() - ms) / 1000));
      return pad(Math.floor(s / 60)) + ":" + pad(s % 60);
    }

    function rosterRebuild() {
      if (!rosterOn) { setDisp(rosterBox, "none"); return; }
      var ids = Object.keys(roster);
      var lines = ["Team (" + (ids.length + 1) + ")  [T]",
                   nick + " (you): " + (myServer || "?")];
      ids.forEach(function (k) {
        var r = roster[k];
        lines.push(r.n + ": " + r.s + "  [" + ago(r.t) + "]");
      });
      setText(rosterBox, lines.join("\n"));
      setDisp(rosterBox, "block");
    }

    rosterToggle = function () { rosterOn = !rosterOn; rosterRebuild(); };
    setInterval(function () { if (rosterOn && !doc.hidden) rosterRebuild(); }, 1000);

    function sendPresence(kind) {
      var t = topic();
      if (!t) return;
      var body = JSON.stringify({ c: cid, n: nick, p: kind, s: myServer });
      var url = "https://" + RELAY + "/" + t;
      if (kind === "bye" && navigator.sendBeacon) {
        try { if (navigator.sendBeacon(url, body)) return; } catch (e) {}
      }
      try {
        GM_xmlhttpRequest({ method: "POST", url: url, headers: { "Content-Type": "text/plain" }, data: body, timeout: 8000 });
      } catch (e) {}
    }

    function handlePresence(d, m) {
      if (d.p === "bye") { delete roster[d.c]; rosterRebuild(); return; }
      var ts = m && m.time ? m.time * 1000 : Date.now();
      roster[d.c] = { n: String(d.n || "?").slice(0, 24), s: String(d.s || "?").slice(0, 32), t: ts };
      if (d.p === "hi" && myServer && Date.now() - ts < 10000)
        setTimeout(function () { sendPresence("up"); }, Math.random() * 1500);
      rosterRebuild();
    }

    function loadPresenceHistory() {
      var t = topic();
      if (!t || historyLoaded) return;
      historyLoaded = true;
      GM_xmlhttpRequest({
        method: "GET",
        url: "https://" + RELAY + "/" + t + "/json?poll=1&since=12h",
        timeout: 10000,
        onload: function (r) {
          if (r.status >= 400) { historyLoaded = false; return; }
          (r.responseText || "").split("\n").forEach(function (ln) {
            if (!ln.trim()) return;
            var m, d;
            try { m = JSON.parse(ln); d = JSON.parse(m.message); } catch (e) { return; }
            if (m.event !== "message" || !d || !d.p || d.c === cid) return;
            if (m.id) seen.add(m.id);
            handlePresence(d, m);
          });
        },
        onerror: function () { historyLoaded = false; },
        ontimeout: function () { historyLoaded = false; }
      });
    }

    // announce on connect / server change
    setInterval(function () {
      if (!topic() || !myServer || !ws || ws.readyState !== 1) return;
      if (myServer !== announcedServer) {
        sendPresence(announcedServer ? "up" : "hi");
        announcedServer = myServer;
      }
    }, 2000);
    W.addEventListener("beforeunload", function () { sendPresence("bye"); });

    function handleEvent(m) {
      if (!m || m.event !== "message") return;
      if (m.time && m.time > lastTime) lastTime = m.time;
      if (m.id) {
        if (seen.has(m.id)) return;
        seen.add(m.id);
        if (seen.size > 500) seen.delete(seen.values().next().value);
      }
      var d;
      try { d = JSON.parse(m.message); } catch (e) { return; }
      if (!d || d.c === cid) return;
      if (d.p) { handlePresence(d, m); return; }
      addLine(String(d.n || "?").slice(0, 24), String(d.t || "").slice(0, MAX_LEN), false);
    }

    function disconnect() {
      if (ws) {
        var old = ws;
        ws = null;
        try { old.close(); } catch (e) {}
      }
    }

    function connect() {
      disconnect();
      var t = topic();
      if (!t) return;
      var sock;
      try {
        sock = new WebSocket("wss://" + RELAY + "/" + t + "/ws?since=" + lastTime);
      } catch (e) {
        sys("Team chat: WebSocket unavailable, using fallback.");
        return;
      }
      ws = sock;
      sock.onopen = function () {
        retry = 0;
        announcedServer = "";
        loadPresenceHistory();
        if (!announced) announced = true;
      };
      sock.onmessage = function (ev) {
        var m;
        try { m = JSON.parse(ev.data); } catch (e) { return; }
        handleEvent(m);
      };
      sock.onclose = function () {
        if (ws !== sock) return;
        retry++;
        setTimeout(function () { if (ws === sock) connect(); }, Math.min(30000, 1000 * Math.pow(2, retry)));
      };
      sock.onerror = function () {};
    }

    function pollFail() { pollBusy = false; pollFails++; pollWait = Math.min(14, pollFails * 2); }

    function poll() {
      var t = topic();
      if (!t || pollBusy) return;
      if (ws && ws.readyState === 1) return;
      if (pollWait > 0) { pollWait--; return; }
      pollBusy = true;
      GM_xmlhttpRequest({
        method: "GET",
        url: "https://" + RELAY + "/" + t + "/json?poll=1&since=" + lastTime,
        onload: function (r) {
          if (r.status >= 400) { pollFail(); return; }
          pollBusy = false;
          pollFails = 0;
          if (!fallbackNoted) {
            fallbackNoted = true;
            sys("Team chat: using fallback connection.");
            if (!announced) {
              announced = true;
              sys("Team chat connected (code: " + teamCode + ")");
            }
          }
          (r.responseText || "").split("\n").forEach(function (ln) {
            if (!ln.trim()) return;
            var m;
            try { m = JSON.parse(ln); } catch (e) { return; }
            handleEvent(m);
          });
        },
        onerror: pollFail,
        ontimeout: pollFail,
        timeout: 8000
      });
    }
    setInterval(poll, POLL_MS);

    function sendTeam(text) {
      text = text.slice(0, MAX_LEN);
      var body = JSON.stringify({ c: cid, n: nick, t: text });
      var url = "https://" + RELAY + "/" + topic();

      function viaGM(reason) {
        try {
          GM_xmlhttpRequest({
            method: "POST",
            url: url,
            headers: { "Content-Type": "text/plain" },
            data: body,
            timeout: 8000,
            onload: function (r) { if (r.status < 200 || r.status >= 400) sys("Team message failed (" + r.status + ")"); },
            onerror: function () { sys("Team message blocked (" + reason + " + GM error)"); },
            ontimeout: function () { sys("Team message timed out (" + reason + ")"); }
          });
        } catch (e) {
          sys("Team message blocked (" + reason + " + GM exception)");
        }
      }

      var ctrl = null, timer = null;
      try { ctrl = new AbortController(); timer = setTimeout(function () { ctrl.abort(); }, 6000); } catch (e) {}
      fetch(url, { method: "POST", body: body, headers: { "Content-Type": "text/plain" }, signal: ctrl ? ctrl.signal : undefined })
        .then(function (r) {
          clearTimeout(timer);
          if (r.status >= 400) sys("Team message failed (" + r.status + ")");
        })
        .catch(function () { clearTimeout(timer); viaGM("fetch failed"); });

      addLine(nick, text, true);
    }

    var MAP_TILES = 150, MAP_CELLS = 8;
    function gridCell(x, y) {
      var size = MAP_TILES / MAP_CELLS;
      var col = Math.min(MAP_CELLS - 1, Math.max(0, Math.floor(x / size)));
      var row = Math.min(MAP_CELLS - 1, Math.max(0, Math.floor(y / size)));
      return String.fromCharCode(65 + row) + (col + 1);
    }

    onDeath = function (x, y) {
      if (!topic()) return;
      var where = x === null ? "position unknown" : "at " + x + ":" + y + " (" + gridCell(x, y) + ")";
      sendTeam("Dead " + where);
    };

    var wrap = doc.createElement("div");
    Object.assign(wrap.style, {
      position: "fixed",
      display: "none",
      gap: "6px",
      zIndex: 2147483647,
      alignItems: "stretch"
    });
    var teamBtn = doc.createElement("button");
    teamBtn.style.cssText =
      "font:bold 14px Arial,sans-serif;border:2px solid #000;border-radius:6px;cursor:pointer;padding:0 10px;color:#fff;";
    teamBtn.addEventListener("mousedown", function (e) { e.preventDefault(); });
    wrap.append(teamBtn);
    doc.body.appendChild(wrap);

    var panel = doc.createElement("div");
    Object.assign(panel.style, {
      position: "fixed",
      display: "none",
      flexDirection: "row",
      gap: "10px",
      zIndex: 2147483647
    });

    function makeRow(placeholder, maxLen) {
      var row = doc.createElement("div");
      row.style.cssText = "display:flex;gap:6px;align-items:stretch;";
      var input = doc.createElement("input");
      input.type = "text";
      input.placeholder = placeholder;
      input.maxLength = maxLen;
      input.autocomplete = "off";
      input.spellcheck = false;
      input.style.cssText =
        "font:14px Arial,sans-serif;border:2px solid #000;border-radius:6px;padding:3px 6px;width:110px;" +
        "background:#fff;color:#000;outline:none;box-sizing:border-box;";
      var btn = doc.createElement("button");
      btn.textContent = "Set";
      btn.style.cssText =
        "font:bold 13px Arial,sans-serif;border:2px solid #000;border-radius:6px;cursor:pointer;padding:0 10px;" +
        "color:#fff;background:#1f9d55;";
      btn.addEventListener("mousedown", function (e) { e.preventDefault(); });
      row.append(input, btn);
      return { row: row, input: input, btn: btn };
    }

    var codeRow = makeRow("Team code", 50);
    var nickRow = makeRow("Nickname", 24);
    codeRow.input.value = teamCode;
    nickRow.input.value = nick;
    panel.append(codeRow.row, nickRow.row);
    doc.body.appendChild(panel);

    ["keydown", "keyup", "keypress", "mousedown", "mouseup", "click", "pointerdown", "pointerup", "wheel", "contextmenu"].forEach(function (n) {
      panel.addEventListener(n, function (ev) { ev.stopPropagation(); }, false);
    });

    function applyCode() {
      var c = codeRow.input.value.trim();
      var oldCode = teamCode;
      if (c !== oldCode) {
        sendPresence("bye");
        roster = {};
        announcedServer = "";
        historyLoaded = false;
        rosterRebuild();
      }
      teamCode = c;
      GM_setValue("teamCode", teamCode);
      codeRow.input.value = teamCode;
      refreshCodeLabel();
      if (teamCode !== oldCode) {
        announced = false;
        fallbackNoted = false;
        lastTime = Math.floor(Date.now() / 1000) - 2;
        seen.clear();
        retry = 0;
        pollFails = 0; pollWait = 0;
        if (teamCode) connect();
        else { disconnect(); sys("Team code cleared."); }
      } else if (teamCode) {
        sys("Team code unchanged (" + teamCode + ").");
      }
      codeRow.input.blur();
    }

    function applyNick() {
      var n = nickRow.input.value.trim().slice(0, 24);
      if (n) {
        nick = n;
        GM_setValue("nick", nick);
        sys("Nickname set to " + nick + ".");
        sendPresence("up");
      }
      nickRow.input.value = nick;
      nickRow.input.blur();
    }

    codeRow.btn.addEventListener("click", applyCode);
    nickRow.btn.addEventListener("click", applyNick);
    codeRow.input.addEventListener("keydown", function (e) { if (e.key === "Enter") { e.preventDefault(); applyCode(); } });
    nickRow.input.addEventListener("keydown", function (e) { if (e.key === "Enter") { e.preventDefault(); applyNick(); } });

    function refreshBtn() {
      teamBtn.textContent = "TEAM: " + (teamOn ? "ON" : "OFF");
      teamBtn.style.background = teamOn ? "#1f9d55" : "#555";
      teamBtn.title = "Toggle team chat (Tab also works while typing)";
    }

    function toggleTeam() {
      if (!teamOn && !teamCode) {
        sys("Type a team code in the box under the chat and press Set first.");
        return;
      }
      teamOn = !teamOn;
      GM_setValue("teamOn", teamOn);
      refreshBtn();
    }

    teamBtn.addEventListener("click", toggleTeam);
    GM_registerMenuCommand("Team chat: focus team code box", function () { try { codeRow.input.focus(); } catch (e) {} });
    refreshBtn();

    function visible(el) {
      var r = el.getBoundingClientRect();
      if (r.width < 2 || r.height < 2) return false;
      var s = getComputedStyle(el);
      return s.display !== "none" && s.visibility !== "hidden";
    }

    function findChatInput() {
      var all = Array.from(doc.querySelectorAll("input, textarea")).filter(function (el) {
        if (panel.contains(el)) return false;
        if (el === mapInput) return false;
        var t = (el.type || "text").toLowerCase();
        return (el.tagName === "TEXTAREA" || t === "text" || t === "search") && visible(el);
      });
      return (
        all.find(function (el) { return /enter text/i.test(el.placeholder || ""); }) ||
        all.find(function (el) { return /chat/i.test((el.id || "") + " " + (el.className || "")); }) ||
        null
      );
    }

    var lastInput = null, layoutKey = "";
    setInterval(function () {
      if (doc.hidden) return;
      var el = findChatInput();
      if (lastInput && lastInput !== el) lastInput.style.outline = "";
      if (el !== lastInput) layoutKey = "";
      lastInput = el;

      var editing = panel.contains(doc.activeElement);

      if (!el) {
        setDisp(wrap, "none");
        if (!editing) setDisp(panel, "none");
        layoutKey = "";
        return;
      }

      var r = el.getBoundingClientRect();
      var key = teamOn + "|" + r.left + "|" + r.top + "|" + r.right + "|" + r.bottom + "|" + r.height + "|" + W.innerWidth;
      if (key === layoutKey && wrap._d === "flex" && panel._d === "flex") return;
      layoutKey = key;

      el.style.outline = teamOn ? "2px solid #3ddc84" : "";

      setDisp(wrap, "flex");
      wrap.style.height = Math.max(r.height, 28) + "px";
      var w = wrap.offsetWidth;
      var left = r.right + 8;
      if (left + w > W.innerWidth) left = r.left - w - 8;
      wrap.style.left = left + "px";
      wrap.style.top = r.top + "px";

      setDisp(panel, "flex");
      panel.style.left = r.left + "px";
      panel.style.top = (r.bottom + 6) + "px";
    }, 150);

    teamKey = function (e) {
      var el = e.target;
      if (!el || (el.tagName !== "INPUT" && el.tagName !== "TEXTAREA")) return;
      if (panel.contains(el)) return;
      if (el === mapInput) return;
      if (el !== findChatInput()) return;

      if (e.key === "Tab") {
        e.preventDefault();
        e.stopPropagation();
        toggleTeam();
        return;
      }

      if (e.key === "Enter" && teamOn) {
        var text = el.value.trim();
        if (!text) return;
        if (!topic()) {
          sys("Set a team code in the box under the chat first.");
        } else {
          sendTeam(text);
        }
        el.value = "";
        el.dispatchEvent(new W.Event("input", { bubbles: true }));
      }
    };

    refreshCodeLabel();
    if (teamCode) connect();
  }

  if (doc.body) init();
  else doc.addEventListener("DOMContentLoaded", init);
})();
