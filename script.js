/* Living ASCII — a portrait that types itself onto a black screen.
   Reveal sweep -> slow zoom to the face -> blinking eyes -> letters that scatter from the cursor. */
(function () {
  'use strict';

  var P = window.PORTRAIT;
  var COLS = P.cols, ROWS = P.rows;
  var CHAR_ASPECT = 0.55;

  /* ---------- timings (seconds) ---------- */
  var DELAY = 0.5;          // black screen before the first letters
  var SWEEP = 5.5;          // top-to-bottom reveal
  var SCRAMBLE = 0.45;      // how long a cell flickers before it settles
  var ZOOM_START = DELAY + SWEEP + 0.3;
  var ZOOM_DUR = 4.8;
  var START_SCALE = 0.72;

  var reduceMotion = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  /* ---------- glyph bands (dim -> bright) ---------- */
  var BANDS = [
    [1,  8,  ['.', ',', "'"]],
    [9,  17, [':', ';', '-']],
    [18, 27, ['=', '+', '!']],
    [28, 39, ['?', '*', '%']],
    [40, 51, ['#', '8', '%']],
    [52, 63, ['@', '0', '8']]
  ];
  var GLYPHS = [], GINDEX = {};
  BANDS.forEach(function (b) {
    b[2].forEach(function (c) { if (!(c in GINDEX)) { GINDEX[c] = GLYPHS.length; GLYPHS.push(c); } });
  });
  var ALPHA_STEPS = 6;

  function hash(a, b) {
    var x = (Math.imul(a, 374761393) + Math.imul(b, 668265263)) | 0;
    x = Math.imul(x ^ (x >>> 13), 1274126177);
    return ((x ^ (x >>> 16)) >>> 0);
  }

  function glyphFor(level, vh) {
    if (level < 1) return -1;
    var arr = BANDS[BANDS.length - 1][2];
    for (var i = 0; i < BANDS.length; i++) {
      if (level >= BANDS[i][0] && level <= BANDS[i][1]) { arr = BANDS[i][2]; break; }
    }
    var gi = GINDEX[arr[vh % arr.length]];
    var a = Math.round(Math.pow(level / 63, 0.75) * (ALPHA_STEPS - 1));
    a = a < 0 ? 0 : a > ALPHA_STEPS - 1 ? ALPHA_STEPS - 1 : a;
    return gi * ALPHA_STEPS + a;           // packed: glyph * steps + alpha
  }

  /* ---------- per-cell data ---------- */
  var N = COLS * ROWS;
  var level = new Uint8Array(N);
  var variant = new Uint8Array(N);
  var packed = new Int16Array(N);          // current glyph/alpha, -1 = empty
  var revealAt = new Float32Array(N);
  var ox = new Float32Array(N), oy = new Float32Array(N), glow = new Float32Array(N);
  var cells = [];                           // indices that ever show something

  var blinkOpen = [], blinkClosed = [];
  P.blink.forEach(function (b) { blinkOpen.push(0); blinkClosed.push(b[1]); });

  (function init() {
    for (var y = 0; y < ROWS; y++) {
      var row = P.levels[y];
      for (var x = 0; x < COLS; x++) {
        var i = y * COLS + x;
        level[i] = row.charCodeAt(x) - 48;
        variant[i] = hash(i, 7) & 255;
        packed[i] = glyphFor(level[i], variant[i]);
        var rnd = (hash(i, 99) & 1023) / 1023;
        revealAt[i] = DELAY + (y / ROWS) * SWEEP * 0.82 + rnd * SWEEP * 0.18 + (x / COLS) * 0.15;
      }
    }
    // cells that may be visible: anything lit, plus the blink cells
    var isBlink = {};
    P.blink.forEach(function (b, k) { isBlink[b[0]] = true; blinkOpen[k] = level[b[0]]; });
    for (var j = 0; j < N; j++) if (level[j] > 0 || isBlink[j]) cells.push(j);
  })();

  /* ---------- fine eye layer (eyes drawn at 2x detail, traced from the reference photo) ---------- */
  var fGx = [], fGy = [], fOpen = [], fClosed = [], fVar = [], fRowFrac = [], fParent = [], fPacked = [];
  var FINE = 2, fOx, fOy, fGlow, lastEyeB = -1;
  (P.eyeLayer || []).forEach(function (E) {
    FINE = E.f;
    var fh = E.rows * E.f, fw = E.cols * E.f;
    for (var v = 0; v < fh; v++) {
      for (var u = 0; u < fw; u++) {
        if (E.mask[(v / E.f) | 0].charAt((u / E.f) | 0) !== '1') continue;
        var o = E.open[v].charCodeAt(u) - 48, c = E.closed[v].charCodeAt(u) - 48;
        if (o < 1 && c < 1) continue;
        var k = fGx.length;
        fGx.push(E.col0 + u / E.f); fGy.push(E.row0 + v / E.f);
        fOpen.push(o); fClosed.push(c);
        fVar.push(hash(k, 31) & 255);
        fRowFrac.push(v / (fh - 1));
        fParent.push((E.row0 + ((v / E.f) | 0)) * COLS + (E.col0 + ((u / E.f) | 0)));
        fPacked.push(glyphFor(o, fVar[k]));
      }
    }
  });
  fOx = new Float32Array(fGx.length); fOy = new Float32Array(fGx.length); fGlow = new Float32Array(fGx.length);

  function updateEyes(b) {
    if (b === lastEyeB) return;
    lastEyeB = b;
    for (var k = 0; k < fGx.length; k++) {
      // lid sweeps down: top rows close first, bottom rows last
      var f = b * 1.5 - fRowFrac[k] * 0.5;
      f = f < 0 ? 0 : f > 1 ? 1 : f;
      fPacked[k] = glyphFor(Math.round(fOpen[k] + (fClosed[k] - fOpen[k]) * f), fVar[k]);
    }
  }

  /* ---------- canvas / layout ---------- */
  var canvas = document.getElementById('stage');
  var ctx = canvas.getContext('2d');
  var W = 0, H = 0, dpr = 1;
  var cellW = 0, cellH = 0, portraitW = 0, portraitH = 0, finalZoom = 1.6;
  var atlas = null, tileW = 0, tileH = 0;

  function buildAtlas() {
    tileH = Math.max(8, Math.min(56, Math.ceil(cellH * finalZoom * dpr)));
    tileW = Math.max(5, Math.round(tileH * CHAR_ASPECT));
    atlas = document.createElement('canvas');
    atlas.width = tileW * GLYPHS.length;
    atlas.height = tileH * ALPHA_STEPS;
    var a = atlas.getContext('2d');
    a.textAlign = 'center';
    a.textBaseline = 'middle';
    a.font = '700 ' + (tileW / 0.6) + 'px "Courier New", Courier, monospace';
    for (var g = 0; g < GLYPHS.length; g++) {
      for (var s = 0; s < ALPHA_STEPS; s++) {
        var alpha = 0.26 + 0.74 * (s / (ALPHA_STEPS - 1));
        a.fillStyle = 'rgba(255,255,255,' + alpha.toFixed(3) + ')';
        a.fillText(GLYPHS[g], g * tileW + tileW / 2, s * tileH + tileH * 0.54);
      }
    }
  }

  function layout() {
    dpr = Math.min(window.devicePixelRatio || 1, 2.5);
    W = window.innerWidth; H = window.innerHeight;
    canvas.width = Math.round(W * dpr);
    canvas.height = Math.round(H * dpr);
    cellH = Math.min((H * 0.9) / ROWS, (W * 0.92) / (COLS * CHAR_ASPECT));
    cellW = cellH * CHAR_ASPECT;
    portraitW = cellW * COLS;
    portraitH = cellH * ROWS;
    var faceTarget = Math.min(W * 0.55, H * 0.38);                 // on-screen width we want the face to reach
    finalZoom = Math.max(1.5, Math.min(3.2, faceTarget / (0.40 * portraitW)));
    buildAtlas();
  }
  window.addEventListener('resize', layout);
  layout();

  /* ---------- pointer ---------- */
  var mouse = { x: -9999, y: -9999, on: false };
  window.addEventListener('pointermove', function (e) { mouse.x = e.clientX; mouse.y = e.clientY; mouse.on = true; });
  window.addEventListener('pointerdown', function (e) { mouse.x = e.clientX; mouse.y = e.clientY; mouse.on = true; });
  window.addEventListener('pointerup', function (e) { if (e.pointerType !== 'mouse') mouse.on = false; });
  document.addEventListener('pointerleave', function () { mouse.on = false; });
  window.addEventListener('blur', function () { mouse.on = false; });

  /* ---------- blinking ---------- */
  var blinkStart = -1, blinkQueue = [], nextBlink = DELAY + SWEEP + 1.2, lastB = -1;
  var CLOSE = 0.09, HOLD = 0.05, OPEN = 0.15;

  function blinkAmount(t) {
    if (blinkStart < 0) {
      if (t >= nextBlink) {
        blinkStart = t;
        if (Math.random() < 0.25) blinkQueue.push(t + 0.3);          // occasional double blink
        nextBlink = t + 2.4 + Math.random() * 3.4;
      } else if (blinkQueue.length && t >= blinkQueue[0]) {
        blinkStart = blinkQueue.shift();
      } else return 0;
    }
    var d = t - blinkStart;
    if (d < CLOSE) return d / CLOSE;
    if (d < CLOSE + HOLD) return 1;
    if (d < CLOSE + HOLD + OPEN) return 1 - (d - CLOSE - HOLD) / OPEN;
    blinkStart = -1;
    return 0;
  }

  function applyBlink(b) {
    if (b === lastB) return;
    lastB = b;
    for (var k = 0; k < P.blink.length; k++) {
      var i = P.blink[k][0];
      var lv = Math.round(blinkOpen[k] + (blinkClosed[k] - blinkOpen[k]) * b);
      packed[i] = glyphFor(lv, variant[i]);
    }
  }

  /* ---------- camera ---------- */
  function ease(x) { x = x < 0 ? 0 : x > 1 ? 1 : x; return x * x * (3 - 2 * x); }
  function easeOut(x) { x = x < 0 ? 0 : x > 1 ? 1 : x; return 1 - Math.pow(1 - x, 3); }

  /* ---------- main loop ---------- */
  var t0 = performance.now() - (reduceMotion ? (ZOOM_START + ZOOM_DUR + 1) * 1000 : 0);
  var lastT = 0;

  function frame(now) {
    var t = (now - t0) / 1000;
    var dt = Math.min(0.05, Math.max(0.001, t - lastT)); lastT = t;

    /* camera */
    var zin = ease((t - ZOOM_START) / ZOOM_DUR);
    var s = START_SCALE + (1 - START_SCALE) * easeOut(t / (DELAY + SWEEP));
    s = s + (finalZoom - 1) * zin;
    if (t > ZOOM_START + ZOOM_DUR) s *= 1 + 0.006 * Math.sin(t * 0.55);      // slow breathing
    var fx = (portraitW / 2) + (P.face.x * cellW - portraitW / 2) * zin;
    var fy = (portraitH / 2) + (P.face.y * cellH - portraitH / 2) * zin;
    var ax = W / 2, ay = H / 2 + (H * 0.37 - H / 2) * zin;
    var tx = ax - fx * s, ty = ay - fy * s;

    /* blink */
    var bAmt = 0;
    if (t > DELAY + SWEEP + 0.8) { bAmt = blinkAmount(t); applyBlink(bAmt); }
    updateEyes(bAmt);

    /* mouse in portrait space */
    var mx = (mouse.x - tx) / s, my = (mouse.y - ty) / s;
    var R = Math.max(80, Math.min(W, H) * 0.13) / s;
    var R2 = R * R;
    var scrambleTick = Math.floor(t / 0.07);

    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.fillStyle = '#000';
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.setTransform(dpr * s, 0, 0, dpr * s, tx * dpr, ty * dpr);

    var ease_k = 1 - Math.pow(0.0008, dt);       // frame-rate independent smoothing
    for (var n = 0; n < cells.length; n++) {
      var i = cells[n];
      var rt = revealAt[i];
      if (t < rt - SCRAMBLE) continue;

      var x = i % COLS, y = (i / COLS) | 0;
      var px = x * cellW, py = y * cellH;
      var gi, ai, p = packed[i];

      /* pointer repulsion */
      var targetX = 0, targetY = 0, targetG = 0;
      if (mouse.on) {
        var dx = px + cellW / 2 - mx, dy = py + cellH / 2 - my;
        var d2 = dx * dx + dy * dy;
        if (d2 < R2) {
          var d = Math.sqrt(d2) || 0.001, f = 1 - d / R;
          targetX = (dx / d) * f * f * cellW * 6;
          targetY = (dy / d) * f * f * cellH * 3.5;
          targetG = f;
        }
      }
      ox[i] += (targetX - ox[i]) * ease_k;
      oy[i] += (targetY - oy[i]) * ease_k;
      glow[i] += (targetG - glow[i]) * ease_k;

      if (t < rt) {
        /* decoding flicker before the cell settles */
        var hv = hash(i, scrambleTick);
        if ((hv & 3) === 0) continue;
        gi = (hv >>> 3) % GLYPHS.length;
        ai = 2 + ((hv >>> 9) % 4);
      } else {
        if (p < 0) continue;
        gi = (p / ALPHA_STEPS) | 0;
        ai = p % ALPHA_STEPS;
        var age = t - rt;
        if (age < 0.3) ai = Math.min(ALPHA_STEPS - 1, ai + Math.round((1 - age / 0.3) * 3));   // settle flash
        if (glow[i] > 0.12) {
          var hv2 = hash(i, Math.floor(t / 0.09));
          gi = hv2 % GLYPHS.length;
          ai = Math.min(ALPHA_STEPS - 1, ai + 2);
        }
      }

      ctx.drawImage(atlas, gi * tileW, ai * tileH, tileW, tileH, px + ox[i], py + oy[i], cellW, cellH);
    }

    /* fine eye layer: same reveal, pointer scatter and flicker as the main cells, at half the cell size */
    var fw_ = cellW / FINE, fh_ = cellH / FINE;
    for (var k = 0; k < fGx.length; k++) {
      var rt2 = revealAt[fParent[k]];
      if (t < rt2 - SCRAMBLE) continue;
      var qx = fGx[k] * cellW, qy = fGy[k] * cellH;
      var tX = 0, tY = 0, tG = 0;
      if (mouse.on) {
        var ddx = qx + fw_ / 2 - mx, ddy = qy + fh_ / 2 - my;
        var dd2 = ddx * ddx + ddy * ddy;
        if (dd2 < R2) {
          var dd = Math.sqrt(dd2) || 0.001, ff = 1 - dd / R;
          tX = (ddx / dd) * ff * ff * cellW * 6;
          tY = (ddy / dd) * ff * ff * cellH * 3.5;
          tG = ff;
        }
      }
      fOx[k] += (tX - fOx[k]) * ease_k;
      fOy[k] += (tY - fOy[k]) * ease_k;
      fGlow[k] += (tG - fGlow[k]) * ease_k;

      var gi2, ai2, pk = fPacked[k];
      if (t < rt2) {
        var hv3 = hash(k + 100003, scrambleTick);
        if ((hv3 & 3) === 0) continue;
        gi2 = (hv3 >>> 3) % GLYPHS.length;
        ai2 = 2 + ((hv3 >>> 9) % 4);
      } else {
        if (pk < 0) continue;
        gi2 = (pk / ALPHA_STEPS) | 0;
        ai2 = pk % ALPHA_STEPS;
        var age2 = t - rt2;
        if (age2 < 0.3) ai2 = Math.min(ALPHA_STEPS - 1, ai2 + Math.round((1 - age2 / 0.3) * 3));
        if (fGlow[k] > 0.12) {
          gi2 = hash(k + 100003, Math.floor(t / 0.09)) % GLYPHS.length;
          ai2 = Math.min(ALPHA_STEPS - 1, ai2 + 2);
        }
      }
      ctx.drawImage(atlas, gi2 * tileW, ai2 * tileH, tileW, tileH, qx + fOx[k], qy + fOy[k], fw_, fh_);
    }

    requestAnimationFrame(frame);
  }
  requestAnimationFrame(frame);
})();
