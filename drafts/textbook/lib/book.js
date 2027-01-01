// Graphs of the textbook. A figure is declared once and drawn from its controls:
//   Book.figure("name", {height, controls: {n: {label, min, max, step, value, show}}, choices: {k: {label, options: [[value, name]], value}},
//                        draw(v, g), legend(v), caption(v)})
// Labels use a short markup: *italic*, _{subscript}, ^{superscript}, @ for the strain rate (epsilon with a dot). An index or an exponent
// can contain italic letters and an index of its own: ^{*n*_{i}}.
window.Book = (() => {
  const figures = {}, state = {}, $ = id => document.getElementById(id);
  const colour = { blue: "var(--blue)", red: "var(--red)", ink: "var(--ink)", soft: "var(--soft)", gold: "var(--gold)", violet: "var(--violet)", bg: "var(--bg)", wash: "var(--wash)" };
  const C = c => colour[c] || c || colour.ink;
  const pieces = s => [...String(s).matchAll(/\^\{((?:[^{}]|\{[^{}]*\})*)\}|_\{((?:[^{}]|\{[^{}]*\})*)\}|\*([^*]+)\*|@|[^\^_*@]+|[\^_*]/g)];

  // markup to SVG text
  function text(x, y, s, o = {}) {
    let out = "", off = 0, last = "", wide = 0;
    const go = (to, t, a = "") => { out += `<tspan${to === off ? "" : ` dy="${to - off}"`}${a}>${t}</tspan>`; off = to; };
    // an index or an exponent at the height `to`: its letters, and its own index or exponent in a smaller size
    const script = (to, inner, first) => pieces(inner).forEach((m, i) => {
      const a = i ? "" : first, [dy, t] = m[1] !== undefined ? [-3, m[1]] : m[2] !== undefined ? [3, m[2]] : [0, m[3] ?? m[0]];
      go(to + dy, t, ` font-size="${dy ? 8.5 : 10.5}"${m[3] !== undefined ? ' font-style="italic"' : ""}${a}`);
    });
    for (const m of pieces(s)) {
      if (m[1] !== undefined) { script(-5, m[1], last === "@" ? ' dx=".12em"' : ""); wide = m[1].length; last = "^"; }
      else if (m[2] !== undefined) { script(4, m[2], last === "^" ? ` dx="${-0.5 * wide}em"` : ""); last = "_"; }
      else if (m[3] !== undefined) { go(0, m[3], ' font-style="italic"'); last = "*"; }
      else if (m[0] === "@") { go(0, "ε", ' font-style="italic"'); go(0, "˙", ' font-style="italic" dx="-.42em"'); last = "@"; }
      else { go(0, m[0]); last = ""; }
    }
    const turn = o.turn ? ` transform="rotate(${o.turn} ${x} ${y})"` : "";
    return `<text x="${(+x).toFixed(1)}" y="${(+y).toFixed(1)}"${turn} class="${o.soft ? "s " : ""}${o.halo === false ? "" : "halo"}" text-anchor="${o.at || "start"}"${o.bold || o.colour ? ` style="${o.bold ? "font-weight:600;" : ""}${o.colour ? `fill:${C(o.colour)}` : ""}"` : ""}>${out}</text>`;
  }
  // markup to HTML
  const html = s => pieces(s).map(m => m[1] !== undefined ? `<sup>${html(m[1])}</sup>` : m[2] !== undefined ? `<sub>${html(m[2])}</sub>` : m[3] !== undefined ? `<i>${m[3]}</i>` : m[0] === "@" ? '<i class="dot">ε</i>' : m[0]).join("");

  const up = v => String(v).replace(/./g, c => c === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[c]);
  const ten = v => v === 0 ? "1" : v === 1 ? "10" : "10" + up(v);                        // 10 to the power v
  const num = (v, d = 2) => (+v).toFixed(d).replace("-", "−");                              // a number with a real minus sign
  const range = (a, b, k = 1) => Array.from({ length: Math.floor((b - a) / k + 1e-9) + 1 }, (_, i) => a + i * k);
  const decades = (a, b, k = 1) => range(a, b, k).map(v => [10 ** v, ten(v)]);             // ticks of a logarithmic axis
  const ticks = (...v) => v.map(x => [x, String(x).replace("-", "−")]);

  // the drawing surface that draw(v, g) receives
  function surface(w, h, name) {
    const out = [], g = { width: w, height: h, points: { all: 0, outside: 0 }, words: [] };
    g.raw = s => { out.push(s); return g; };
    const write = (x, y, s, o) => { g.words.push(s); return g.raw(text(x, y, s, o)); };    // what is written stands in g.words too
    g.text = write;                                      // pixel coordinates
    g.axes = o => {                                                                        // {x: {from, to, log, ticks, label}, y: {...}, box: [left, top, right, bottom]}
      for (const k of ["x", "y"]) if (!o[k] || !o[k].label) throw new Error(`${name}: axis ${k} has no label`);
      const [l, t, r, b] = o.box || [54, 34, w - 14, h - 50], a = { left: l, top: t, right: r, bottom: b };
      const part = (v, q) => q.log ? Math.log(v / q.from) / Math.log(q.to / q.from) : (v - q.from) / (q.to - q.from);
      a.X = v => l + part(v, o.x) * (r - l); a.Y = v => b - part(v, o.y) * (b - t);
      g.raw(`<path d="M${l} ${t - 8}V${b}H${r}" fill="none" stroke="var(--ink)"/>`);
      for (const [v, n] of o.x.ticks || []) g.raw(`<path d="M${a.X(v).toFixed(1)} ${b}v5" stroke="var(--ink)"/><text class="s" x="${a.X(v).toFixed(1)}" y="${b + 20}" text-anchor="middle">${n}</text>`);
      for (const [v, n] of o.y.ticks || []) g.raw(`<path d="M${l} ${a.Y(v).toFixed(1)}h-5" stroke="var(--ink)"/><text class="s" x="${l - 9}" y="${(a.Y(v) + 5).toFixed(1)}" text-anchor="end">${n}</text>`);
      write(r, b + 43, o.x.label, { at: "end" }); write(Math.max(4, l - 46), t - 18, o.y.label);
      const inside = q => (v => v >= Math.min(q.from, q.to) * (1 - 1e-9) - (q.log ? 0 : 1e-9) && v <= Math.max(q.from, q.to) * (1 + 1e-9) + (q.log ? 0 : 1e-9));
      const ix = inside(o.x), iy = inside(o.y);
      a.line = (p, s = {}) => {                                                            // points outside the axes are left out
        const runs = [[]]; for (const q of p) ix(q[0]) && iy(q[1]) ? runs[runs.length - 1].push(q) : runs[runs.length - 1].length && runs.push([]);
        for (const u of runs) if (u.length > 1) g.raw(`<path d="M${u.map(q => a.X(q[0]).toFixed(1) + " " + a.Y(q[1]).toFixed(1)).join("L")}" fill="none" stroke="${C(s.colour)}" stroke-width="${s.width || 2.5}"${s.dash ? ` stroke-dasharray="${s.dash === true ? "6 4" : s.dash}"` : ""}${s.fade ? ` stroke-opacity="${s.fade}"` : ""}/>`);
        return a;
      };
      a.area = (p, s = {}) => { g.raw(`<path d="M${p.map(q => a.X(q[0]).toFixed(1) + " " + a.Y(q[1]).toFixed(1)).join("L")}Z" fill="${C(s.colour)}" fill-opacity="${s.fade || 0.18}"/>`); return a; };
      a.curve = (f, s = {}) => { const k = s.points || 160, [u, v] = [s.from ?? o.x.from, s.to ?? o.x.to]; return a.line(range(0, k).map(i => o.x.log ? u * (v / u) ** (i / k) : u + (v - u) * i / k).map(x => [x, f(x)]), s); };
      a.point = (x, y, s = {}) => {
        if (ix(x) && iy(y)) { g.raw(dot(a.X(x), a.Y(y), C(s.colour || "blue"), s.size || 6, s.open, s.title)); g.points.all++; }
        else if (Number.isFinite(x) && Number.isFinite(y)) { g.points.outside++; g.points.all++; }
        return a;
      };
      a.error = (x, y, e, s = {}) => { const lo = Math.max(y - e, Math.min(o.y.from, o.y.to)), hi = Math.min(y + e, Math.max(o.y.from, o.y.to)); if (ix(x) && hi > lo) g.raw(`<path d="M${a.X(x)} ${a.Y(lo)}V${a.Y(hi)}" stroke="${C(s.colour || "blue")}" stroke-width="2"/>`); return a; };
      a.across = (y, s = {}) => a.line([[o.x.from, y], [o.x.to, y]], { dash: true, width: 1.5, ...s });
      a.up = (x, s = {}) => a.line([[x, o.y.from], [x, o.y.to]], { dash: true, width: 1.5, ...s });
      a.label = (x, y, s, q = {}) => { write(a.X(x) + (q.dx || 0), a.Y(y) + (q.dy || 0), s, q); return a; };
      return a;
    };
    g.arrow = (x1, y1, x2, y2, s = {}) => { const k = Math.atan2(y2 - y1, x2 - x1), e = s.head || 8, p = d => `${(x2 - e * Math.cos(k + d)).toFixed(1)} ${(y2 - e * Math.sin(k + d)).toFixed(1)}`; return g.raw(`<path d="M${x1} ${y1}L${x2} ${y2}M${p(0.5)}L${x2} ${y2}L${p(-0.5)}" fill="none" stroke="${C(s.colour)}" stroke-width="${s.width || 2}"/>`); };
    g.dot = (x, y, s = {}) => g.raw(dot(x, y, C(s.colour || "blue"), s.size || 6, s.open, s.title));
    g.html = () => out.join("");
    return g;
  }
  const dot = (x, y, c, r, open, title) => `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${r}" fill="${open ? "var(--bg)" : c}" stroke="${open ? c : "var(--bg)"}" stroke-width="${open ? 2.5 : 1.5}">${title ? `<title>${title}</title>` : ""}</circle>`;

  // legend entries: [kind, colour, meaning] with the kinds line, dash, thick, dot, open, cross, error, area, full, box, arrow, tee
  const swatch = {
    line: c => `<path d="M1 7H33" stroke="${c}" stroke-width="3"/>`, dash: c => `<path d="M1 7H33" stroke="${c}" stroke-width="2" stroke-dasharray="6 4"/>`, thick: c => `<path d="M1 7H33" stroke="${c}" stroke-width="6"/>`,
    dot: c => dot(17, 7, c, 6), open: c => dot(17, 7, c, 5, true), cross: c => `<path d="M12 2l10 10m0 -10l-10 10" stroke="${c}" stroke-width="3"/>`, error: c => `<path d="M17 0V14" stroke="${c}" stroke-width="2"/>`,
    area: c => `<rect x="3" y="1" width="28" height="12" fill="${c}" fill-opacity=".25" stroke="${c}"/>`, full: c => `<rect x="3" y="1" width="28" height="12" fill="${c}"/>`, box: c => `<rect x="4" y="2" width="26" height="10" fill="none" stroke="${c}" stroke-width="1.5"/>`, tee: c => `<path d="M9 12h16M17 12v-11" stroke="${c}" stroke-width="2.5"/>`, arrow: c => `<path d="M3 7h28m-6 -5l6 5l-6 5" fill="none" stroke="${c}" stroke-width="2"/>`
  };
  const legend = items => (items || []).map(([k, c, t]) => { if (!swatch[k]) throw new Error("legend kind " + k); return `<span><svg viewBox="0 0 34 14" aria-hidden="true">${swatch[k](C(c))}</svg><span>${html(t)}</span></span>`; }).join("");

  // what the caption adds if the axes leave points out, so that no measured point is missing without a word
  const outside = ({ all, outside: n }) => n ? ` ${n} of ${all} ${all === 1 ? "point" : "points"} ${n === 1 ? "lies" : "lie"} outside the axes and ${n === 1 ? "is" : "are"} not drawn.` : "";

  function build(box, name) {
    const f = figures[name], id = box.id || (box.id = "fig-" + name);
    state[id] = {}; let s = "";
    for (const [k, c] of Object.entries(f.controls || {})) { state[id][k] = +c.value; s += `<label for="${id}-${k}"><span>${html(c.label)}</span><output id="${id}-${k}-v"></output><input id="${id}-${k}" type="range" min="${c.min}" max="${c.max}" step="${c.step}" value="${c.value}"></label>`; }
    for (const [k, c] of Object.entries(f.choices || {})) { state[id][k] = c.value ?? c.options[0][0]; s += `<div class="pick" role="group" aria-label="${c.label}" id="${id}-${k}">${c.options.map(([v, n]) => `<button type="button" data-v="${v}">${html(n)}</button>`).join("")}</div>`; }
    box.innerHTML = s + `<svg id="${id}-svg" role="img" aria-label="${f.alt || name}"></svg><div class="key" id="${id}-key"></div><div class="figures" id="${id}-values"></div><figcaption id="${id}-cap"></figcaption>`;
    for (const k in f.controls || {}) $(`${id}-${k}`).addEventListener("input", e => { state[id][k] = +e.target.value; draw(box, name); });
    for (const k in f.choices || {}) $(`${id}-${k}`).addEventListener("click", e => { const b = e.target.closest("button"); if (b) { state[id][k] = b.dataset.v; draw(box, name); } });
  }
  /** How far a text from `left` to `right` has to move so that it lies in a drawing of the width `w`. Of a text that is too long the beginning stays visible. */
  const inward = (left, right, w, rim = 2) => left < rim || right - left > w - 2 * rim ? rim - left : Math.min(0, w - rim - right);
  function keepInside(svg) {
    const frame = svg.getBoundingClientRect(); if (!frame.width) return;
    for (const t of svg.querySelectorAll("text:not([transform])")) { const r = t.getBoundingClientRect(), by = inward(r.left - frame.left, r.right - frame.left, frame.width); if (r.width && Math.abs(by) > 0.5) t.setAttribute("x", +t.getAttribute("x") + by); }
  }
  function draw(box, name) {
    const f = figures[name], id = box.id, v = { ...state[id] }, svg = $(`${id}-svg`);
    try {
      for (const [k, c] of Object.entries(f.controls || {})) $(`${id}-${k}-v`).innerHTML = html(c.show ? c.show(v[k], v) : num(v[k], String(c.step).split(".")[1]?.length || 0));
      for (const k in f.choices || {}) for (const b of $(`${id}-${k}`).children) b.setAttribute("aria-pressed", b.dataset.v === String(v[k]));
      const w = svg.clientWidth >= 260 ? svg.clientWidth : 620, h = typeof f.height === "function" ? f.height(w) : f.height || 360, g = surface(w, h, name);
      f.draw(v, g); svg.setAttribute("viewBox", `0 0 ${w} ${h}`); svg.innerHTML = g.html(); keepInside(svg);
      $(`${id}-key`).innerHTML = legend(f.legend && f.legend(v)); $(`${id}-cap`).innerHTML = (f.caption ? html(f.caption(v)) : "") + outside(g.points);
      $(`${id}-values`).innerHTML = (f.values ? f.values(v) : []).map(([n, t]) => `<div><b>${html(n)}</b>${html(t)}</div>`).join("");
    } catch (e) { console.error(name, e); }
  }
  function start() {
    const boxes = [...document.querySelectorAll("[data-figure]")];
    for (const b of boxes) { const n = b.dataset.figure; if (!figures[n]) { console.error("no figure " + n); continue; } build(b, n); draw(b, n); }
    const all = () => boxes.forEach(b => figures[b.dataset.figure] && draw(b, b.dataset.figure)); let width = 0;
    const wide = new ResizeObserver(() => { const w = document.body.clientWidth; if (w && w !== width) { width = w; requestAnimationFrame(all); } }); wide.observe(document.body);
    const eyes = new IntersectionObserver(l => l.forEach(e => { if (e.isIntersecting) { draw(e.target, e.target.dataset.figure); eyes.unobserve(e.target); } })); boxes.forEach(b => figures[b.dataset.figure] && eyes.observe(b));
    addEventListener("pageshow", all); addEventListener("load", all); document.addEventListener("visibilitychange", () => document.hidden || all());
  }
  const data = name => JSON.parse($("data-" + name).textContent);
  return { figure: (n, f) => { figures[n] = f; }, start, data, num, ten, range, decades, ticks, html, text, surface, outside, inward };
})();
