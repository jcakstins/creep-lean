// Checks the built pages: node check.js [slug ...]. Links, symbols, width, graphs at the ends of their controls, graphs without script.
const fs = require("fs"), path = require("path"), { chromium } = require("playwright");
const HERE = __dirname, SITE = process.env.SITE || path.join(HERE, "site"), book = JSON.parse(fs.readFileSync(path.join(HERE, "book.json"))), symbols = JSON.parse(fs.readFileSync(path.join(HERE, "symbols.json")));
const all = book.chapters.flatMap(c => [c.slug, ...(c.pages || []).map(p => p.slug)]), asked = process.argv.slice(2), slugs = (asked.length ? asked : all).filter(s => fs.existsSync(path.join(SITE, s + ".html"))), faults = [];
const GREEK = "alpha|beta|gamma|delta|epsilon|varepsilon|zeta|eta|theta|vartheta|kappa|lambda|mu|nu|xi|rho|sigma|tau|phi|varphi|chi|psi|omega|Gamma|Delta|Theta|Lambda|Sigma|Phi|Psi|Omega|ell|rate|minrate|strain|tr|Cstar";
function letters(tex) { // base letters of the symbols in a formula
  const s = tex.replace(/\\\\\[[^\]]*\]/g, " ").replace(/\\(text|mathrm|operatorname\*?|begin|end|tag|hspace|mathsf|textit|mbox)\{[^}]*\}/g, " ").replace(/\\(min|max|ln|log|exp|sinh|cosh|tanh|coth|sin|cos|tan|inf|sup|lim|arcsin|arctan|int|sum|prod|frac|dfrac|tfrac|sqrt|left|right|big|Big|bigg|Bigg|quad|qquad|dd|pd|partial|infty)(?![A-Za-z])/g, " ");
  const out = new Set(); for (const m of s.matchAll(new RegExp(`\\\\(${GREEK})(?![A-Za-z])|\\\\[A-Za-z]+|([A-Za-z])`, "g"))) if (m[1]) out.add(m[1]); else if (m[2]) out.add(m[2]); return out;
}
const drawn = {}; for (const f of fs.readdirSync(path.join(HERE, "graphs"))) for (const m of fs.readFileSync(path.join(HERE, "graphs", f), "utf8").matchAll(/Book\.figure\("([^"]+)"/g)) { if (drawn[m[1]]) faults.push(`figure ${m[1]} is declared in ${drawn[m[1]]} and ${f}`); drawn[m[1]] = f; }
for (const n of slugs) { // every letter of a formula is defined on the page
  const src = fs.readFileSync(path.join(HERE, "pages", n + ".html"), "utf8"), known = new Set([...src.matchAll(/<!-- known: (.*?) -->/g)].flatMap(m => m[1].split(/[ ,]+/))), used = new Set();
  for (const m of src.matchAll(/<symbols>([\s\S]*?)<\/symbols>/g)) for (const l of m[1].split("\n").map(x => x.trim()).filter(Boolean)) for (const x of letters(l.startsWith("$") ? l.match(/^\$(.+?)\$/)[1] : symbols[l][0])) known.add(x);
  const text = src.replace(/<!--[\s\S]*?-->|<symbols>[\s\S]*?<\/symbols>|<(pre|code)\b[\s\S]*?<\/\1>/g, "");
  for (const m of text.matchAll(/<eq[^>]*>([\s\S]*?)<\/eq>|\$([^$]+)\$/g)) for (const x of letters((m[1] || m[2]).replace(/&lt;/g, "<"))) used.add(x);
  src.split('<div class="statement">').slice(1).forEach(s => { if (!/<status kind=/.test(s.slice(0, s.indexOf("</div>")))) faults.push(`${n}: statement "${s.match(/<h3>([\s\S]*?)<\/h3>/)?.[1]}" has no status`); });
  const open = [...used].filter(x => !known.has(x)); if (open.length) faults.push(`${n}: symbols without a definition on this page: ${open.join(" ")}`);
}
(async () => {
  const browser = await chromium.launch(), ids = {};
  for (const n of all) if (fs.existsSync(path.join(SITE, n + ".html"))) ids[n] = new Set([...fs.readFileSync(path.join(SITE, n + ".html"), "utf8").matchAll(/\bid="([^"]+)"/g)].map(m => m[1]));
  const still = await (await browser.newContext({ javaScriptEnabled: false, viewport: { width: 390, height: 800 } })).newPage(), tab = await browser.newPage();
  let now = ""; const note = t => t.includes("Failed to load resource") || faults.push(`${now}: ${t}`); tab.on("pageerror", e => note(e.message)); tab.on("console", m => m.type() === "error" && note(m.text()));
  for (now of slugs) {
    for (const w of [1200, 390]) {
      await tab.setViewportSize({ width: w, height: 900 }); await tab.goto(`file://${SITE}/${now}.html`); await tab.waitForTimeout(250); await tab.evaluate(() => document.querySelectorAll("main details").forEach(d => { d.open = true; }));
      faults.push(...(await tab.evaluate(() => {
        const out = [], W = document.documentElement.clientWidth; if (document.documentElement.scrollWidth > W) out.push("wider than the screen");
        for (const m of document.querySelectorAll("main .eq > .katex-display")) if (m.offsetParent && m.scrollWidth > m.clientWidth + 1) out.push("formula wider than its box: " + (m.closest(".eq").id || m.querySelector("annotation")?.textContent.slice(0, 60)));
        for (const t of document.querySelectorAll("figure svg text")) { const r = t.getBoundingClientRect(); if (r.right > W + 1 || r.left < -1) out.push("graph label outside the screen: " + t.textContent); }
        for (const f of document.querySelectorAll("[data-figure]")) {
          const bad = s => { if (/NaN|undefined|Infinity/.test(f.innerHTML)) out.push(f.dataset.figure + ": NaN or undefined " + s); };
          bad("at the start"); if (!f.querySelector(".key").children.length) out.push(f.dataset.figure + ": no legend"); if (!f.querySelector("figcaption").textContent.trim()) out.push(f.dataset.figure + ": no caption");
          for (const i of f.querySelectorAll("input")) { const v = i.value; for (const x of [i.min, i.max, v]) { i.value = x; i.dispatchEvent(new Event("input")); bad(`for ${i.id} = ${x}`); } }
          for (const b of f.querySelectorAll(".pick button")) { b.click(); bad("for " + b.textContent); }
        } return out; })).map(t => `${now} at ${w}: ${t}`));
    }
    for (const h of await tab.evaluate(() => [...document.querySelectorAll("a[href]")].map(a => a.getAttribute("href")))) { if (/^https?:/.test(h)) continue; const [f, id] = h.split("#"), to = f ? f.replace(/\.html$/, "") : now; if (!all.includes(to)) faults.push(`${now}: link to unknown page ${h}`); else if (id && ids[to] && !ids[to].has(id)) faults.push(`${now}: link to unknown place ${h}`); }
    await still.goto(`file://${SITE}/${now}.html`); faults.push(...(await still.$$eval("[data-figure]", f => f.filter(x => (x.querySelector("svg[viewBox]")?.childElementCount || 0) < 3).map(x => x.dataset.figure))).map(f => `${now}: ${f} is empty without script`));
  }
  await browser.close(); console.log(`${slugs.length} pages checked, ${faults.length} faults`); if (faults.length) { console.error(faults.join("\n")); process.exit(1); }
})();
