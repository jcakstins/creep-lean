// Checks the sources and the built pages: node check.js [slug ...]. The folder is site/, or $SITE.
const fs = require("fs"), path = require("path");
const { open } = require("./lib/model"), rules = require("./lib/rules"), { withTables } = require("./lib/page"), { nomenclature } = require("./lib/nomenclature"), { onEachPage, errorsDuring } = require("./lib/browser");

const SITE = process.env.SITE || path.join(__dirname, "site"), WIDTHS = [1200, 390];
const address = (slug) => `file://${SITE}/${slug}.html`;

/** Runs in the page: layout, and every graph at the ends of its controls. */
function inspect() {
  const out = [], width = document.documentElement.clientWidth;
  if (document.documentElement.scrollWidth > width) out.push("wider than the screen");
  for (const m of document.querySelectorAll("main .eq > .katex-display"))
    if (m.offsetParent && m.scrollWidth > m.clientWidth + 1)
      out.push(`formula wider than its box: ${m.closest(".eq").id || m.querySelector("annotation")?.textContent.slice(0, 60)}`);
  for (const t of document.querySelectorAll("figure svg text")) {
    const box = t.getBoundingClientRect();
    if (box.right > width + 1 || box.left < -1) out.push(`graph label outside the screen: ${t.textContent}`);
  }
  const text = document.querySelector("main").innerText.match(/.{0,30}(?:NaN|undefined|\[object).{0,30}/);
  if (text) out.push(`printed by mistake: ${text[0]}`);
  for (const f of document.querySelectorAll("[data-figure]")) {
    const name = f.dataset.figure;
    if (!f.querySelector(".key")) {
      out.push(`${name}: not drawn`);
      continue;
    }
    const look = (when) => /NaN|undefined|Infinity/.test(f.innerHTML) && out.push(`${name}: NaN or undefined ${when}`);
    look("at the start");
    if (!f.querySelector(".key").children.length) out.push(`${name}: no legend`);
    if (!f.querySelector("figcaption").textContent.trim()) out.push(`${name}: no caption`);
    for (const control of f.querySelectorAll("input")) {
      for (const value of [control.min, control.max, control.value]) {
        control.value = value;
        control.dispatchEvent(new Event("input"));
        look(`for ${control.id} = ${value}`);
      }
    }
    for (const button of f.querySelectorAll(".pick button")) {
      button.click();
      look(`for ${button.textContent}`);
    }
  }
  return out;
}

const openDetails = () => document.querySelectorAll("main details").forEach((d) => (d.open = true));
const emptyGraphs = (figures) => figures.filter((f) => (f.querySelector("svg[viewBox]")?.childElementCount || 0) < 3).map((f) => f.dataset.figure);

/** Links to pages of the book and to places on them. */
function brokenLinks(links, slug, model, places) {
  return links.filter((l) => !/^(https?|mailto):/.test(l)).flatMap((link) => {
    const [file, place] = link.split("#"), to = file ? file.replace(/\.html$/, "") : slug;
    if (!model.bySlug[to]) return [`link to unknown page ${link}`];
    return place && places[to] && !places[to].has(place) ? [`link to unknown place ${link}`] : [];
  });
}

/** All faults of one page. */
async function checkPage(tab, slug, model, places, symbolsOf) {
  const source = withTables(model, model.source(slug)), faults = [...rules.listsAreComplete(symbolsOf[slug], model.symbols), ...rules.quantitiesAreNamed(source, model.symbols), ...rules.symbolsAreUnique(symbolsOf[slug], model.symbols), ...rules.statementsAreLabelled(source, (name) => model.declaration(name).kind === "theorem"), ...rules.numbersAreNotTyped(source), ...rules.citationsAreNotTyped(source, model.works)];
  const errors = await errorsDuring(tab, async () => {
    for (const width of WIDTHS) {
      await tab.setViewportSize({ width, height: 900 });
      await tab.goto(address(slug));
      await tab.waitForTimeout(250);
      await tab.evaluate(openDetails);
      faults.push(...(await tab.evaluate(inspect)).map((t) => `at ${width}: ${t}`));
    }
  });
  const links = await tab.$$eval("a[href]", (all) => all.map((a) => a.getAttribute("href")));
  return [...faults, ...errors, ...brokenLinks(links, slug, model, places)].map((t) => `${slug}: ${t}`);
}

async function main(asked) {
  const model = open(__dirname), faults = [...model.faults], slugs = asked.length ? asked : model.pages.map((p) => p.slug);
  const symbolsOf = Object.fromEntries([...model.written].map((s) => [s, nomenclature(withTables(model, model.source(s)), model.symbols, model.graphWords)]));
  const text = Object.fromEntries(model.pages.map((p) => p.slug).filter((s) => fs.existsSync(path.join(SITE, `${s}.html`))).map((s) => [s, fs.readFileSync(path.join(SITE, `${s}.html`), "utf8")]));
  const places = Object.fromEntries(Object.entries(text).map(([s, html]) => [s, new Set([...html.matchAll(/\bid="([^"]+)"/g)].map((m) => m[1]))]));
  for (const file of model.list("pages", ".html")) if (!model.bySlug[file.replace(/\.html$/, "")]) faults.push(`pages/${file} is not in book.json`);
  const others = [...model.list("graphs", ".js").map((f) => `graphs/${f}`), ...model.libraries()];
  for (const file of others) faults.push(...rules.numbersAreNotTyped(model.read(file)).map((t) => `${file}: ${t}`));
  for (const file of model.list("graphs", ".js")) faults.push(...rules.citationsAreNotTyped(model.read(`graphs/${file}`), model.works).map((t) => `graphs/${file}: ${t}`));
  for (const [name, { file, page }] of Object.entries(model.figures)) faults.push(...rules.graphsNameQuantities(model.graphWords(name), symbolsOf[page], model.symbols).map((t) => `graphs/${file}, ${name}: ${t}`));
  faults.push(...rules.sharedQuantities(symbolsOf, model.symbols));
  faults.push(...slugs.filter((s) => !text[s]).map((s) => `${s}: the page is not built`));

  const built = slugs.filter((s) => text[s]);
  for (const slug of built) faults.push(...rules.pagesOpenQuickly(text[slug], (file) => fs.statSync(path.join(SITE, file)).size).map((t) => `${slug}: ${t}`));
  const checked = await onEachPage(built, (b) => b.newPage(), (tab, slug) => checkPage(tab, slug, model, places, symbolsOf));
  const still = await onEachPage(built, async (b) => (await b.newContext({ javaScriptEnabled: false })).newPage(), async (tab, slug) => {
    await tab.goto(address(slug));
    return (await tab.$$eval("[data-figure]", emptyGraphs)).map((f) => `${slug}: ${f} is empty without script`);
  });
  faults.push(...checked.flat(), ...still.flat());
  console.log(`${slugs.length} pages checked, ${faults.length} faults`);
  if (faults.length) {
    console.error(faults.join("\n"));
    process.exit(1);
  }
}
main(process.argv.slice(2));
