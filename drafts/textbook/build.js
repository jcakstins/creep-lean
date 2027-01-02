// Builds the textbook: node build.js [slug ...]. Without names, all pages. The folder is site/, or $SITE.
// Needs katex (npm install) and Playwright with Chromium. lib/guide.md describes the form of a page.
const fs = require("fs"), path = require("path");
const { open } = require("./lib/model"), { document } = require("./lib/page"), { onEachPage, errorsDuring } = require("./lib/browser");

const HERE = __dirname, REPOSITORY = path.join(HERE, "../.."), SITE = process.env.SITE || path.join(HERE, "site");

/** Does one piece of work. A fault is returned with its place and does not stop the others. */
function attempt(place, work) {
  try {
    work();
    return [];
  } catch (e) {
    return [`${place}: ${e.message}`];
  }
}

/** Style, graphs and the formula fonts. Returns the faults. */
function copyAssets(model) {
  for (const folder of ["katex/fonts", "graphs"]) fs.mkdirSync(path.join(SITE, folder), { recursive: true });
  const katex = path.join(path.dirname(require.resolve("katex/package.json")), "dist");
  const css = fs.readFileSync(path.join(katex, "katex.min.css"), "utf8");
  fs.writeFileSync(path.join(SITE, "katex/katex.min.css"), css.replace(/,url\(fonts\/[^)]*\.(woff|ttf)\) format\("[a-z]+"\)/g, ""));
  for (const f of fs.readdirSync(path.join(katex, "fonts"))) if (f.endsWith(".woff2")) fs.copyFileSync(path.join(katex, "fonts", f), path.join(SITE, "katex/fonts", f));
  for (const f of ["style.css", "book.js", "solve.js"]) fs.copyFileSync(path.join(HERE, "lib", f), path.join(SITE, f));
  return model.list("graphs", ".js").flatMap((f) => attempt(`graphs/${f}`, () => fs.writeFileSync(path.join(SITE, "graphs", f), model.graphText(f))));
}

/** Draws the graphs once and stores them in the page, so that they are visible without a script. Returns the faults. */
async function storeGraphs(slugs) {
  const file = (slug) => path.join(SITE, `${slug}.html`), html = Object.fromEntries(slugs.map((s) => [s, fs.readFileSync(file(s), "utf8")]));
  const fill = (text, [name, inner]) => text.replace(new RegExp(`(<figure[^>]*data-figure="${name}"[^>]*>)\\s*</figure>`), (_, tag) => `${tag}${inner}</figure>`);
  const faults = await onEachPage(slugs.filter((s) => html[s].includes("data-figure=")), (b) => b.newPage({ viewport: { width: 1200, height: 900 } }), async (tab, slug) => {
    const errors = await errorsDuring(tab, async () => {
      await tab.goto(`file://${file(slug)}`);
      await tab.waitForTimeout(500);
    });
    const drawn = await tab.$$eval("[data-figure]", (figures) => figures.map((f) => [f.dataset.figure, f.innerHTML]));
    fs.writeFileSync(file(slug), drawn.reduce(fill, html[slug]));
    return errors.map((e) => `${slug}: ${e}`);
  });
  return faults.flat();
}

async function main(asked) {
  const model = open(HERE), faults = [...model.faults, ...copyAssets(model)], done = [];
  for (const { slug } of model.pages.filter((p) => !asked.length || asked.includes(p.slug))) {
    const wrong = attempt(slug, () => {
      if (!model.written.has(slug)) throw new Error("the page is missing");
      fs.writeFileSync(path.join(SITE, `${slug}.html`), document(model, slug, REPOSITORY));
      done.push(slug);
    });
    faults.push(...wrong);
  }
  faults.push(...(await storeGraphs(done)));
  console.log(`${done.length} pages built`);
  if (faults.length) {
    console.error(faults.join("\n"));
    process.exit(1);
  }
}
main(process.argv.slice(2));
