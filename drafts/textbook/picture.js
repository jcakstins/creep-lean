// Picture of a built page, to look at it: node picture.js slug width file.png [open]. The folder is site/, or $SITE.
// With `open`, all details are open.
const path = require("path"), { chromium } = require("playwright");

const SITE = process.env.SITE || path.join(__dirname, "site");

async function main([slug, width, file, details]) {
  const browser = await chromium.launch(), tab = await browser.newPage({ viewport: { width: Number(width), height: 900 } });
  await tab.goto(`file://${SITE}/${slug}.html`);
  await tab.waitForTimeout(600);
  if (details) await tab.evaluate(() => document.querySelectorAll("main details").forEach((d) => (d.open = true)));
  await tab.waitForTimeout(200);
  await tab.screenshot({ path: file, fullPage: true });
  await browser.close();
}
main(process.argv.slice(2));
