// Writes the finished drawings into theory.html, so that they are visible without any script.
// Run after report.py: node draw.js. Needs Playwright with Chromium.
const fs = require("fs"), path = require("path"), { chromium } = require("playwright");
const PAGE = path.resolve(process.argv[2] || path.join(__dirname, "theory.html"));
const START = "<!-- drawn -->", END = "<!-- /drawn -->";

(async () => {
  const browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width: 1200, height: 900 } });
  const faults = [];
  page.on("pageerror", e => faults.push(e.message));
  page.on("console", m => m.type() === "error" && !m.text().includes("Failed to load resource") && faults.push(m.text()));
  await page.goto("file://" + PAGE);
  await page.waitForTimeout(1500);
  const drawn = await page.evaluate(() => [...document.querySelectorAll("body [id]:not(script):not(input)")]
    .map(e => [e.id, e.innerHTML, e.getAttribute("viewBox")]));
  await browser.close();
  if (faults.length) throw new Error(faults.join("\n"));
  let text = fs.readFileSync(PAGE, "utf8"), count = 0;
  for (const [id, inner, box] of drawn) {
    // only elements that are empty in the source, or marked as drawn
    const form = new RegExp(`<(\\w+)([^>]*\\bid="${id}"[^>]*)>(?:${START}[\\s\\S]*?${END})?</\\1>`);
    text = text.replace(form, (_, tag, frame) => {
      count++;
      frame = frame.replace(/ viewBox="[^"]*"/, "") + (box ? ` viewBox="${box}"` : "");
      return `<${tag}${frame}>${START}${inner}${END}</${tag}>`;
    });
  }
  fs.writeFileSync(PAGE, text);
  console.log(count, "elements drawn");
})().catch(e => { console.error(e.message); process.exit(1); });
