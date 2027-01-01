// Work on many pages in one browser.
const { chromium } = require("playwright");

/** Calls `work(tab, slug)` for every page, in a few tabs at a time, and returns the results in the order of the pages. */
async function onEachPage(slugs, prepare, work, tabs = 3) {
  const browser = await chromium.launch(), results = [], waiting = slugs.map((slug, i) => [slug, i]);
  const worker = async () => {
    const tab = await prepare(browser);
    for (let next; (next = waiting.shift()); ) results[next[1]] = await work(tab, next[0]);
  };
  await Promise.all(Array.from({ length: Math.min(tabs, slugs.length) }, worker));
  await browser.close();
  return results;
}

/** Errors of the page while `work` runs. Files of the internet that do not load are not its faults. */
async function errorsDuring(tab, work) {
  const errors = [], note = (text) => text.includes("Failed to load resource") || errors.push(text);
  const onError = (e) => note(e.message), onMessage = (m) => m.type() === "error" && note(m.text());
  tab.on("pageerror", onError).on("console", onMessage);
  await work();
  tab.off("pageerror", onError).off("console", onMessage);
  return errors;
}

module.exports = { onEachPage, errorsDuring };
