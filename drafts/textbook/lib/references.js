// The works that the book cites. data/references.json holds their data. The citation in the text, the entry in a list and the
// pages that cite a work follow from it.

// [[@key]] Evans 2014   [[@key()]] Evans (2014)   [[@key(p. 3)]] Evans (2014, p. 3)   [[@key key]] Evans 2014, 2025
const CITATION = /\[\[@([a-z0-9 -]+)(?:\(([^\]]*)\))?\]\]/g;
// The list of a page. Its lines "key | note" are for works that need a note or that the text does not cite.
const LIST = /<references>([\s\S]*?)<\/references>/g;
// All works of the book, with the pages that cite them
const ALL = /<bibliography>\s*<\/bibliography>/g;

const surname = (author) => author.split(". ").at(-1);
const names = ({ authors }) => (authors.length > 2 ? `${surname(authors[0])} et al.` : authors.map(surname).join(" and "));

/** The works by their keys, with the names and the year that the text prints. Letters a, b tell works of the same names and year apart. */
function catalogue(list) {
  const twice = list.find((w, i) => list.findIndex((v) => v.key === w.key) !== i);
  if (twice) throw new Error(`references.json: ${twice.key} occurs twice`);
  const same = Map.groupBy(list, (w) => `${names(w)} ${w.year}`);
  return Object.fromEntries(list.map((w) => {
    const alike = same.get(`${names(w)} ${w.year}`), letter = alike.length > 1 ? "abcdefgh"[alike.indexOf(w)] : "";
    return [w.key, { ...w, names: names(w), printedYear: `${w.year}${letter}` }];
  }));
}

function find(works, key) {
  if (!works[key]) throw new Error(`no work ${key} in data/references.json`);
  return works[key];
}

/** The words of a citation. `link` receives the words and the key of each work. Several works of a citation have the same names. */
function cite(works, keys, place, link) {
  const [first, ...others] = keys.split(" ").map((key) => find(works, key)), inBrackets = place !== undefined;
  const stranger = others.find((w) => w.names !== first.names);
  if (stranger) throw new Error(`${stranger.key} has other names than ${first.key}: cite it on its own`);
  const words = [link(`${first.names} ${inBrackets ? "(" : ""}${first.printedYear}`, first.key), ...others.map((w) => link(w.printedYear, w.key))];
  if (place) words.push(place);
  return words.join(", ") + (inBrackets ? ")" : "");
}

/** The lines "key | note" in the list of a page. */
const notes = (source) =>
  [...source.matchAll(LIST)].flatMap((m) => m[1].split("\n")).map((line) => line.trim()).filter(Boolean).map((line) => {
    const [, key, note = ""] = line.match(/^([a-z0-9-]+)(?:\s*\|\s*(.+))?$/) || ["", line];
    return [key, note];
  });

/** The keys of the works that a text cites or lists. */
const cited = (text) => [...[...text.matchAll(CITATION)].flatMap((m) => m[1].split(" ")), ...notes(text).map(([key]) => key)];

/** What is wrong with the lists: a page without a list for its citations, an empty list, a work that no page cites.
 * `citedOn` holds the keys of each page, and `source` gives its text. */
function listFaults(works, citedOn, source) {
  const keys = Object.values(citedOn), count = (slug, element) => [...source(slug).matchAll(element)].length;
  return [
    ...Object.keys(citedOn).filter((s) => citedOn[s].size && !count(s, LIST) && !count(s, ALL)).map((s) => `${s}: the page cites works and has no <references></references>`),
    ...Object.keys(citedOn).filter((s) => !citedOn[s].size && count(s, LIST)).map((s) => `${s}: <references></references> is empty`),
    ...Object.keys(works).filter((key) => !keys.some((k) => k.has(key))).map((key) => `data/references.json: no page cites ${key}`),
  ];
}

module.exports = { CITATION, LIST, ALL, surname, catalogue, find, cite, notes, cited, listFaults };
