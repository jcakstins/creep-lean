// The tables of numbers in a page. A program in data/ writes them.
const NUMBER = /^[\s(±−+<>≤≥-]*\$?[\d.]/;

/** A table of data/<file>.json: {"tables": {name: {head: […], rows: [[…]], text: true}}}. A program writes it, so that no number is typed.
 * A column with numbers is set to the right. With `text` the rows are set below each other on a phone. */
function dataTable(read, file, name) {
  const table = JSON.parse(read(`data/${file}.json`)).tables?.[name];
  if (!table) throw new Error(`no table ${name} in data/${file}.json`);
  const numbers = table.head.map((_, i) => !table.text && table.rows.some((r) => NUMBER.test(r[i])));
  const row = (cells, tag) => `<tr>${cells.map((c, i) => `<${tag}${numbers[i] ? ' class="n"' : ""}>${c}</${tag}>`).join("")}</tr>`;
  return `<div class="scroll"><table${table.text ? ' class="stack"' : ""}><thead>${row(table.head, "th")}</thead><tbody>\n${table.rows.map((r) => row(r, "td")).join("\n")}\n</tbody></table></div>`;
}

/** The source of a page with the tables of data/ in their places. `read` gives the text of a file of the book. */
const withTables = (read, source) => source.replace(/<datatable file="([^"]+)" name="([^"]+)"\s*>\s*<\/datatable>/g, (_, file, name) => dataTable(read, file, name));

module.exports = { withTables };
