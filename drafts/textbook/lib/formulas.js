// The formulas of a page, as its source writes them.
/** The formulas of a page, without those in comments, code and lists of symbols. */
function formulas(source) {
  const text = source.replace(/<!--[\s\S]*?-->|<symbols>[\s\S]*?<\/symbols>|<(pre|code)\b[\s\S]*?<\/\1>/g, "");
  return [...text.matchAll(/<eq[^>]*>([\s\S]*?)<\/eq>|\$([^$]+)\$/g)].map((m) => (m[1] || m[2]).replace(/&lt;/g, "<"));
}

/** A formula in one spelling: _D and _{D}, \mathrm i and \mathrm{i}, \dot x and \dot{x} are equal. */
const spelling = (tex) =>
  tex.replace(/(?<!\\)\\ /g, "\\,").replace(/\\mathrm\s*(\w)/g, "\\mathrm{$1}").replace(/(\\(?:dot|bar|hat|tilde))\s*\{\s*(\\[A-Za-z]+|\w)\s*\}/g, "$1 $2").replace(/([_^])\s*(\\[A-Za-z]+(?:\{[^{}]*\})?|[\w*])/g, "$1{$2}").replace(/(\\[A-Za-z]+)\s*|\s+/g, (_, command) => (command ? `${command} ` : "")).trim();

module.exports = { formulas, spelling };
