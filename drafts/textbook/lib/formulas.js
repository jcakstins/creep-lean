// The formulas of a page, as its source writes them.
/** A page without its comments, as the reader gets it. */
const visible = (source) => source.replace(/<!--[\s\S]*?-->/g, "");

/** The formulas of a page, without those in comments, code and lists of symbols. */
function formulas(source) {
  const text = visible(source).replace(/<symbols\b[^>]*>[\s\S]*?<\/symbols>|<(pre|code)\b[\s\S]*?<\/\1>/g, "");
  return [...text.matchAll(/<eq[^>]*>([\s\S]*?)<\/eq>|\$([^$]+)\$/g)].map((m) => (m[1] || m[2]).replace(/&lt;/g, "<"));
}

const BRACES = "\\{(?:[^{}]|\\{[^{}]*\\})*\\}", LABEL = "\\^\\{ ?\\\\mathrm ?\\{[^{}]*\\} ?\\}";
const LOWER_FIRST = new RegExp(`(_${BRACES}) ?(${LABEL})`, "g"), POWER_FIRST = new RegExp(`(?!${LABEL})(\\^${BRACES}) ?(_${BRACES})`, "g");
/** A formula in one spelling: _D and _{D}, \mathrm i and \mathrm{i}, \dot x and \dot{x} are equal. An upright label above stands before the
 * index below, and the index before a power: \sigma^{\mathrm{el}}_i and \sigma_i^{\mathrm{el}} are equal. */
const spelling = (tex) =>
  tex
    .replace(/(?<!\\)\\ /g, "\\,")
    .replace(/\\mathrm\s*(\w)/g, "\\mathrm{$1}")
    .replace(/(\\(?:dot|bar|hat|tilde))\s*\{\s*(\\[A-Za-z]+|\w)\s*\}/g, "$1 $2")
    .replace(/([_^])\s*(\\[A-Za-z]+(?:\{[^{}]*\})?|[\w*])/g, "$1{$2}")
    .replace(/(\\[A-Za-z]+)\s*|\s+/g, (_, command) => (command ? `${command} ` : ""))
    .replace(LOWER_FIRST, "$2$1")
    .replace(POWER_FIRST, "$2$1")
    .trim();

module.exports = { visible, formulas, spelling };
