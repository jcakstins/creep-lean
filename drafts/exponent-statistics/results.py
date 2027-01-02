"""Access to results.json and the form of its numbers, for the tables and the text."""

import numpy as np
from descriptions import SPREADS

from study import PLANNED

STEELS = ("2.25Cr, life", "9Cr, life", "12Cr, life", "304 at 593 °C, rate")
GRADE91 = "modified 9Cr-1Mo, rate"
FIRST = PLANNED[0]
MORE = PLANNED[2]
REGRESSION = "power, scatter of the regression"
LEVEL = 0.01  # of the tests of a description


def evaluable(sets):
    """Variants with effects, for a group with enough heats."""
    return [x["effects"] for x in sets.values() if "effects" in x and x["heats"] > 4]


def count(sets, label, key, what="met"):
    """Number of variants in which the effect meets the criteria, or is established."""
    return sum(
        e[label]["within"]["parameters"].get(key, {}).get(what, False) for e in evaluable(sets)
    )


def established(sets, label, key):
    """Whether the effect meets the criteria at the level for all groups in every variant."""
    return count(sets, label, key, "established") == len(evaluable(sets))


def above(sets, label, key):
    """Number of variants in which t exceeds the limit of the permutation over all compositions."""
    return sum(e[label]["parameters"].get(key, {}).get("p", 1) <= 0.05 for e in evaluable(sets))


def signed(value, form="{:.2f}"):
    """Number with a minus sign."""
    return form.format(value).replace("-", "−")


def small(p):
    """p value, at least the smallest one that the number of draws permits."""
    return f"{p:.3f}" if p >= 0.0095 else f"{p:.4f}".rstrip("0")


def percent(slope, label="strength"):
    """Effect in %. Strength: from the logarithm. Exponent: the effect is a relative change."""
    value = 100 * (slope if "exponent" in label else np.expm1(slope))
    return f"{value:+.0f}".replace("-", "−").replace("−0", "0").replace("+0", "0")


def table(head, rows):
    """Table in Markdown."""
    lines = [head, ["---"] * len(head), *rows]
    return "\n".join("| " + " | ".join(map(str, line)) + " |" for line in lines)


def most(value, digits=0):
    """A number after "at most", rounded up."""
    step = 10**digits
    return f"{np.ceil(round(value * step, 6)) / step:.{digits}f}"


def power_of_ten(value):
    """The smallest power of ten that is not below a number."""
    raised = str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹")
    return "10" + str(int(np.ceil(np.log10(value)))).translate(raised)


def span(values, form="{:.2f}"):
    """Smallest and largest of some numbers."""
    low, high = form.format(min(values)), form.format(max(values))
    return (low if low == high else f"{low} to {high}").replace("-", "−")


def listed(values):
    """Some values in a sentence."""
    *most, last = map(str, values)
    return f"{', '.join(most)} and {last}" if most else last


def gap(row, joint=True):
    """AICc with a factor on strength minus AICc with a factor on time, each with q."""
    if "kmq" not in row["aicc"]:
        return row["aicc"]["m"] - row["aicc"]["k"]
    end = ", correlated" if joint else ""
    return row["aicc"]["mq" + end] - row["aicc"]["kq" + end]


def better(row):
    """Which single factor has the lower AICc by more than 10, if the constants are correlated."""
    return "strength" if gap(row) < -10 else "time" if gap(row) > 10 else "not distinguished"


def units(data, n):
    """The two kinds of unit that were evaluated. With one temperature they are the same."""
    kinds = data[n][FIRST]["one strength"]
    return {k: kinds[k] for k in ("heat", "heat and temperature") if k in kinds}


def rejected(power, spreads=SPREADS[1:]):
    """Fraction of the simulated groups that a test rejects, in %, for each spread."""
    return " / ".join(f"{100 * power[f'{s:.2f}']:.0f}" for s in spreads)
