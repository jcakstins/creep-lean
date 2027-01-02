"""Groups, variants and settings that the programs of the evaluation share."""

import sys
from collections import Counter
from itertools import combinations

from groups import GRADE_91, ferritic, rates, single_grade
from model import degree, fit

QUICK = "--quick" in sys.argv
SEED = 20270101
PLANNED = ("as planned", "lives from 100 h", "one degree more", "from 12 tests")
NAMES = (
    "2.25Cr, life",
    "9Cr, life",
    "12Cr, life",
    "304 at 593 °C, rate",
    "2.25Cr-1Mo, rate",
    "modified 9Cr-1Mo, rate",
)
# the classes of composition in the 9Cr and 12Cr groups with at least LEAST heats: group, and name
# by groups.grade
CLASSES = {
    "9Cr-1Mo-V, life": ("9Cr, life", "V Mo1 W0"),
    "9Cr-1Mo, life": ("9Cr, life", "- Mo1 W0"),
    "12Cr without Mo, W and V, life": ("12Cr, life", "- Mo0 W0"),
}
LEAST = 8
GRADES = CLASSES | {"Grade 91, life": ("9Cr, life", GRADE_91)}


def variants(name):
    """Variants of a group. The selection by life does not apply to creep rates."""
    if name in GRADES:
        return [PLANNED[0], PLANNED[2]]
    return [v for v in PLANNED if "life" in name or v != "lives from 100 h"]


def data(name, variant):
    """Group, parameters and number of the composition."""
    fewest = 12 if variant == "from 12 tests" else None
    if "life" in name:
        kept = ferritic(100.0 if variant == "lives from 100 h" else 0.0, fewest or 8)
        if name in GRADES:
            large = {
                (n, str(k))
                for n, (group, *_) in kept.items()
                for k, count in Counter(group.grade).items()
                if len(set(group.grade)) > 1 and count >= LEAST
            }
            if large != set(CLASSES.values()):
                raise SystemExit(f"the grades with at least {LEAST} heats are {large}")
            return single_grade(kept[GRADES[name][0]], GRADES[name][1])
        return kept[name]
    return rates(fewest or 4, variant == "other values")[name]


def set_degree(group, variant):
    """Sets the degree of the common curve."""
    degree(group)
    if variant == "one degree more":
        group.degree += 1


def models(group):
    """Fits with each choice of heat constants, independent and correlated.

    The likelihood has several maxima. Every fit begins at least squares and at each fit with one
    heat constant fewer, and the largest likelihood is kept.
    """
    every = "kmd" if group.single else "kmqd"
    out = {}
    for joint in (False, True):
        for size in range(1, len(every) + 1):
            for e in map("".join, combinations(every, size)):
                if joint and size == 1:
                    continue
                less = [e.replace(x, "") for x in e] if size > 1 else []
                less = [out.get(x + ", correlated", out[x]) if joint else out[x] for x in less]
                less += [out[e]] if joint else []
                tries = [fit(group, e, joint=joint, origin=o) for o in [None, *less]]
                best = min(tries, key=lambda f: f.minus2ll)
                out[e + ", correlated" if joint else e] = best
    return out
