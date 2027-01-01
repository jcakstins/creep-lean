"""Data of the graphs in graphs/exponent-data.js and graphs/strength-evolution.js.

Run: uv run data/exponent-strength-extract.py
Reads the data files of drafts/stress-exponent and drafts/strength-evolution with the programs of
these drafts (compare.py, changes.py, evaluate.py) and writes exponent-data-*.json and
strength-*.json next to this file.
Creep rates are written in 1/h. Lines are given only within the range of the tests."""

import json
import math
from pathlib import Path

import changes
import compare
import evaluate
import numpy as np
from common.constants import GAS, KELVIN, modulus
from common.results import load
from common.tables import read
from scipy.optimize import least_squares

HERE = Path(__file__).parent


def brief(x, digits=4):
    if isinstance(x, dict):
        return {str(k): brief(v, digits) for k, v in x.items()}
    if isinstance(x, list | tuple | np.ndarray):
        return [brief(v, digits) for v in x]
    if isinstance(x, str) or x is None or isinstance(x, bool):
        return x
    return int(x) if float(x).is_integer() and abs(x) < 1e6 else float(f"{float(x):.{digits}g}")


def write(name, value, digits=4):
    (HERE / f"{name}.json").write_text(
        json.dumps(brief(value, digits), ensure_ascii=False, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )


def grade91():
    """Measured minimum creep rates and the fitted lines of descriptions (i) to (iii) and (v)."""
    found = {}
    newer = {
        r["product"]: round(r["AICc of (v) minus (iii)"])
        for r in load("stress-exponent/activation-energies").records()
    }
    for product, (t, s, y) in compare.grade91().items():
        r = compare.describe(t, s, y, "ferrite")
        x, mean = np.log(s) - np.log(s).mean(), np.log(s).mean()
        middle = t.mean()
        inverse = 1 / t - 1 / middle
        fall = np.log(modulus(t, "ferrite") / modulus(middle, "ferrite"))
        one = np.ones(len(y))

        def solve(columns, y=y):
            return np.linalg.lstsq(np.array(columns).T, y, rcond=None)[0]

        theta = r["theta"]
        ci = solve([one, x, inverse])
        degree = min(
            (2, 3),
            key=lambda p: compare.score(
                compare.squares(y, [inverse, *[(x - fall) ** k for k in range(p + 1)]]),
                len(y),
                p + 2,
            ),
        )
        cii = solve([inverse, *[(x - fall) ** k for k in range(degree + 1)]])
        u = x - theta / GAS * inverse
        ciii = solve([inverse, *[u**k for k in range(r["degree"] + 1)]])
        soft = changes.Softening(t, s, y)
        lines = {k: {} for k in ("i", "ii", "iii", "v")}
        points = {}
        for kelvin in sorted(set(t)):
            here = t == kelvin
            points[f"{kelvin - KELVIN:.0f}"] = sorted(
                zip(s[here], np.exp(y[here]) / 100, strict=True)
            )
            g = np.geomspace(s[here].min(), s[here].max(), 14)
            a, b = np.log(g) - mean, 1 / kelvin - 1 / middle
            m = math.log(modulus(kelvin, "ferrite") / modulus(middle, "ferrite"))
            w = a - theta / GAS * b
            curves = {
                "i": ci[0] + ci[1] * a + ci[2] * b,
                "ii": cii[0] * b + sum(c * (a - m) ** k for k, c in enumerate(cii[1:])),
                "iii": ciii[0] * b + sum(c * w**k for k, c in enumerate(ciii[1:])),
                "v": soft.rate(np.full(len(g), kelvin), g),
            }
            for k, v in curves.items():
                lines[k][f"{kelvin - KELVIN:.0f}"] = list(zip(g, np.exp(v) / 100, strict=True))
        found[product] = {
            "theta": theta,
            "range": r["range"],
            "modulus": r["modulus"],
            "degree": r["degree"],
            "scores": r["scores"],
            "newer": newer[product],
            "n": ci[1],
            "Q": -GAS * ci[2],
            "points": points,
            "lines": lines,
        }
    write("exponent-data-grade91", found)


def austenitic():
    """Type 316H: two heats with the power law at each temperature, and n and Q of Table 5.
    Type 304: four casts."""
    heats = {}
    for key, group in compare.database().items():
        if key[3] not in ("HEDL2990", "C") or key[2] != "SS316H":
            continue
        points, lines = {}, {}
        for t, tests in group.items():
            x, y = tests.T
            points[f"{t - KELVIN:.0f}"] = sorted(
                (math.exp(a), 3600 * math.exp(b)) for a, b in tests
            )
            if len(set(x)) >= 3 and np.ptp(x) >= math.log(1.25):
                c, v, _ = compare.fit([np.ones_like(x), x - x.mean()], y)
                lines[f"{t - KELVIN:.0f}"] = [
                    *[
                        [math.exp(a), 3600 * math.exp(c[0] + c[1] * (a - x.mean()))]
                        for a in (x.min(), x.max())
                    ],
                    [c[1], v[1, 1] ** 0.5],
                ]
        heats[key[3]] = {"points": points, "lines": lines}
    pairs = [
        [
            f"{'316H' if r['key'][2] == 'SS316H' else 'A709'}, heat {r['key'][3]}",
            r["a"] - KELVIN,
            r["b"] - KELVIN,
            *r["ends"],
            r["n"],
            r["dn"],
            r["q"],
            r["dq"],
            r["modulus"],
        ]
        for r in compare.pairs()[0] + compare.pairs("A709")[0]
    ]
    casts = {k: [[s, math.exp(r) / 100] for s, r in v] for k, v in compare.low_points().items()}
    write(
        "exponent-data-austenitic",
        {"heats": heats, "pairs": pairs, "casts": casts, "need": compare.required()},
    )


def summary():
    """Temperature dependence of a strength (Table 1), n and Q in two ranges of stress (Table 4)."""
    theta = [
        [
            label,
            t.min() - KELVIN,
            t.max() - KELVIN,
            count,
            r["theta"],
            *(r["range"] or (None, None)),
            r["modulus"],
        ]
        for label, t, count, r in compare.steels()
    ]
    ranges = [
        [
            r["material"],
            r["n1"],
            r["q1"],
            r["n2"],
            r["q2"],
            None if math.isnan(r["modulus"]) else r["modulus"],
        ]
        for r in compare.ranges()
    ]
    write("exponent-data-summary", {"theta": theta, "ranges": ranges}, 3)


def increments():
    """Exponents after increments of stress (Table 11), and creep rates with and without exposure
    (Table 12)."""
    fits = {p: changes.Softening(*v) for p, v in compare.grade91().items()}
    groups, strains = {}, {}
    for r in read(compare.DATA / "increments.csv"):
        key = f"{float(r['celsius']):.0f}", float(r["stress"])
        strains.setdefault(key, []).append(
            [100 * float(r["strain"]), 1 / (1 - float(r["internal"]))]
        )
    for (t, s), r in changes.specimens().items():
        groups.setdefault(f"{t:.0f}", []).append(
            [s, r["rate"], r["n"], r["error"], strains[f"{t:.0f}", s]]
        )
    lowest = {}
    _, pairs = changes.changes(fits["tube"].scatter)
    for t, held, creep, apart in pairs:
        rows = groups[f"{t:.0f}"]
        x, y = np.log([v[0] for v in rows]), np.log([v[1] for v in rows])
        error = fits["tube"].scatter / math.sqrt(np.sum((x - x.mean()) ** 2))
        held_error = held * math.hypot(*(v[3] for v in rows)) / len(rows)
        lowest[f"{t:.0f}"] = {
            "ni": [held, held_error],
            "nm": [creep, error],
            "apart": apart,
            "line": [
                [math.exp(v), math.exp(y.mean() + creep * (v - x.mean()))]
                for v in (x.min(), x.max())
            ],
        }
    _, cases = changes.exposures(fits)
    ratios = [
        [c[0], c[1], c[2], c[3], c[4], c[5], c[7], c[8], c[9], *[v for v in c[6]]] for c in cases
    ]
    aged = [
        [
            r["heat"],
            int(r["aged_celsius"]),
            int(r["aged_hours"]),
            int(r["celsius"]),
            float(r["stress"]),
            float(r["rate"]) / 100,
            "upper bound" in r["note"],
        ]
        for r in read(compare.DATA / "aged.csv")
    ]
    write(
        "exponent-data-changes",
        {"specimens": groups, "lowest": lowest, "ratios": ratios, "aged": aged},
    )


def thin(curve, size=40):
    """Points at nearly equal steps of ln(time), with the first and the last one."""
    if len(curve) <= size:
        return curve.tolist()
    want = np.geomspace(max(curve[0, 0], 1e-3), curve[-1, 0], size)
    return curve[
        sorted({int(np.abs(np.log(np.maximum(curve[:, 0], 1e-3) / w)).argmin()) for w in want})
    ].tolist()


def relaxation():
    """Measured relaxation curves and the rates of decrease of stress near the crossings."""
    curves = evaluate.series("relaxation.csv", "hours", "stress")
    about = {r["test"]: r for r in evaluate.read("relaxation.csv")}
    chosen = {
        k: [
            about[k]["source"],
            int(about[k]["celsius"]),
            about[k]["strain_percent"],
            float(about[k]["follow_up"]),
            thin(v),
        ]
        for k, v in curves.items()
        if k.startswith(("EFU", "JAEA"))
    }
    write("strength-relaxation", chosen)
    write("strength-crossings", crossings(curves, about))


def crossings(curves, about):
    """Stress at which two relaxation tests at 550 °C have the same rate, and n_r of both there.

    Every value is the lowest and the highest one of the evaluations with points within a factor of
    1.15 to 1.5 of the stress. The common points of the third pair depend on the evaluation, and its
    values are those at 120 MPa."""
    found, fits = [], {}
    for first, second, start, apart in (
        ("JAEA 550 0.1", "JAEA 550 0.2", 10, None),
        ("JAEA 550 0.3", "JAEA 550 0.4535", 0.3, None),
        ("JAEA 550 0.2", "JAEA 550 0.4535", 0.3, 120),
    ):
        data = [curves[k][curves[k][:, 0] > start] for k in (first, second)]
        by_width = []
        for width in evaluate.WIDTHS[1:]:
            if apart:
                by_width.append([(apart, [evaluate.local(v, apart, width) for v in data])])
            else:
                by_width.append(evaluate.scan(first, second, start, width, curves, fits)["points"])
        rows = [[s, *tests] for points in by_width for s, tests in points]
        stress, tests = by_width[len(by_width) // 2][0]
        middle = [stress, *tests]

        def ends(digits, values):
            return [round(min(values), digits), round(max(values), digits)]

        found.append(
            {
                "stress": ends(1, [r[0] for r in rows]),
                "crossing": not apart,
                "ratio": ends(2, [r[2]["rate"] / r[1]["rate"] for r in rows]),
                "n": [ends(1, [r[i]["n"] for r in rows]) for i in (1, 2)],
                "apart": ends(1, [evaluate.apart(r[1:]) for r in rows]),
                "hours": [ends(1, [r[i]["hours"] for r in rows]) for i in (1, 2)],
                "start": start,
                "middle": middle[0],
                "tests": [
                    [about[k]["strain_percent"], evaluate.rates(v, 1, 1.2), m["rate"], m["n"]]
                    for k, v, m in zip((first, second), data, middle[1:], strict=True)
                ],
            }
        )
    drift, same = evaluate.drift()
    return {"pairs": found, "drift": [drift, same, drift / 170e3]}


def pipe():
    """P92 pipe at 650 °C: creep tests, relaxation tests, intersections, predicted stresses, and the
    tests of other authors."""
    f = evaluate.figures()
    others = {}
    for r in evaluate.read("p92-minimum.csv"):
        others.setdefault(r["reference"], []).append([float(r["stress"]), float(r["rate"])])
    write(
        "strength-p92",
        {k: f[k] for k in ("minimum", "creep", "relaxation", "states", "spread", "predicted")}
        | {"others": others},
    )


def slope_fit():
    """The fit of ds/dt = -a s^n_r to the relaxation curves of the P92 pipe, at the three points
    that the page relaxation-data uses. `local` gives the rate and n_r. The third parameter of its
    fit, the time at which the fitted curve passes the stress, follows from the same points."""
    pipe, found = evaluate.Pipe(), []
    for test, stress in (("EFU-1", 80), ("EFU-2", 60), ("EFU-3", 60)):
        curve = pipe.relaxation[test]
        used = evaluate.relaxing(curve)
        here = evaluate.local(used, stress)
        inside = np.abs(np.log(used[:, 1] / stress)) < math.log(evaluate.WIDTH)
        t, s = used[inside].T
        rate, n = here["rate"], here["n"]

        def decay(p, t=t, rate=rate, n=n, stress=stress):
            grown = 1 + (n - 1) * rate / stress * (t - p[0])
            return stress * np.maximum(grown, 1e-12) ** (1 / (1 - n))

        best = least_squares(lambda p, s=s, decay=decay: decay(p) - s, [here["hours"]])
        assert abs(2 * best.cost / (len(t) - 3) / here["scatter"] ** 2 - 1) < 1e-3
        fields = {"test": test, "stress": stress, "rate": rate, "n": n, "error": here["error"]}
        fields |= {"passes": best.x[0], "modulus": pipe.stiffness[test], "width": evaluate.WIDTH}
        others = [p for p in curve.tolist() if p not in used[inside].tolist()]
        found.append(fields | {"used": used[inside], "others": others})
    write("strength-fit", found)


if __name__ == "__main__":
    grade91()
    austenitic()
    summary()
    increments()
    relaxation()
    pipe()
    slope_fit()
