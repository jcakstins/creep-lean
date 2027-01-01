"""Section 8: the model against published tests."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

import figures
import tables
from facts import facts
from part9 import steel


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    tests = f.results["tests"]
    repeats, one, two = tests["repeats"], tests["one strength"], tests["two stresses"]
    tubes = tests["tubes"]
    own = tubes["of the bars of the same cast"]
    count, others = len(tubes["factors"]), f.results["bars"]["number"] - len(own)
    above = [tubes["factors"][name] for name in tubes["above"]]
    hold = next(r for r in tests["holds"] if (r["cast"], r["hold"]) == ("807", 60.0))
    limits = [sorted((r["ratio of lives"], r["ratio of ductilities"])) for r in tests["holds"]]
    inside = sum(
        low <= row["damage ratio"] <= high
        for row, (low, high) in zip(tests["holds"], limits, strict=True)
    )
    assert hold["from"] > max(hold["ratio of lives"], hold["ratio of ductilities"])
    predicted = abs(steel.LIFE_EXPONENT - steel.RATE_EXPONENT) * one["deviation of strength"]
    return [
        "## Comparison with tests {#sec:comparison}",
        "### Data and criteria",
        text(
            "All tests considered are on casts of Type 304 stainless steel at 593 °C from",
            "programmes of the Oak Ridge and Argonne National Laboratories: creep rupture tests",
            "at 207 and 241 MPa on 20 casts, as received and reannealed [@sikka1975; @lee2026];",
            "mean laws and factors of the casts [@mcafee1980]; creep tests of up to 117 000",
            "hours at 69 to 117 MPa [@brinkman1986]; pressurised tubes of one cast, with and",
            "without an axial force [@corum1979]; and strain cycles with a hold at the maximum",
            "strain [@maiya1978; @diercks1976]. The casts are denoted by the last three digits",
            "of their heat numbers; cast 796 is heat 9T2796. The criteria were written down and",
            "archived in the repository (`comparison-plan.md`) before the comparisons were",
            "evaluated. The plan also records which data had been seen at that time. T1 used",
            "known numbers and is an illustration. For T4 some lives, for T5 the cyclic lives",
            "and for T6 the creep rates had been seen, but the ratios had not been evaluated. T2",
            "and T3 were unseen.",
        ),
        text(
            "The scatter of repeated tests, on the same cast in the same condition at the same",
            f"stress, has a standard deviation of {repeats['life']['deviation']:.2f} for $ln k$,",
            f"{repeats['ductility']['deviation']:.2f} for $ln y$ and",
            f"{repeats['rate']['deviation']:.2f} for the logarithm of the creep rate, from only",
            f"{repeats['life']['freedom']} degrees of freedom. This scatter is large and limits",
            "the power of T2, T5 and T6: these comparisons could only detect gross errors of the",
            "model. @tbl:comparisons summarises the results.",
        ),
        tables.comparisons(f),
        "### Single strength (T1)",
        text(
            "For a single strength the standard deviations of $ln k$ and of the logarithm of the",
            f"creep rate are in the ratio $m \\/ n = {one['ratio of exponents']:.3f}$, which",
            "follows from the stress dependence of the mean laws. The scatter between the",
            f"{one['casts']} casts at equal stress gives {one['ratio']:.3f} (@fig:tests a). The",
            "two numbers have different origins: one describes the effect of stress on one",
            "material, the other the differences between materials at one stress. The",
            f"correlation of the two logarithms is ${one['correlation']:.2f}$, against $-1$ in",
            "the model. The ratio of the deviations lies between the slopes of the two regression",
            f"lines, {one['slopes'][0]:.2f} if all errors are in the life and",
            f"{one['slopes'][1]:.2f} if all errors are in the creep rate. A least-squares line",
            "alone underestimates the exponent [@evans2024]. The predicted value is within this",
            "range.",
        ),
        text(
            "The strength of a cast calculated from its life differs from that",
            "calculated from its creep rate with a standard deviation of",
            f"{100 * one['difference of strengths']:.1f} %, compared with",
            f"{100 * one['deviation of strength']:.0f} % between casts. The ductility is",
            "described less well. Its logarithm has a standard deviation of",
            f"{one['deviation of ductility']:.2f} instead of the predicted {predicted:.2f}.",
        ),
        tb.figure(
            figures.tests(f),
            caption=(
                "Tests on Type 304 steel at 593 °C. (a) Life ratio against creep rate ratio of "
                f"{one['casts']} casts. The line is the prediction for a single strength, $k = "
                "(v \\/ v_0)^(-m\\/n)$, with the exponents of the mean laws. (b) Scatter "
                "factors, each for a single test: bars of the other 19 casts, bars of cast 796 "
                "and pressurised tubes of cast 796, for which the ratio of the mean life at the "
                "von Mises stress to the measured life is shown. The dashed line is the highest "
                "value of the bars of the other casts."
            ),
            label="fig:tests",
        ),
        "### Constant ratios (T2 and T6)",
        text(
            "The ratios $k$ and $y$ of a cast should not depend on stress. Between 207 and 241 MPa",
            f"the {two['life']['pairs']} pairs of tests show no change beyond the scatter of",
            f"repeated tests: the variance ratio is {two['life']['F']:.2f} for life and",
            f"{two['ductility']['F']:.2f} for ductility, below the limit of",
            f"{two['life']['limit']:.2f}. The two stresses are close to one another. The long",
            "tests extend the range to 69 MPa. For the three casts with data the creep rate",
            "relative to that of cast 796 agrees with the ratio at 207 and 241 MPa within the",
            "scatter:",
            *_long(tests["long tests"]),
            "No comparison is possible for the ductility in this range.",
        ),
        "### Untested casts (T3)",
        text(
            f"{n.name('next')} was applied with each cast in turn as the untested one. The number",
            "of casts above each rank does not exceed the 95 % limit of a binomial distribution",
            "with the proved probability, for any rank in either condition. The level of 95 % is",
            "nominal, because the counts for the individual casts share the factors at 241 MPa and",
            "are not independent. The comparison examines whether a scatter factor measured at 207",
            "MPa is exchangeable with those measured at 241 MPa. The proposition itself is proved.",
        ),
        "### Pressurised tubes (T4)",
        text(
            f"The comparison with the tubes fails. {_word(len(above))} of",
            f"{len(tubes['factors'])} tubes, with factors of",
            f"{' and '.join(f'{x:.2f}' for x in above)}, exceed the highest scatter factor of",
            f"the bars of the other casts, {tubes['highest of bars']:.2f} (@fig:tests b). The",
            f"exceedance is small, but bars of the same cast have factors of only {min(own):.2f}",
            f"to {max(own):.2f}, so that the tubes as a group have shorter lives than the bars.",
            f"If the tubes were exchangeable with the {others} bars of the other casts, at least",
            "one tube would exceed all bars with a probability of at most",
            f"{100 * count / (count + others):.1f} % ({n.name('next')}). The result therefore",
            "indicates a difference between tubes and bars but does not prove it. Possible",
            "reasons are the product form, with its different processing, and the evaluation",
            "with the von Mises stress at the mean diameter, which neglects any effect of the",
            "stress state on life. The data do not distinguish between them. For assessment it",
            "is concluded that scores from bars cannot be assumed to cover another product form",
            "or stress state of the same specification. The tested specimens must represent the",
            "product.",
        ),
        "### Holds at constant strain (T5)",
        text(
            "For strain cycles with a hold the creep damage per cycle was taken as $1 \\/ N - 1",
            "\\/ N_0$, with the number of cycles to failure $N$ with and $N_0$ without a hold.",
            f"According to {n.name('between')} the ratio of this damage for two casts lies",
            "between the inverse ratios of their lives and of their ductilities. All",
            f"{len(tests['holds'])} comparisons agree at the 95 % level if the scatter of the",
            "fatigue tests and of the creep tests is included (@fig:holds). The agreement is",
            f"weak: the intervals are wide, only {inside} of the {len(tests['holds'])} measured",
            "ratios lie between the two limits themselves, and the comparisons are not",
            "independent, since all refer to cast 796. The most informative case is cast 807,",
            "which has the shortest lives in the creep tests of the casts compared, shorter than",
            f"those of cast 796 by a factor of {sig(1 / hold['ratio of lives'], 2)}. If life",
            "governed the damage of",
            "the hold, it would have the higher damage. The opposite is measured: for holds of",
            f"60 minutes cast 796 has {sig(hold['damage ratio'], 2)} times the damage of cast",
            f"807 (95 % interval from {sig(hold['from'], 2)}), as expected if the ductility",
            f"governs. The ratio of the ductilities is {sig(hold['ratio of ductilities'], 2)}.",
            "The whole interval is thus above the limits of the model, and the two agree only",
            "because the scatter of the creep tests extends the upper limit to",
            f"{sig(hold['limits with scatter'][1], 2)}. Strain cycles are moreover not a steady",
            "load, as the model assumes, and include fatigue damage.",
        ),
        tb.figure(
            figures.holds(f),
            caption=(
                "Creep damage per cycle of cast 796 relative to four other casts for strain "
                "cycles with a hold at the maximum strain, Type 304 steel at 593 °C, total "
                "strain range approximately 1 %. Points and thin lines: measured ratio with its "
                "95 % interval from the scatter of repeated tests; an arrow marks an interval "
                "without an upper end. Bars: range between the ratio of lives (L) and the ratio "
                "of ductilities (D) from the creep tests, without their scatter."
            ),
            label="fig:holds",
        ),
    ]


def _word(number: int) -> str:
    return {1: "One", 2: "Two", 3: "Three"}[number]


def _long(rows: list[dict]) -> list[str]:
    found = ", ".join(
        f"{sig(row['long'], 2)} against {sig(row['short'], 2)} (cast {row['cast']})" for row in rows
    )
    return [f"{found}."]
