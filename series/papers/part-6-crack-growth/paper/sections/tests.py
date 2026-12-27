"""Section 5: the published interrupted tests against the growth law."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

import figures
import tables
from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    t = f.tests
    deep, mean = t["exponent"]["deepest"], t["exponent"]["mean"]
    thick, thin = t["line"]["thick"], t["line"]["thin"]
    by_q, first = t["line_by_exponent"], f.results["first_depth"]
    low, high = t["against_deepest"]["crowded"]
    near, far = f.within(2.0)
    predicted = t["predicted_line"]
    fitted = t["against_deepest"]["single_fitted"]
    near_implied, far_implied = f.implied(0), f.implied(1)
    rates = t["implied"]["rate"]
    trends = [row["trend"] for row in (near_implied, far_implied)]
    least = f.least_implied()

    def percent(values: list[float]) -> str:
        return span([100 * value for value in values])

    def ratio(spacing: int) -> list[float]:
        """Mean predicted over measured depth, over the ranges of the two weak assumptions."""
        rows = [*t["sensitivity"]["layer"], *t["sensitivity"]["start"]]
        return [row["against"][spacing]["mean"] for row in rows]

    return [
        "## Comparison with tests {#sec:tests}",
        text(
            "The growth load of a test is taken as $(sigma epsilon^c)^q t^(1 - q)$, from the",
            "measured creep strain and time. This assumes steady creep and is an upper value",
            f"for any other creep curve, by step 2 of the proof of {n.name('any-law')}.",
        ),
        "### What the depths show without a model of the crack {#sec:free}",
        text(
            "**The exponent.** The power $q$ for which depth best follows the growth load, with a",
            f"level of its own for each of the four conditions, is {sig(deep['q'], 2)} for the",
            f"deepest cracks (95 % interval {sig(deep['low'], 2)} to {sig(deep['high'], 2)}) and",
            f"{sig(mean['q'], 2)} for the mean ({sig(mean['low'], 2)} to {sig(mean['high'], 2)}).",
            f"The usual value is {f.q:g}. No ductility, spacing or growth coefficient enters this",
            "fit. Depth that follows the creep work, which is $q = 1$, lies just outside both",
            "intervals. Depth that follows the creep strain alone, without the stress, is not",
            "excluded at the 95 % level.",
        ),
        text(
            "**The shape.** For the 0.14 mm layers the deepest cracks lie on a straight line",
            f"against growth load (@fig:tests b). The line starts at {sig(thick['start'], 2)} ±",
            f"{sig(thick['start_error'], 1)} mm and has no curvature that can be told from zero.",
            f"The tests were loaded at {t['highest_stress']:.0f} MPa or less, where loading alone",
            "was reported to leave no cracks in the layer, so the cracks began far shallower than",
            "this. A convex curve from a shallow start cannot follow such a line. By",
            f"{n.name('shape')} a growth function that does not fall with depth is excluded for",
            "these layers, and with it a single crack in uniform material, whatever its ductility",
            f"and $D$. This needs the exponent $q$, here {f.q:g}. For the {len(by_q)}",
            f"values that were tried from {by_q[0]['q']:g} to {by_q[-1]['q']:g} the line starts at",
            f"{sig(min(row['start'] for row in by_q), 1)} to",
            f"{sig(max(row['start'] for row in by_q), 2)} mm, at least",
            f"{sig(min((row['start'] - first) / row['start_error'] for row in by_q), 2)} standard",
            f"errors deeper than the {first:g} mm that the model takes for the first crack. Its",
            f"curvature is at most {sig(max(row['curvature_over_error'] for row in by_q), 2)}",
            "times its error.",
            f"For the thin layers the line starts at {sig(thin['start'], 1)} ±",
            f"{sig(thin['start_error'], 1)} mm, and nothing follows from it.",
        ),
        text(
            f"**Arrest.** {t['past_layer']} of the {t['count']} deepest cracks are deeper than the",
            "layer. No levelling off at its edge is seen.",
        ),
        "### The ductility that the tests imply {#sec:implied}",
        text(
            "The growth load and the depth are measured, so the ductility can be left as the",
            f"unknown. By @eq:ductility each of the {len(rates)} cracks past the layer gives the",
            "mean ductility of the bulk that it has crossed. In the layer the ductility counts",
            "divided by $M^q$, because the stress is $M$ times higher there.",
        ),
        text(
            f"The implied bulk ductility has a median of {sig(100 * near_implied['median'], 2)} %",
            f"for the closer spacing and {sig(100 * far_implied['median'], 2)} % for the wider",
            f"one. Half of the values lie within {percent(near_implied['quartiles'])} % and",
            f"{percent(far_implied['quartiles'])} % (@fig:implied). The creep rates of the tests",
            f"differ by a factor of {sig(max(rates) / min(rates), 2)}, and the implied values show",
            "no trend with them. The best power of the rate is zero within its standard error,",
            f"{sig(max(row['error'] for row in trends), 1)}. The ductility of the",
            "layer matters little. With 0 to 5 % for it, no crack gives less than",
            f"{sig(100 * least, 2)} % for the bulk at either spacing.",
        ),
        tb.figure(
            figures.implied(f),
            caption=(
                "The bulk ductility that each crack past the layer implies, against the mean creep "
                "rate of its test. No ductility of the bulk is assumed. The lines are the two "
                "published values for this steel."
            ),
            label="fig:implied",
        ),
        text(
            "**Against published values.** Two were found. A ductility of",
            f"{100 * f.results['ductility']['bulk']:.0f} % was measured on as-received Type 316H",
            "at 550 °C [@zhou2020]. A curve for low creep rates gives",
            f"{sig(100 * t['low_ductility'], 2)} % [@bradford23]. With the lower one the",
            "cracks would have to grow at least",
            f"{sig(least / t['low_ductility'], 1)} times more slowly than the law says, or start",
            "only after most of the growth load has passed. The measured one is below nearly all",
            "of the implied values, so it over-predicts the depth.",
        ),
        text(
            "**What this does not show.** The tests fix only the ratio of the ductility to $D$,",
            "and only for a crack that starts with the test. A crack that starts later has had",
            "less growth load and implies a lower ductility.",
            "At the wider spacing the median is",
            f"{sig(far_implied['median'] / f.results['ductility']['bulk'], 2)} times the measured",
            "value. This points to the closer spacing or to a smaller $D$.",
        ),
        "### What the growth law predicts {#sec:predicts}",
        text(
            "The depth is found from @eq:balance and @eq:limits, with the inputs of @tbl:inputs.",
            "With both",
            "neighbours and two ductilities the predictions are on average",
            f"{sig(low['mean'], 3)} and {sig(high['mean'], 3)} times the deepest crack for the two",
            f"spacings, and {near} and {far} of the {t['count']} are within a factor of two",
            "(@fig:tests). The scatter",
            f"factors are {sig(low['scatter'], 3)} and {sig(high['scatter'], 3)}. A rule with no",
            "mechanics in it, a fixed multiple of the layer depth, leaves",
            f"{sig(t['baseline_scatter']['layer_depth'], 3)} (@tbl:explanations).",
        ),
        tables.explanations(f),
        tb.figure(
            figures.tests(f),
            caption=(
                "The deepest cracks of the tests. (a) Predicted against measured depth. (b) Depth "
                "against growth load, with the predictions for a layer of 0.14 mm and "
                f"neighbours at {sig(t['spacings'][0], 2)} mm. The predictions are not fitted."
            ),
            label="fig:tests",
        ),
        text(
            "**With these inputs neither cause is enough alone.** One crack alone is predicted far",
            "too deep, and more so at high growth loads. Neighbours with one ductility give the",
            "right size and a wide scatter, because the depth of the layer then plays no part.",
            "Both together give the smallest scatter. They also explain the straight line: the",
            "crack crosses the brittle layer at little growth load, and in the bulk its driving",
            "length is set by the spacing and stays constant. This rests on the inputs. One crack",
            "behind a brittle layer, without neighbours, would have the right size and scatter by",
            f"{sig(fitted['scatter'], 3)} times if the ductility of the bulk were",
            f"{sig(100 * fitted['bulk_ductility'], 2)} %. The shape of the curve does not exclude",
            f"it. The measured ductility of {100 * f.results['ductility']['bulk']:.0f} % does,",
            "with the growth coefficient of the literature.",
            f"The measured line rises by {sig(1000 * thick['slope'], 2)} ±",
            f"{sig(1000 * thick['slope_error'], 1)} µm for one unit of growth load, from",
            f"{sig(thick['start'], 2)} mm. The predicted lines rise by",
            f"{sig(1000 * predicted[0]['slope'], 2)} and {sig(1000 * predicted[1]['slope'], 2)} µm",
            f"for the two spacings, from {sig(predicted[0]['start'], 2)} mm, the edge of the",
            "layer. They start somewhat too deep.",
        ),
        text(
            "**What the result depends on.** The layer ductility and the depth of the starting",
            "crack hardly matter. Between 0.3 and 5 % for the first and between 0.002 and 0.04",
            f"mm for the second, the mean ratio stays within {span(ratio(0), 3)} at the closer",
            f"spacing and {span(ratio(1), 3)} at the wider one. The tests therefore say little",
            "about either. The bulk ductility and the spacing matter (@sec:implied). For a bulk",
            "ductility of",
            f"10 to 40 % the mean ratio is {span(f.sensitivity('bulk', 'mean', 0.1, 0.4))} and",
            f"the scatter factor {span(f.sensitivity('bulk', 'scatter', 0.1, 0.4), 3)}.",
        ),
    ]
