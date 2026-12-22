"""Section 7: the published interrupted tests against the growth law."""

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
    low, high = t["against_deepest"]["crowded"]
    near, far = f.within(2.0)
    average = t["against_mean"]
    predicted = t["predicted_line"]

    def ratio(spacing: int) -> list[float]:
        """Mean predicted over measured depth, over the ranges of the two weak assumptions."""
        rows = [*t["sensitivity"]["layer"], *t["sensitivity"]["start"]]
        return [row["against"][spacing]["mean"] for row in rows]

    return [
        "## Comparison with tests {#sec:tests}",
        text(
            f"Eaton-McKay et al. [@eatonmckay2022] report {t['count']} interrupted creep tests at",
            "550 °C on Type 316H carburised beforehand, with the depth of the deepest crack and",
            "the mean depth in each. The layers are about 0.03, 0.07 and 0.14 mm deep. The",
            "growth load of a test is taken as $(sigma epsilon^c)^q t^(1 - q)$, from the",
            "measured creep strain and time. This assumes steady creep and is an upper value",
            f"for any other creep curve, by step 2 of the proof of {n.name('any-law')}.",
        ),
        "### What the tests say without a model of the crack {#sec:free}",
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
            "The tests were loaded at 260 MPa or less, where loading alone was reported to",
            "leave no cracks in the layer, so the cracks began far shallower than this. A",
            f"convex curve from a shallow start cannot follow such a line. By {n.name('shape')}",
            "a growth function that does not fall with depth is excluded for these layers, and",
            "with it a single crack in uniform material, whatever the constants. For the thin",
            f"layers the line starts at {sig(thin['start'], 1)} ± {sig(thin['start_error'], 1)}",
            "mm, and nothing follows from it.",
        ),
        text(
            f"**Arrest.** {t['past_layer']} of the {t['count']} deepest cracks are deeper than the",
            "layer. No levelling off at its edge is seen. This agrees with the doubt about arrest",
            "in [@chevalier2018].",
        ),
        "### What the growth law predicts {#sec:predicts}",
        tb.figure(
            figures.tests(f),
            caption=(
                "The deepest cracks of the tests. (a) Predicted against measured depth. (b) Depth "
                "against growth load, with the predictions for a layer of 0.14 mm and "
                "neighbours at 0.42 mm. The predictions are not fitted."
            ),
            label="fig:tests",
        ),
        text(
            "The depth is found from @eq:balance and @eq:limits, with the constants of @sec:model",
            f"and @sec:layer and a starting crack of {f.results['first_depth']:g} mm. With both",
            "neighbours and two ductilities the predictions are on average",
            f"{sig(low['mean'], 3)} and {sig(high['mean'], 3)} times the deepest crack for the two",
            f"spacings, and {near} and {far} of the {t['count']} are within a factor of two",
            "(@fig:tests). The scatter",
            f"factors are {sig(low['scatter'], 3)} and {sig(high['scatter'], 3)}. A rule with no",
            "mechanics in it, a fixed multiple of the layer depth, leaves",
            f"{sig(t['baseline_scatter']['layer_depth'], 3)} (@tbl:explanations).",
        ),
        tables.explanations(f),
        text(
            "**Neither cause is enough alone.** One crack alone is predicted far too deep, and",
            "more so at high growth loads. Neighbours with one ductility give the right size",
            "and a wide scatter, because the depth of the layer then plays no part. Both",
            "together give the smallest scatter. They also explain the straight line: the crack",
            "crosses the brittle layer at little growth load, and in the bulk its driving",
            "length is set by the spacing and stays constant.",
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
            "about either. The bulk ductility and the spacing matter. For a bulk ductility of",
            f"10 to 40 % the mean ratio is {span(f.sensitivity('bulk', 'mean', 0.1, 0.4))} and",
            f"the scatter factor {span(f.sensitivity('bulk', 'scatter', 0.1, 0.4), 3)}.",
        ),
        text("**Where it fails.** Three things count against the comparison."),
        text(
            "*The bulk ductility was not chosen blind.* It was first taken as",
            f"{sig(100 * t['low_ductility'], 2)} %, the value of Part I for low creep rates.",
            "That gave depths many times too large and a scatter no better than with no model",
            "(@tbl:explanations). The larger value is a measured ductility for the same steel and",
            "temperature, but it was adopted after this was seen. The agreement in size and",
            "scatter holds only if the bulk is about that ductile. The straight line is a fact",
            "of the tests and does not depend on it.",
        ),
        text(
            "*Thin layers are predicted worse than thick ones.* Their shallowest cracks are",
            f"over-predicted by up to {sig(low['most'], 2)} and {sig(high['most'], 2)} times for",
            "the two spacings.",
        ),
        text(
            "*The mean crack is not predicted.* The mean depths are over-predicted by",
            f"{sig(average[0]['mean'], 2)} to {sig(average[1]['mean'], 2)} times. Most cracks",
            "start late or fall behind, and the model has neither.",
        ),
    ]
