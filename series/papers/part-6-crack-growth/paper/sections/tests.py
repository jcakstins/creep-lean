"""Section 5: comparison of the growth law with published interrupted tests."""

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
            "measured creep strain and time. This assumes steady creep and is an upper value for",
            f"any other creep curve, by step 2 of the proof of {n.name('any-law')}.",
        ),
        "### Results independent of a crack model {#sec:free}",
        text(
            "**Exponent.** The exponent $q$ for which the depth best follows the growth load, with",
            f"a separate level for each of the four conditions, is {sig(deep['q'], 2)} for the",
            f"deepest cracks (95 % interval {sig(deep['low'], 2)} to {sig(deep['high'], 2)}) and",
            f"{sig(mean['q'], 2)} for the mean ({sig(mean['low'], 2)} to {sig(mean['high'], 2)}).",
            f"The usual value is {f.q:g}. No ductility, spacing or growth coefficient enters this",
            "fit. A depth that follows the creep work, which is $q = 1$, lies just outside both",
            "intervals. A depth that follows the creep strain alone, without the stress, is not",
            "excluded at the 95 % level.",
        ),
        text(
            "**Shape of the growth curve.** For the 0.14 mm layers the depth of the deepest cracks",
            "is a linear function of the growth load (@fig:tests b). The line starts at",
            f"{sig(thick['start'], 2)} ± {sig(thick['start_error'], 1)} mm and has no curvature",
            "that can be distinguished from zero. The tests were loaded at",
            f"{t['highest_stress']:.0f} MPa or less, for which loading alone was reported to leave",
            "no cracks in the layer, so that the initial depth of the cracks was far smaller than",
            "this. A convex curve from a small initial depth cannot follow such a line. By",
            f"{n.name('shape')} a growth function that does not decrease with depth is excluded",
            "for these layers, and with it a single crack in uniform material with a ductility",
            "that does not depend on the creep rate, irrespective of the values of this ductility",
            f"and of $D$. This requires the exponent $q$, here {f.q:g}. For the {len(by_q)}",
            f"values examined from {by_q[0]['q']:g} to {by_q[-1]['q']:g} the line starts at",
            f"{sig(min(row['start'] for row in by_q), 1)} to",
            f"{sig(max(row['start'] for row in by_q), 2)} mm, at least",
            f"{sig(min((row['start'] - first) / row['start_error'] for row in by_q), 2)} standard",
            f"errors deeper than the {first:g} mm assumed in the model for the first crack. Its",
            f"curvature is at most {sig(max(row['curvature_over_error'] for row in by_q), 2)}",
            f"times its error. For the thin layers the line starts at {sig(thin['start'], 1)} ±",
            f"{sig(thin['start_error'], 1)} mm, and no conclusion can be drawn from it.",
        ),
        text(
            f"**Arrest.** {t['past_layer']} of the {t['count']} deepest cracks are deeper than the",
            "layer. No plateau of the depth at the interface is observed.",
        ),
        "### Implied ductility of the bulk {#sec:implied}",
        text(
            "The growth load and the depth are measured, so that the ductility can be treated as",
            f"the unknown. By @eq:ductility each of the {len(rates)} cracks that have penetrated",
            "the layer gives the mean ductility of the bulk over its path. The ductility of the",
            "layer enters divided by $M^q$, because the stress is $M$ times higher there.",
        ),
        text(
            f"The implied bulk ductility has a median of {sig(100 * near_implied['median'], 2)} %",
            f"for the smaller spacing and {sig(100 * far_implied['median'], 2)} % for the larger",
            f"one. Half of the values lie within {percent(near_implied['quartiles'])} % and",
            f"{percent(far_implied['quartiles'])} % (@fig:implied). The creep rates of the tests",
            f"differ by a factor of {sig(max(rates) / min(rates), 2)}, and the implied values show",
            "no trend with them. The best-fit power of the rate is zero within its standard error,",
            f"{sig(max(row['error'] for row in trends), 1)}. The ductility of the layer has a",
            "minor influence. With values of 0 to 5 % for it, the lowest value for the bulk at",
            f"either spacing is {sig(100 * least, 2)} %.",
        ),
        tb.figure(
            figures.implied(f),
            caption=(
                "Bulk ductility implied by each crack that has penetrated the layer, as a "
                "function of the mean creep rate of its test. No ductility of the bulk is "
                "assumed. The lines are the two published values for this steel."
            ),
            label="fig:implied",
        ),
        text(
            "**Comparison with published values.** Two published values were identified. A",
            f"ductility of {100 * f.results['ductility']['bulk']:.0f} % was measured on",
            "as-received Type 316H steel at 550 °C [@zhou2020]. A curve for low creep rates gives",
            f"{sig(100 * t['low_ductility'], 2)} % [@bradford23]. With the lower value the cracks",
            f"would have to grow at least {sig(least / t['low_ductility'], 1)} times more slowly",
            "than the growth law predicts, or start only after most of the growth load has been",
            "applied. The measured value is below nearly all of the implied values and therefore",
            "overpredicts the depth.",
        ),
        text(
            "**Limits of the inference.** The tests determine only the ratio of the ductility to",
            "$D$, and only for steady creep and a crack that starts with the test. A crack that",
            "starts later has received less growth load and implies a lower ductility, and so does",
            "a test with primary creep. At the larger spacing the",
            f"median is {sig(far_implied['median'] / f.results['ductility']['bulk'], 2)} times the",
            "measured value. This indicates the smaller spacing or a smaller $D$.",
        ),
        "### Predictions of the growth law {#sec:predicts}",
        text(
            "The depth is obtained from @eq:balance and @eq:limits, with the inputs of",
            "@tbl:inputs. With neighbouring cracks and the two ductilities, the predictions are on",
            f"average {sig(low['mean'], 3)} and {sig(high['mean'], 3)} times the depth of the",
            f"deepest crack for the two spacings, and {near} and {far} of the {t['count']} are",
            "within a factor of two (@fig:tests). The scatter factors are",
            f"{sig(low['scatter'], 3)} and {sig(high['scatter'], 3)}. An empirical rule without",
            "mechanics, a fixed multiple of the layer depth, leaves",
            f"{sig(t['baseline_scatter']['layer_depth'], 3)} (@tbl:explanations).",
        ),
        tables.explanations(f),
        tb.figure(
            figures.tests(f),
            caption=(
                "Deepest cracks of the tests. (a) Predicted and measured depth. (b) Depth as a "
                "function of the growth load, with the predictions for a layer of 0.14 mm and a "
                f"crack spacing of {sig(t['spacings'][0], 2)} mm. The growth load $Lambda$ is "
                "divided by $Lambda_min$, the smallest of all tests. The predictions are not "
                "fitted."
            ),
            label="fig:tests",
        ),
        text(
            "**Separate and combined effects.** With these inputs neither the brittle layer nor",
            "the neighbouring cracks are sufficient alone. The depth of a single crack is strongly",
            "overpredicted, and more so at high growth loads. Neighbouring cracks with a uniform",
            "ductility give the correct magnitude and a large scatter, because the depth of the",
            "layer then has no influence. Of these variants the combination gives the smallest",
            "scatter. It also explains the linear increase: the crack penetrates the brittle layer",
            "at a small growth load, and in the bulk its driving length is governed by the spacing",
            "and remains constant. This conclusion depends on the inputs. A single crack behind a",
            "brittle layer, without neighbouring cracks, would have the correct magnitude and a",
            f"scatter factor of {sig(fitted['scatter'], 3)} if the ductility of the bulk were",
            f"{sig(100 * fitted['bulk_ductility'], 2)} %. The shape of the curve does not exclude",
            f"this case. The measured ductility of {100 * f.results['ductility']['bulk']:.0f} %",
            "does, with the growth coefficient of the literature.",
        ),
        text(
            "**Slope and start of the line.** The measured line has a slope of",
            f"{sig(1000 * thick['slope'], 2)} ± {sig(1000 * thick['slope_error'], 1)} µm per unit",
            f"of growth load and starts at {sig(thick['start'], 2)} mm. The predicted lines have",
            f"slopes of {sig(1000 * predicted[0]['slope'], 2)} and",
            f"{sig(1000 * predicted[1]['slope'], 2)} µm for the two spacings and start at",
            f"{sig(predicted[0]['start'], 2)} mm, the depth of the interface. They start at a",
            "depth that is somewhat too large.",
        ),
        text(
            "**Sensitivity to the inputs.** The ductility of the layer and the depth of the",
            "initial crack have a minor influence. Between 0.3 and 5 % for the former and between",
            f"0.002 and 0.04 mm for the latter, the mean ratio is {span(ratio(0), 3)} at",
            f"the smaller spacing and {span(ratio(1), 3)} at the larger one. The tests therefore",
            "provide little information on either. The ductility of the bulk and the spacing have",
            "a strong influence (@sec:implied). For a bulk ductility of 10 to 40 % the mean ratio",
            f"is {span(f.sensitivity('bulk', 'mean', 0.1, 0.4))} and the scatter factor",
            f"{span(f.sensitivity('bulk', 'scatter', 0.1, 0.4), 3)}.",
        ),
    ]
