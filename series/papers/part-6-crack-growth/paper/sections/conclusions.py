"""Section 7: the conclusions."""

from __future__ import annotations

from paperkit import Context, steps, text


def section(paper: Context) -> list:
    return [
        "## Conclusions {#sec:conclusions}",
        text(
            "A general model of creep crack growth up to fracture was derived and applied to",
            "carburised Type 316H steel. The conclusions are as follows.",
        ),
        steps(
            f"""**Growth load.** {paper.claim("growth-load")}""",
            f"""**Assumed ductility.** {paper.claim("lower-bound")}""",
            f"""**Relaxation dwell.** {paper.claim("dwell-bound")}
            {paper.claim("dwell-accuracy")}""",
            f"""**Most severe creep rate.** {paper.claim("worst-creep")}""",
            f"""**More ductile material at depth.** {paper.claim("arrest")}""",
            f"""**Life of a layer.** {paper.claim("layer-life")}""",
            f"""**Neighbouring cracks.** {paper.claim("spacing")}
            {paper.claim("spacing-tests")}""",
            f"""**End of growth.** {paper.claim("life-share")}""",
            f"""**Limiting wall thickness.** {paper.claim("wall")} {paper.claim("wall-size")}""",
            f"""**Fracture assessment with bulk properties.** {paper.claim("bulk-assessment")} Deep
            cracks can violate the condition on the weight function, and so can shallower cracks
            where the wall can rotate, as at a long axial crack in a tube.
            {paper.claim("layer-toughness")}""",
            f"""**Published tests.** {paper.claim("tests-line")}
            {paper.claim("tests-ductility")}""",
        ),
        text(
            "Three types of test would reduce the main uncertainties: crack growth in carburised",
            "steel, the time to initiation of the first crack, and crack growth in a specimen",
            "under relaxation. For thick sections the toughness of crept steel at 550 °C is",
            "required as well.",
        ),
    ]
