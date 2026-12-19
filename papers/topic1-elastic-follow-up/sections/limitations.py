"""Section 9: what the paper does not show, and what comes next."""

from __future__ import annotations

import tables
from context import Context
from wording import text


def section(paper: Context) -> list:
    n = paper.numbered
    low_stress = max(paper.results["relaxation_tests"]["rows"], key=_miss)
    return [
        "## Limitations and further work {#sec:limits}",
        text(
            "**The model.** It is a single point with a scalar stress, in a tensile dwell at",
            "one temperature. The stress at the start of the dwell is an input. Solutions of",
            "the dwell equations are assumed to exist, except for Norton creep. The multiaxial",
            "ductility factor is constant only when the stress state relaxes proportionally.",
            "@sec:constraint treats the opposite limit, a mean stress that is held, with an",
            "exponential factor used beyond the stress states of the tests it was fitted to;",
            "a mean stress that relaxes in part, which is what a structure would give, is",
            "not modelled. There the stress dependence of the ductility is taken at the",
            "equivalent stress and not, as in R5, at the maximum principal stress (@sec:held).",
            "Compressive dwells, a change of temperature within a dwell and a start stress",
            "below the primary stress are not modelled.",
        ),
        text(
            "**What is not proved.** No theorem covers a primary load together with strain",
            "hardening, which is the combination that practice uses; the 432-case scan of",
            "@sec:fz supports it. No theorem covers the two-branch creep law together with a",
            "rate-dependent ductility. The master curve, the worst-case ratio and the bound",
            f"({n.name('master-curve')} to {n.name('shelves')}) are proved for Norton creep",
            "with a constant follow-up factor and no primary load; for the full creep law",
            "they are numerical observations, and the relaxation tests of @sec:experiments",
            "show that primary creep carries most of the measured relaxation. The critical",
            "constraint ratio of @sec:held is numerical; only the sufficient value",
            f"$1 + m_1 - n_1$ is proved ({n.name('constraint')}). The bounding",
            f"cycle ({n.name('bounding-cycle')}) and the results for a factor that varies in",
            "time are proved without a primary load.",
        ),
        text(
            "**Data.** The material data are public mean values. The base ductility curve was",
            "read by eye from a published plot. The published fits belong to one cast, and",
            "the stress-modified fit is used here at 550 °C, below the 570 to 700 °C of the",
            "tests it was fitted to; that changes its level and not its exponents. A later",
            "paper on the method [@spindlerpayten2011] was not available to this work. The",
            "creep law is stated to be valid up to 1 % strain. The elastic constants and the",
            "stresses are assumed round numbers. The numbers in @sec:numerics show the size of",
            "effects in the model and should not be read as an assessment.",
        ),
        text(
            "**Experiments.** The relaxation model is not validated at low stress: in the one",
            f"test from {low_stress['start_stress']:g} MPa its stress drop was",
            f"{tables.stress_drop_ratio(low_stress):.1f} times the measured one. No experiment",
            "tests the size of the damage effect of follow-up, the worst-case creep rate or",
            "the bound against measured damage. The replot of published creep-fatigue tests",
            "shows where such tests sit on the master curve and does not test it",
            "(@sec:experiments).",
        ),
        text(
            "**What only access to R5 can settle.** Three points could not be checked from",
            "public sources: whether the current revision defines $Z_s$ through @eq:floor,",
            'and which stress it uses for $sigma_"ss"$; the ductility constants that',
            "assessments use for Type 316H; and whether R5 prescribes mean or bounding creep",
            "data for the relaxation calculation.",
        ),
        text(
            "**Novelty.** The results of @sec:new are called new only in the sense that they",
            "were not found in the literature reviewed. The search was made by an AI model",
            "over openly accessible sources and the papers that the first author supplied. R5",
            "itself, its supporting reports and conference proceedings behind a paywall were",
            "not searched, and results of this kind may exist there.",
        ),
        text(
            "**Review.** The modelling choices were checked against the published sources by",
            "the AI model that produced this draft, and the Lean definitions were audited in a",
            "second, independent run of the model. Neither is a substitute for review by an",
            "engineer who uses the procedure. The proposed second author has not yet seen the",
            "draft.",
        ),
        text(
            "**Further work.** The planned second part concerns carburisation. A carburised",
            "surface layer has a different creep strength and ductility from the metal beneath",
            "it [@cakstins2020], so each layer acts as elastic follow-up for the other, and the",
            "ordering and bounding results of this paper are the lemmas that such a model",
            "needs. Two extensions of this part come first: a theorem for a primary load with",
            "strain hardening, and the evolution of the start-of-dwell stress from cycle to",
            "cycle.",
        ),
    ]


def _miss(row: dict) -> float:
    return abs(row["model_end_stress"] - row["measured_end_stress"])
