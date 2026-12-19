"""Section 10: the conclusions, for R5-type assessments of creep damage in a dwell."""

from __future__ import annotations

import math

import tables
from context import Context
from wording import count, hours, sig, steps, text


def section(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    statements = len(paper.sources.statements)
    scan = results["follow_up_scan"]
    variants = {row["constant"]: row for row in results["ductility_ranges"]["variants"]}
    base, cast_bq = variants["published curve"], variants["cast BQ, stress-modified"]
    rate_only = variants["cast BQ, rate only"]
    bound_rows = tables.bound_rows(
        results, model="full law, primary creep restarted", follow_up=3.0, dwell=1500.0
    )
    over_mean = [row["bound"] / row["mean_law_damage"] for row in bound_rows]
    with_follow_up = results["follow_up_tests"]["rows"]
    tests = results["relaxation_tests"]["rows"] + with_follow_up
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in tests)
    held_rate, held_modified = results["constraint"]["cases"]
    return [
        "## Conclusions {#sec:conclusions}",
        text(
            "For one dwell at one material point, with the stress relaxing under elastic",
            "follow-up as in R5 and creep damage counted by ductility exhaustion:",
        ),
        steps(
            f"""The rule that a larger follow-up factor is the conservative choice is a
            theorem for every creep law that is non-decreasing in stress, provided the damage
            rate does not fall with stress ({n.name("follow-up")}, {n.name("direction")}).
            For Norton creep with stress-modified ductility the condition is
            $n_1 <= 1 + m_1 \\/ n$, which all the public ductility data for Type 316H used
            here satisfy. Neglecting relaxation is then a bound.""",
            f"""The rule carries over to a primary load, to a follow-up factor that varies in
            time, to dwells of different lengths and to separable strain hardening
            ({n.name("primary")}, {n.name("bounding-cycle")}, {n.name("hardening")}). It is
            not a theorem for a general hardening law with a rate-dependent ductility: there
            is a counterexample. With the public creep law for Type 316H, {scan["cases"]}
            cases showed no exception.""",
            f"""For creep without hardening and without a primary load, the damage of a dwell
            grows at most in proportion to the follow-up factor ({n.name("proportional")}).
            This bounds the price of a conservative choice of $Z$.""",
            f"""For Norton creep the damage of a dwell is a reference damage, which contains
            no creep law, times one curve of the relaxation ratio ({n.name("master-curve")}).
            The creep rate that gives the most damage is the one that relaxes the stress to
            $x^*$ of its start value ({n.name("worst-case")}): $x^*$ is
            {sig(base["worst_relaxation_ratio"], 2)} for the base curve and
            {sig(cast_bq["worst_relaxation_ratio"], 2)} for the published stress-modified
            exponents of one cast. The fastest creep law of a scatter band is therefore the
            bounding one only for dwells that relax the stress little. With the published
            stress-modified fit and the full creep law, the most damaging creep rate of the
            band gave up to {sig(cast_bq["largest_worst_over_fastest"], 2)} times the damage
            of the fastest.""",
            f"""The peak of that curve bounds the damage of a dwell without any creep
            coefficient ({n.name("shelves")}). At $Z = 3$ and 1500 h the bound is
            {sig(min(over_mean), 2)} to {sig(max(over_mean), 2)} times the damage with the
            mean creep law. It improves on the lower-shelf estimate only for short dwells:
            under about {hours(float(sig(base["longest_useful_dwell"], 2)))} h at $Z = 3$ and
            300 MPa with the base curve, and under
            {hours(float(sig(rate_only["longest_useful_dwell"], 2)))} h with the published
            fit against strain rate.""",
            f"""Conclusions 4 and 5 need the stress components to relax in proportion. If a
            mean stress is held in place while the equivalent stress relaxes, and the
            multiaxial ductility falls exponentially with the ratio of the two, the damage is
            unbounded in the creep coefficient, and from a constraint ratio
            $a = lambda sigma_h \\/ sigma_0$ of $1 + m_1 - n_1$ the fastest creep law is
            always the worst case ({n.name("constraint")}). Numerically, and with
            Spindler's rate-dependent multiaxial constants, that happens from
            $a = {sig(held_rate["critical_constraint"], 2)}$ for the base curve, a held mean
            stress of about
            {100 * held_rate["held_mean_stress"]["spindler_rate_dependent"]["critical"]:.0f} %
            of the start stress, and from $a = {sig(held_modified["critical_constraint"], 2)}$
            for the published stress-modified exponents, which is more than a uniaxial or an
            equal-biaxial stress holds.""",
            f"""With nothing fitted, the relaxation equation with follow-up reproduces
            {len(misses) - 1} of {len(misses)} published relaxation tests on Type 316H within
            {math.ceil(misses[-2]):.0f} MPa, {count(len(with_follow_up))} of them with
            measured follow-up factors up to
            {max(row["follow_up"] for row in with_follow_up):g}. It overstates the effect of
            follow-up on the remaining stress by {tables.follow_up_effect_excess(results)}
            and is not validated at low stress. Published tests
            support the direction of every follow-up result. None tests the size of the
            damage effect, the worst-case creep rate or the bound.""",
            f"""All {statements} statements are machine-checked in Lean 4, and each numbered
            result is also proved in ordinary mathematics in this paper. Proofs, code, data
            and text are regenerated from one repository.""",
        ),
        text(
            "The first two conclusions confirm existing practice and give its exact",
            "conditions. The next four were not found in the literature reviewed. None of",
            "them changes R5, and none has been reviewed by someone with access to it. The",
            "case that could change guidance, a carburised surface layer acting as elastic",
            "follow-up for the metal beneath it, is the subject of the planned second part.",
        ),
    ]
