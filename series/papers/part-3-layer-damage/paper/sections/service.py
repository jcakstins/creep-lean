"""Section 3, the first claim: a layer that hardens under load."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    proof,
    sig,
    text,
)

import figures
import tables
from facts import facts, signed, span


def section(paper: Context) -> list:
    n = paper.numbered
    results = paper.results
    f = facts(paper)
    rows = results["carburised_in_service"]["rows"]
    reached = [lag["largest"] / row["lag_bound"] for row in rows for lag in row["lag"].values()]
    least = min(lag["least"] for row in rows for lag in row["lag"].values())
    assert max(reached) <= 1.0 + 1e-6 and least >= -1e-12, "the corollary's bounds hold"
    strains = [
        test["creep_strain"]
        for row in results["cracking_against_strain"]["rows"]
        for test in row["tests"]
    ]
    assert f.specimen_over_plant > min(strains), "larger than the smallest strain with cracks"
    in_elastic_strains = [row["lag_bound"] * results["modulus"] / row["load"] for row in rows]
    shown = results["carburised_in_service"]["shown"]
    return [
        "## A layer that forms under load {#sec:service}",
        text(
            "**Finding.** A layer that hardens while the section is under load ends with",
            "less creep strain than the section, by at most the elastic strain of the stress",
            "that the layer gains. A specimen that is carburised first and loaded afterwards",
            "can end with more. Test specimens are of the second kind and plant is of the",
            "first [@hughes2019]. An internal report of 2014 expects that an extra",
            "increment of creep strain in the layer, of either sign, may have to be allowed",
            "for in each cycle [@chevalier2014]. No statement of the sign or the size of the",
            "difference between the two kinds was found in the sources read.",
        ),
        tb.equation(
            "0 <= epsilon (t) - epsilon (0) - c_L (t) = (sigma_L (t) - P) / E <= "
            "(P (rho - 1) (1 - phi)) / (E (1 + phi (rho - 1)))",
            label="eq:lag",
        ),
        n.statement(
            "service",
            """Let a bulk and a layer of share $phi$ have one modulus $E$ and be loaded
            while alike, so that each starts at the mean stress $P$. The bulk creeps by
            Norton's law. Let the layer then harden under the held load, on any course, to a
            creep strength $rho >= 1$ times that of the bulk: at every instant its strength
            lies between that of the bulk and its final value. Then the stress $sigma_L$ of
            the layer stays between $P$ and its final steady-state value, and its creep
            strain $c_L$ is below the creep strain of the specimen by the amount in @eq:lag,
            which is not negative and is at most the right side of @eq:lag.""",
        ),
        proof(
            f"The equality is {n.name('slice-strain')} with $sigma_L (0) = P$. Its proof uses",
            "only the shared strain, so it holds while the creep law changes. The final",
            "steady-state stress of the layer is $sigma_L^* = rho P \\/ (1 + phi (rho - 1))$,",
            "the known solution for two Norton bars [@hyde1996]. By @eq:model",
            "$D^+ sigma_L = -(1 - phi) E (D^+ c_L - D^+ c_B)$, with $c_B$ the creep strain of",
            "the bulk. If $sigma_L < P$, the layer carries less than the bulk and creeps no",
            "faster than bulk material would at its stress, so $D^+ sigma_L >= 0$. If",
            "$sigma_L > sigma_L^*$, the layer creeps at least as fast as the finished layer",
            "does at $sigma_L^*$. That is the final steady rate, and the bulk, which carries",
            "less than in the final steady state, creeps no faster than that. So",
            "$D^+ sigma_L <= 0$. A stress that cannot fall below $P$ or rise above",
            "$sigma_L^*$ stays between them (the comparison lemma of Part I",
            "[@cakstins2026]).",
        ),
        text(
            "**Evidence.** The proposition is proved in Lean for a layer whose strength is",
            "the same through its depth. The solver agrees with it for a layer hardened at",
            "once and for layers hardened in proportion to time while the specimen crept by",
            "0.1 % and by 1 %: the creep strain of the layer never exceeded that of the",
            "specimen, and the lag ended at the bound to the figures shown (@tbl:service).",
        ),
        tables.service(results),
        tb.figure(
            figures.lag(results, f.precarburised),
            caption=(
                f"A layer of {sig(shown['strength_ratio'], 3)} times the creep strength of the "
                f"bulk that hardens under a held {shown['load']:.0f} MPa, at three rates of "
                "hardening (solver): its creep strain falls behind that of the specimen and "
                "stops at the bound of @eq:lag. The band is the range of the start "
                "over-strain of the layer of a specimen carburised before loading (Part II)."
            ),
            label="fig:lag",
        ),
        text(
            "**What it is worth.** The lag is proportional to the load, here",
            f"{span(in_elastic_strains)} times the elastic strain $P \\/ E$ of the section:",
            f"{span(f.lag_at_test_stress)} % strain at 240 MPa and",
            f"{span(f.lag_at_low_stress)} % at 100 MPa. For a specimen carburised before",
            "loading the same identity gives the other sign where the layer starts above",
            "its steady-state stress: the layer sheds stress, and its creep strain exceeds",
            "that of the specimen by an amount that rises to its start over-strain $q_L$",
            "(also proved in Lean, for two bars).",
            "Part II found $q_L$ between",
            f"{signed(min(f.precarburised), 1)} and +{sig(max(f.precarburised), 1)} % strain",
            "from the published tensile data. So at one creep strain of the section, the",
            "layer of a pre-carburised specimen can carry up to about",
            f"{sig(f.specimen_over_plant, 1)} % more creep strain than a layer formed under",
            "the same load, and where its layer starts over-stressed the specimen is the",
            "more severe of the two for the layer.",
        ),
        text(
            "The effect is bounded but not negligible at test stresses. A difference of up",
            f"to about {sig(f.specimen_over_plant, 1)} % exceeds the smallest creep strain at",
            f"which the sectioned tests showed cracks, {sig(min(strains), 2)} %, and is",
            f"{100 * f.specimen_over_plant / max(strains):.0f} % of the largest strain tested,",
            f"{sig(max(strains), 2)} %. At plant stresses the lag is smaller in proportion.",
        ),
        text(
            "Two things are left out. Before the surface carburises it creeps as bulk",
            "material and accumulates damage against the ductility it has then. And the",
            "ductility of a layer formed under load need not be that of a layer formed",
            "without it.",
        ),
    ]
