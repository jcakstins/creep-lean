"""Section 3, the first claim: a layer that hardens under load."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    closing,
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
    assert max(f.more_at_test_stress) > min(strains), "above the smallest strain with cracks"
    in_elastic_strains = [row["lag_bound"] * results["modulus"] / row["load"] for row in rows]
    shown = results["carburised_in_service"]["shown"]
    return [
        "## A layer that forms under load {#sec:service}",
        text(
            "**Finding.** Let the section be loaded while all of it is alike, and the layer harden",
            "after that under the held load. The layer then ends with",
            "less creep strain than the section, by at most the elastic strain of the stress",
            "that the layer gains. A layer that was hard before loading and starts above its",
            "steady-state stress ends with more. Both hold for layer and bulk of one modulus.",
            "Test specimens are carburised before loading,",
            f"and in {len(f.more)} of the {f.cases} cases that Part II computes from the published",
            "tensile data of these tests the layer starts above its steady-state stress. Part II",
            f"has {f.weaker_cases} more, with a lower creep strength of the layer from another",
            "source, and in all of these it does too. In plant the layer forms under",
            "load [@hughes2019]. An internal report of 2014 expects that an extra",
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
            while alike, so that each starts at the mean stress $P >= 0$. The bulk creeps by
            Norton's law. Let the layer then harden under the held load, on any course, to a
            creep strength $rho >= 1$ times that of the bulk: at every instant its strength
            lies between that of the bulk and its final value. Then the stress $sigma_L$ of
            the layer stays between $P$ and its final steady-state value $sigma_L^*$, and
            its creep strain $c_L$ is below the creep strain of the specimen by the amount
            in @eq:lag, which is not negative and is at most the right side of @eq:lag.""",
            """Let an equal section have the finished layer from the start, loaded to the same
            $P$, and let its layer start at a stress $sigma_S (0) >= sigma_L^*$. Its creep
            strain $c_S$ then exceeds the strain that its section has gained, by an amount
            that never falls and tends to $(sigma_S (0) - sigma_L^*) \\/ E$. At any instants
            $t_1$ and $t_2$ at which the two sections have gained the same strain, @eq:kinds
            holds.""",
        ),
        tb.equation(
            "0 <= c_S (t_1) - c_L (t_2) <= (sigma_S (0) - P) / E",
            label="eq:kinds",
        ),
        proof(
            f"The equality is {n.name('slice-strain')} with $sigma_L (0) = P$. Its proof uses",
            "only the shared strain, so it holds while the creep law changes. The final",
            "steady-state stress of the layer is $sigma_L^* = rho P \\/ (1 + phi (rho - 1))$,",
            "the known solution for two Norton bars [@hyde1996]. By @eq:model",
            "$D^+ sigma_L = -(1 - phi) E (D^+ c_L - D^+ c_B)$, with $c_B$ the creep strain of",
            "the bulk. If $0 <= sigma_L < P$, the layer carries less than the bulk and creeps",
            "no faster than bulk material would at its stress, so $D^+ sigma_L >= 0$. If",
            "$sigma_L < 0$, the layer shortens while the bulk, which is in tension, lengthens,",
            "and again $D^+ sigma_L >= 0$. If",
            "$sigma_L > sigma_L^*$, the layer creeps at least as fast as the finished layer",
            "does at $sigma_L^*$. That is the final steady rate, and the bulk, which carries",
            "less than in the final steady state, creeps no faster than that. So",
            "$D^+ sigma_L <= 0$. A stress that cannot fall below $P$ or rise above",
            "$sigma_L^*$ stays between them (the comparison lemma of Part I",
            "[@cakstins2026]).",
            end=False,
        ),
        text(
            "For the layer that was hard before loading, Part II [@cakstins2026b] gives a",
            "stress $sigma_S$ that falls from $sigma_S (0)$ and tends to $sigma_L^*$. By",
            f"{n.name('slice-strain')} its creep strain exceeds the strain gained by",
            "$(sigma_S (0) - sigma_S) \\/ E$. At equal gains of strain the two differences add",
            "up to",
        ),
        tb.equation(
            "c_S (t_1) - c_L (t_2) = (sigma_S (0) - sigma_S (t_1)) / E + (sigma_L (t_2) - P) / E,",
            label="eq:difference",
        ),
        closing(
            "where the first term lies between 0 and $(sigma_S (0) - sigma_L^*) \\/ E$ and the",
            "second between 0 and $(sigma_L^* - P) \\/ E$.",
        ),
        text(
            "**Evidence.** The proposition is proved in Lean for a layer whose strength is",
            "the same through its depth. The solver agrees with it for a layer hardened at",
            "once and for layers hardened in proportion to time while the specimen crept by",
            "0.1 % and by 1 %: the creep strain of the layer never exceeded that of the",
            "specimen, and the lag ended at the bound to the figures shown (@tbl:service).",
            "The size of the difference between the two kinds is computed, not proved: it",
            "takes the start stresses that Part II works out from published tensile data.",
        ),
        tables.service(results),
        tb.figure(
            figures.lag(results, f.precarburised),
            caption=(
                f"A layer of {sig(shown['strength_ratio'], 3)} times the creep strength of the "
                f"bulk that hardens under a held {shown['load']:.0f} MPa, at three rates of "
                "hardening (solver): its creep strain falls behind that of the specimen and "
                "stops at the bound of @eq:lag. The layer takes "
                f"{100 * shown['layer_share']:.1f} % of the section. The band is the range of "
                f"the start over-strain of the layer in the {f.cases} cases of Part II named in "
                "the text, of specimens carburised before loading, at 200 to 296 MPa."
            ),
            label="fig:lag",
        ),
        text(
            "**What it is worth.** The lag is proportional to the load, here",
            f"{span(in_elastic_strains)} times the elastic strain $P \\/ E$ of the section for",
            "the two layers of the High Mn cast:",
            f"{span(f.lag_at_test_stress)} % strain at 240 MPa and",
            f"{span(f.lag_at_low_stress)} % at 100 MPa. For a specimen carburised before",
            "loading, Part II found the start over-strain of the layer,",
            "$(sigma_S (0) - sigma_L^*) \\/ E$, between",
            f"{signed(min(f.precarburised), 1)} and +{sig(max(f.precarburised), 1)} % strain",
            f"in {f.cases} cases. In the {len(f.more)} cases in which it is positive the",
            f"right side of @eq:kinds is {span(f.more)} % strain, and",
            f"{span(f.more_at_test_stress)} % at 240 MPa. The test specimen is then the more",
            "severe of the two for the layer. In the other cases the layer starts below its",
            "steady-state stress, and the sign of the difference is not fixed during the dwell.",
            "Once both layers are steady it is that of $sigma_S (0) - P$, and the specimen",
            f"carburised before loading has crept more there too, by {span(f.more_when_steady)} %",
            "strain.",
        ),
        text(
            "The effect is bounded but not negligible at test stresses. A difference of",
            f"{sig(max(f.more_at_test_stress), 2)} % exceeds the smallest creep strain at",
            f"which the sectioned tests showed cracks, {sig(min(strains), 2)} %, and is",
            f"{100 * max(f.more_at_test_stress) / max(strains):.0f} % of the largest strain",
            f"tested, {sig(max(strains), 2)} %. At plant stresses the lag is smaller in",
            "proportion.",
        ),
        text(
            "Two things are left out. Before the surface carburises it creeps as bulk",
            "material and accumulates damage against the ductility it has then. And the",
            "ductility of a layer formed under load need not be that of a layer formed",
            "without it.",
        ),
    ]
