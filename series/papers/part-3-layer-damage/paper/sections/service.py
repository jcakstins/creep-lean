"""Section 3: a layer formed under load and a pre-carburised layer."""

from __future__ import annotations

import math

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
    ratio = f.modulus_ratio
    of_the_bound = []
    for row in rows:
        for lag in row["lag_with_layer_modulus"].values():
            part = lag["final"] / row["lag_bound"]
            assert 1.0 / ratio - 1e-6 <= part <= 1.0 and lag["least"] >= -1e-12, "theorem 10"
            of_the_bound.append(100 * part)
    first_cracks, stress = min(
        (test["creep_strain"], f"{row['condition']}, {test['stress']:.0f} MPa")
        for row in results["cracking_against_strain"]["rows"]
        for test in row["tests"]
    )
    assert first_cracks == min(strains)
    carburised = results["carburised_steel"]
    (largest_difference,) = {
        (row["layer_share"], row["load"])
        for row in paper.sources.earlier(2)["cases"]["rows"]
        if row["layer_sheds"]
        and row["load"] == 240.0
        and math.isclose(
            100 * (row["start_stresses"][1] - row["load"]) / results["modulus"],
            max(f.more_at_test_stress),
        )
    }
    assert largest_difference[0] < 0.05, "the text names the thinner layer, after 8000 h"
    return [
        "## Creep strain of a layer formed under load {#sec:service}",
        text(
            "The section is assumed to be homogeneous when it is loaded, and the layer to form",
            "subsequently under the constant load. The creep strain of the layer then does not",
            "exceed that of the section, and is lower by at most the elastic strain of the stress",
            "that the layer gains. The creep strain of a pre-carburised layer that starts above",
            "its steady-state stress is higher than that of its section. Both results are proved",
            "for a layer that is uniform through its depth and has the modulus of the bulk, on the",
            f"conditions given in {n.name('service')}. For given initial stresses the higher",
            "modulus of carburised steel reduces both strain differences, as shown at the end of",
            "this section.",
        ),
        text(
            f"Test specimens are carburised before loading. In {len(f.more)} of the {f.cases}",
            "cases computed in [@cakstins2026b] from the published tensile data of these tests,",
            "the layer starts above its steady-state stress. The same holds in all",
            f"{f.weaker_cases} further cases of [@cakstins2026b], in which the layer has a lower",
            "creep strength taken from another source. In plant the layer forms under load",
            "[@hughes2019]. An internal report of 2014 anticipates that an additional increment",
            "of creep strain in the layer, of either sign, may have to be allowed for in each",
            "cycle [@chevalier2014]. No statement of the sign or the magnitude of the difference",
            "between the two sequences was identified in the sources consulted.",
        ),
        "### Bounds on the creep strain of the layer",
        text(
            "Let $c_L$ and $sigma_L$ denote the creep strain and the stress of the layer formed",
            "under load, $phi$ its area fraction, $rho$ its final creep strength divided by that",
            "of the bulk, and $E$ the modulus of both materials. The bounds on the lag of the",
            f"layer, on the conditions of {n.name('service')}, are",
        ),
        tb.equation(
            "0 <= epsilon (t) - epsilon (0) - c_L (t) = (sigma_L (t) - P) / E <= "
            "(P (rho - 1) (1 - phi)) / (E (1 + phi (rho - 1)))",
            label="eq:lag",
        ),
        n.statement(
            "service",
            """Let a bulk and a layer of area fraction $phi$ have one modulus $E$ and be loaded
            while their properties are identical, so that each starts at the mean stress
            $P >= 0$. Both creep by Norton's law with one exponent. Let the layer then harden
            under the constant load, along any history, to a creep strength $rho >= 1$ times that
            of the bulk: at every instant its strength lies between that of the bulk and its
            final value. Then the stress $sigma_L$ of the layer stays between $P$ and its final
            steady-state value $sigma_L^*$, and its creep strain $c_L$ is below the creep strain
            of the specimen by the amount in @eq:lag, which is not negative and is at most the
            right side of @eq:lag.""",
            """Let an equal section have the fully formed layer from the start, loaded to the
            same $P$, and let its layer start at a stress $sigma_S (0) >= sigma_L^*$. Its creep
            strain $c_S$ then exceeds the strain that its section has accumulated, by an amount
            that does not decrease and tends to $(sigma_S (0) - sigma_L^*) \\/ E$. At any instants
            $t_1$ and $t_2$ at which the two sections have accumulated the same strain,
            @eq:kinds holds.""",
        ),
        tb.equation(
            "0 <= c_S (t_1) - c_L (t_2) <= (sigma_S (0) - P) / E",
            label="eq:kinds",
        ),
        proof(
            f"The equality is {n.name('slice-strain')} with $sigma_L (0) = P$. Its proof uses",
            "only the common strain and therefore holds while the creep law changes. The final",
            "steady-state stress of the layer is $sigma_L^* = rho P \\/ (1 + phi (rho - 1))$,",
            "the known solution for two Norton bars [@hyde1996]. By @eq:model",
            "$D^+ sigma_L = -(1 - phi) E (D^+ c_L - D^+ c_B)$, with $c_B$ the creep strain of",
            "the bulk. If $0 <= sigma_L < P$, the layer carries a lower stress than the bulk, and",
            "its creep rate does not exceed that of the bulk material at the same stress, so that",
            "$D^+ sigma_L >= 0$. If $sigma_L < 0$, the layer shortens while the bulk, which is in",
            "tension, lengthens, and again $D^+ sigma_L >= 0$. If $sigma_L > sigma_L^*$, the",
            "creep rate of the layer is at least that of the fully formed layer at $sigma_L^*$.",
            "The latter is the final steady-state rate. The bulk, which carries a lower stress",
            "than in the final steady state, has a creep rate that does not exceed it. Hence",
            "$D^+ sigma_L <= 0$. A stress that cannot decrease below $P$ or increase above",
            "$sigma_L^*$ stays between them, by the comparison lemma of [@cakstins2026].",
            end=False,
        ),
        text(
            "For the layer carburised before loading, [@cakstins2026b] gives a stress $sigma_S$",
            "that decreases from $sigma_S (0)$ and tends to $sigma_L^*$. By",
            f"{n.name('slice-strain')} its creep strain exceeds the accumulated strain by",
            "$(sigma_S (0) - sigma_S) \\/ E$. At equal accumulated strains the sum of the two",
            "differences is",
        ),
        tb.equation(
            "c_S (t_1) - c_L (t_2) = (sigma_S (0) - sigma_S (t_1)) / E + (sigma_L (t_2) - P) / E,",
            label="eq:difference",
        ),
        closing(
            "where the first term lies between 0 and $(sigma_S (0) - sigma_L^*) \\/ E$ and the",
            "second between 0 and $(sigma_L^* - P) \\/ E$.",
        ),
        "### Numerical evaluation",
        text(
            "The proposition is proved in Lean for a layer whose strength is uniform through its",
            "depth. It was compared with numerical solutions for a layer that forms",
            "instantaneously after loading and for layers whose strength increases in proportion",
            "to time while the specimen creeps by 0.1 % and by 1 %. In these solutions the creep",
            "strain of the layer did not exceed that of the specimen, and the final lag was",
            "equal to the bound to the figures shown (@tbl:service, @fig:lag). The magnitude of",
            "the difference between the two sequences is computed and not proved, because it",
            "uses the initial stresses determined in [@cakstins2026b] from published tensile",
            "data.",
        ),
        tables.service(results),
        "### Magnitude of the strain differences",
        text(
            "The bound on the lag is proportional to the load. For the two layers of the High Mn",
            f"cast in @tbl:service it is {span(in_elastic_strains)} times the elastic strain",
            f"$P \\/ E$ of the section: {span(f.lag_at_test_stress)} % strain at 240 MPa and",
            f"{span(f.lag_at_low_stress)} % at 100 MPa.",
        ),
        text(
            "For a pre-carburised specimen the initial over-strain of the layer is $(sigma_S (0) -",
            "sigma_L^*) \\/ E_L$, with the modulus $E_L$ of carburised steel. For the stresses",
            f"computed in [@cakstins2026b] it is between {signed(min(f.precarburised), 2)} and",
            f"+{sig(max(f.precarburised), 2)} % strain in {f.cases} cases (@fig:lag). In the",
            f"{len(f.more)} cases in which it is positive the",
            f"right side of @eq:kinds is {span(f.more)} % strain, and",
            f"{span(f.more_at_test_stress)} % at 240 MPa. At equal section strain the",
            "pre-carburised specimen is then the more severe of the two conditions for the creep",
            "strain of the layer. At equal time the order can be reversed, because the section in",
            "which the layer forms has a higher creep rate until the layer is complete. In the",
            "remaining cases the layer starts below its steady-state stress, and the sign of the",
            "difference is not fixed during the dwell. Once both layers have reached the steady",
            "state, the difference at equal section strain has the sign of $sigma_S (0) - P$, and",
            "the creep strain of the pre-carburised",
            f"layer is higher in these cases also, by {span(f.more_when_steady)} % strain.",
        ),
        tb.figure(
            figures.lag(results, f.precarburised),
            caption=(
                "Difference between the creep strain of the layer and that of the specimen for a "
                f"layer with {sig(shown['strength_ratio'], 3)} times the creep strength and "
                f"{sig(ratio, 3)} times the modulus of the "
                f"bulk, formed under a constant {shown['load']:.0f} MPa, instantaneously or while "
                "the specimen accumulates a creep strain of 0.1 % or 1 % (numerical solution). The "
                "lower dashed line is the bound of @eq:lag, which is approached if the modulus of "
                "the layer remains that of the bulk. The upper dashed line is the bound divided "
                "by the ratio of the moduli. The layer "
                f"occupies {100 * shown['layer_share']:.1f} % of the section. The band is the "
                f"range of the initial over-strain of the layer in {f.cases} cases of "
                "pre-carburised specimens at 200 to 296 MPa [@cakstins2026b]."
            ),
            label="fig:lag",
        ),
        text(
            "The difference is bounded but not negligible at the test stresses. A difference of",
            f"{sig(max(f.more_at_test_stress), 2)} %, the largest at 240 MPa, which is that of",
            "the High Mn layer formed in 8000 h, exceeds the smallest creep strain at which",
            f"the sectioned tests showed cracks, {sig(min(strains), 2)} % ({stress}), and is",
            f"{100 * max(f.more_at_test_stress) / max(strains):.0f} % of the largest strain",
            f"tested, {sig(max(strains), 2)} %. At the stresses in plant the",
            "bound on the lag is lower in proportion.",
        ),
        "### Influence of the modulus of the layer",
        text(
            "Carburised steel has a higher modulus than the bulk. The values of [@cakstins2020]",
            f"at 550 °C are {carburised['layer_modulus'] / 1e3:.0f} and",
            f"{carburised['bulk_modulus'] / 1e3:.0f} GPa, a ratio of {sig(ratio, 3)}. For a",
            "layer whose modulus increases from $E$ to $E_L$ as it forms, with the new stiffness",
            "free of stress, the general result is given in [@cakstins2026h]. The stress of the",
            "layer remains between $P$ and $sigma_L^*$, and its creep strain does not exceed",
            "that of the section. The lag does not exceed the bound of @eq:lag. In the final",
            "steady state it is between $(sigma_L^* - P) \\/ E_L$ and $(sigma_L^* - P) \\/ E$.",
            "In numerical solutions with a modulus that increases in proportion to the strength",
            f"the final lag is {span(of_the_bound)} % of the bound, that is",
            f"{span(f.formed_stiffer[240.0])} % strain at 240 MPa and",
            f"{span(f.formed_stiffer[100.0])} % at 100 MPa (@tbl:service, @fig:lag). In these",
            "solutions the lag is smaller before the steady state. It is zero when the layer",
            "starts to form, so that credit for the final value would be non-conservative. An",
            "assessment that takes credit for the lag can use the excess of the current stress",
            "of the layer over $P$, divided by its current modulus [@cakstins2026h]. This",
            "quantity becomes $(sigma_L^* - P) \\/ E_L$ only in the final steady state.",
        ),
        text(
            "For a pre-carburised layer with the modulus $E_L$ the first term of @eq:difference is",
            "$(sigma_S (0) - sigma_S (t_1)) \\/ E_L$ [@cakstins2026b]. If the layer starts at or",
            "above its steady-state stress, the difference between the two sequences at equal",
            "section strain therefore remains between zero and the right side of @eq:kinds, and in",
            "the steady state it is not lower than $(sigma_S (0) - P) \\/ E_L$. The values above",
            "are then upper limits, and the difference in the steady state is not lower than",
            f"{span([value / ratio for value in f.more])} % strain in the {len(f.more)} cases. In",
            "the cases in which the layer starts below its steady-state stress, the difference in",
            f"the steady state is {span(f.more_when_steady_stiffer)} % strain.",
        ),
        text(
            "Two effects are omitted. Before the surface carburises it creeps as bulk material",
            "and accumulates damage relative to the ductility that it has at that time. In",
            "addition, the ductility of a layer formed under load is not necessarily that of a",
            "layer formed without load.",
        ),
    ]
