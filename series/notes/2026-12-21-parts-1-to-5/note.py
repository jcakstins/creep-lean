"""Typeset the research note on Parts I to V, as sent out for comment in December 2026.

    uv run --project ../../kit/v1 python note.py    # writes research-note.pdf and pages/ here

The note types in no number of Parts II to V: each comes from the results.json of the part it
belongs to or from its list of Lean statements. Its links go to the addresses the papers had
when it was sent. A later note goes in a folder of its own, so this one does not change.
"""

from __future__ import annotations

import json
import math
import re
from pathlib import Path

import method
import tabard as tb
from paperkit import KIT, SERIES, bullets, opening, save, sig, text

HERE = Path(__file__).resolve().parent
SERIES_PAPERS = HERE.parents[1] / "papers"
REPOSITORY_URL = "https://github.com/jcakstins/two-material-creep"
TITLE = "Machine-checked creep mechanics"
SUBTITLE = "A research note on five papers about elastic follow-up and carburised Type 316H steel"
DATE = "21 December 2026"
AUTHORS = "**Janis Cakstins**"
# The papers of this repository behind the note: directory, file and page count of each.
PAPERS = (
    (
        "II",
        "Stress redistribution in two-material creep",
        "two-bar-redistribution",
        "part-2-two-material-creep.pdf",
        16,
    ),
    (
        "III",
        "Creep damage through a carburised layer",
        "layer-damage",
        "part-3-layer-damage.pdf",
        12,
    ),
    (
        "IV",
        "Creep damage in a carburised cylinder",
        "cylinder-damage",
        "part-4-cylinder-damage.pdf",
        10,
    ),
    (
        "V",
        "A carburised layer under cyclic loading with dwells",
        "cyclic-dwell",
        "part-5-cyclic-dwell.pdf",
        13,
    ),
)
# Part I of the series, in its own repository: counts as published there.
EARLIER_URL = "https://github.com/jcakstins/creep-lean"
EARLIER_PDF = "papers/topic1-elastic-follow-up/part-1-elastic-follow-up.pdf"
EARLIER_TITLE = "Elastic follow-up and creep damage in a dwell"
EARLIER_PAPER_PAGES = 26
EARLIER_STATEMENTS = 66
# The lowest of the published multiaxial ductility factors that Part IV evaluates is stored by
# its study under this key; the highest is the form of Kim et al., evaluated as in its facts.py.
LOWEST_FACTOR = "ductility depends on rate"
STATUS = (
    f"This note covers the series *{SERIES}*. It is a hobby project and has not been "
    "peer reviewed. It draws on public sources and three internal EDF Energy reports from my "
    "PhD. I did not have R5 or R6."
)


def _span(values, digits: int = 2) -> str:
    low, high = sig(min(values), digits), sig(max(values), digits)
    return low if low == high else f"{low} to {high}"


def _percent(fraction: float) -> str:
    return f"{100 * fraction:.2f}"


def _results_of(part: int) -> dict:
    (path,) = SERIES_PAPERS.glob(f"part-{part}-*/paper/results.json")
    return json.loads(path.read_text(encoding="utf-8"))


def _statements_proved() -> int:
    """How many numbered statements the Lean libraries of Parts II to V have. The build stops
    unless every one is proved."""
    status = []
    for part in (2, 3, 4, 5):
        (listed,) = SERIES_PAPERS.glob(f"part-{part}-*/statements.md")
        entry = r"^### \S+: `\S+` \((proved|\*\*not proved\*\*)\)$"
        status += re.findall(entry, listed.read_text(encoding="utf-8"), re.MULTILINE)
    assert status and all(s == "proved" for s in status)
    return len(status)


def _body() -> list:
    results = _results_of(2)
    earlier = results["published_tests"]["earlier_value"]
    published = [
        row
        for row in results["cases"]["rows"]
        if row["strength_ratio"] > earlier["strength_ratio"] + 1e-9
    ]
    over = [100 * row["layer_over_strain"] for row in published]

    # Part III: damage through the layer of a test bar.
    damage = _results_of(3)
    averaged = damage["uniform_layer_damage"]["rows"]
    surface_stress = [v for row in averaged for v in row["surface_over_mean_strength"]]
    surface_damage = [v for row in averaged for v in row["damage_rate_factor"]]
    service = damage["carburised_in_service"]["rows"]
    lag = [100 * row["lag_bound"] for row in service if row["load"] == 240.0]

    # Part IV: a pressurised tube, over the published multiaxial ductility factors.
    tube = _results_of(4)
    cracking = tube["cracking_in_a_tube"]["rows"]
    highest = 1.609 * math.exp(-1.5 * tube["steady_state"]["surface_triaxiality"]) + 0.162
    in_a_tube = [row["hoop_strain"][LOWEST_FACTOR] for row in cracking] + [
        row["strain_over_ductility"] * highest * row["uniaxial_strain"] for row in cracking
    ]

    # Part V: the strain ranges that the proof stresses of one cast give.
    cyclic = _results_of(5)["steel"]

    url = REPOSITORY_URL
    part_one = (
        f"**Part I.** [{EARLIER_TITLE}]({EARLIER_URL}/blob/main/{EARLIER_PDF}) "
        f"({EARLIER_PAPER_PAGES} pages; results 1 and 4)."
    )
    others = [
        f"**Part {part}.** [{title}]({url}/blob/main/papers/{directory}/{pdf}) "
        f"({pages} pages; {findings})."
        for (part, title, directory, pdf, pages), findings in zip(
            PAPERS, ("result 2", "results 3 and 5", "result 6", "results 7 and 8"), strict=True
        )
    ]
    listed = [part_one, *others]
    return [
        opening.notice(what="note and of the five papers"),
        text(
            "**What this is.** This note summarises five papers on one process: creep",
            "moves stress from one part of a component to another, and creep damage follows.",
            "R5 describes how far this can go with the elastic follow-up factor $Z$.",
            "**Part I is the foundation.** It takes one uniform region that relaxes with",
            "follow-up factor $Z$, sets up the model and proves the basic results. Its main",
            "result is for a ductility that depends on strain rate. The creep damage of a",
            "dwell then has a single maximum, which gives a bound that does not need the",
            "creep coefficient. **Parts II to V extend the model to carburised Type 316H",
            "steel.** A carburised surface layer is harder than the metal beneath it and",
            "creeps more slowly. The two must strain together, so creep moves stress into",
            "the layer. Part II bounds how far this redistribution takes the creep strain",
            "from its steady state. Part III adds creep damage in a graded layer. Part IV",
            "adds multiaxial stress, in a pressurised tube. Part V adds cyclic loading, with",
            "a dwell in each cycle.",
        ),
        text(
            "**Why.** R5 assessments simplify this process. One follow-up factor represents",
            "a relaxing region, and a carburised layer is treated as a uniform material. For",
            "each simplification I asked two questions. Under exactly which conditions is it",
            "true? How large is the error when they are not met?",
        ),
        text(
            "**How it was done.** An AI model wrote the mathematics, and a program called",
            "Lean checked every step of each proof [@demoura2021]. Lean is a proof assistant:",
            "it accepts a proof only if every step follows from the ones before it. A result",
            "marked *proved in Lean* therefore follows from its stated assumptions, and you",
            "do not have to trust the AI model or me. Lean cannot tell whether the",
            "assumptions describe the steel. That is an engineering judgement, and it is",
            "where a specialist's view is most needed. I also compared each result with an",
            "independent numerical solution, and with published tests where there were any.",
            "The last section describes the method.",
        ),
        text(
            "**What I believe is new.** The eight results below are the ones I could not find",
            "in the literature available to me. That was about thirty public sources and",
            "three internal EDF Energy reports",
            "[@chevalier2014; @chevalier2014b; @chevalier2018]. I did not have R5",
            "or R6. Any of the eight may already be known, and I would be glad to be told so.",
            "Results 1, 2, 7 and 8 are proved for the model as stated. Result 3 is proved in one",
            "case and seen in numerical solutions in the others. Results 4, 5 and 6 each",
            "depend on a further assumption, which is named. None has been confirmed by",
            "experiment.",
        ),
        text(
            "**1. The creep damage of a relaxation dwell follows one curve, and the curve",
            "has one maximum** (Part I; proved in Lean). In a dwell of length $T$ the stress",
            "relaxes from $sigma_0$ to $sigma_T$ by Norton creep with follow-up factor $Z$,",
            "so that $dot(sigma) = -(E \\/ Z) A sigma^n$. Damage is by ductility exhaustion,",
            "with the ductility $epsilon_f = C dot(epsilon)_c^(n_1) sigma^(-m_1)$. Let",
            "$x = sigma_T \\/ sigma_0$ and $q = 1 + m_1 - n n_1$. The damage of the dwell is",
        ),
        tb.equation(
            'd_c = d_"ref" Phi(x), quad '
            "Phi(x) = ((x^(1-n) - 1)/(n - 1))^(-n_1) integral_x^1 s^(q-1) dif s",
            label="eq:curve",
        ),
        text(
            'The reference damage $d_"ref"$ is the follow-up strain $Z sigma_0 \\/ E$ divided',
            "by the ductility at the mean strain rate $Z sigma_0 \\/ (E T)$. It does not",
            "contain the creep coefficient $A$. For $n > 1$, $0 < n_1 < 1$ and $m_1 >= 0$,",
            "the damage rises to a single maximum as $A$ increases and then falls. The",
            "maximum is at the root $x^*$ of the first relation in @eq:peak. The second",
            "relation is then a bound on the damage for any creep coefficient.",
        ),
        tb.equation(
            "x^q (1 - x^(n-1)) = n_1 (n - 1) integral_x^1 s^(q-1) dif s, quad "
            'd_c <= Phi(x^*) thin d_"ref"',
            label="eq:peak",
        ),
        text(
            "The result assumes one Norton exponent and no primary creep. Primary creep",
            "accounts for most of the stress drop in the published relaxation tests, so the",
            "result cannot yet be compared with them.",
        ),
        text(
            "**2. While stress redistributes, the creep strain of each bar stays within a",
            "fixed distance of its steady-state line** (Part II; proved in Lean). Bars in",
            "parallel share a constant load and one total strain. Bar $i$ has modulus $E_i$",
            "and creep strain $c_i$. Its creep rate may be any function of stress that does",
            "not fall as the stress rises. In the steady state the stresses are $sigma_i^*$",
            "and the common creep rate is $dot(epsilon)^*$. Let",
            "$q_i = (sigma_i (0) - sigma_i^*) \\/ E_i$ be the elastic over-strain of bar $i$",
            'at the start, and let $q_"max"$ and $q_"min"$ be the largest and smallest of',
            "these. Then at every time $t$",
        ),
        tb.equation(
            'q_i - q_"max" <= c_i (t) - dot(epsilon)^* t <= q_i - q_"min", quad '
            'abs(sigma_i (t) - sigma_i^*) <= E_i (q_"max" - q_"min")',
            label="eq:bars",
        ),
        text(
            "This holds for any starting stresses and any number of bars, provided that a",
            "steady state exists. For the published tests on carburised specimens, with layer",
            "properties inferred from those tests, the creep strain of the layer stays within",
            f"\u2212{sig(-min(over), 1)} to +{sig(max(over), 1)} % strain of its steady-state",
            "line. It is a standard estimate that redistribution adds a creep strain of",
            "about an elastic strain [@webster1994]. @eq:bars is an exact bound of that kind",
            "for each bar. The classical energy theorems bound the deflection of a whole",
            "body [@boylespence1983], and they can be tighter. For two bars the result adds",
            "little.",
        ),
        text(
            "**3. A layer that hardens under load ends with less creep strain than the",
            "section, by at most an elastic strain** (Part III; proved in Lean for a layer",
            "that hardens all at once; seen in numerical solutions for gradual hardening). A",
            "test bar is divided into slices with one modulus $E$ and one total strain",
            "$epsilon$, under a mean stress $P$. The layer has area fraction $phi$. It starts",
            "at the stress $P$ and hardens under load until its creep strength is $rho$ times",
            "that of the bulk. Let $sigma_L$ be the stress in the layer and $c_L$ its creep",
            "strain. While $sigma_L$ lies between $P$ and its final steady-state value,",
        ),
        tb.equation(
            "0 <= epsilon (t) - epsilon (0) - c_L (t) = (sigma_L (t) - P) / E <= "
            "(P (rho - 1) (1 - phi)) / (E (1 + phi (rho - 1)))",
            label="eq:lag",
        ),
        text(
            "The equality in @eq:lag needs only the shared strain, so it holds while the creep",
            "law of",
            f"the layer changes. At 240 MPa the bound is {_span(lag)} % strain. A layer that",
            "was carburised before loading, as in the published tests [@hughes2019], can",
            "start above its steady-state stress and end with more creep strain than the",
            "section. The result gives the sign of this one difference between the two cases,",
            "and a bound on its size. A difference of about an elastic strain is what the",
            "standard estimate of result 2 suggests. What I did not find is the sign, and",
            "that the relation holds while the layer hardens. The result says nothing about",
            "the ductility of a layer formed under load.",
        ),
        text(
            "**4. Which creep law gives the most damage depends on what the ductility is a",
            "function of** (Part I; cases (a) and (b) are proved in Lean; case (c) and the",
            "last remark are derived by hand from Lean statements). Suppose that scatter from",
            "cast to cast changes the creep coefficient $A$ in the model of result 1 and",
            "leaves the ductility constants unchanged. This is a simplification, because",
            "creep rate and ductility do not scatter independently [@webster1994]. Then",
        ),
        tb.equation(
            "A (partial d_c)/(partial A) = T D(sigma_T) - n_1 d_c, quad "
            "D(sigma) = A^(1 - n_1) / C thin sigma^(n (1 - n_1) + m_1)",
            label="eq:law",
        ),
        text(
            "where $D$ is the damage rate. The first term on the right of @eq:law is there",
            "because a faster creep",
            "law takes the stress further along the same history in the time available. The",
            "second is there because a faster creep law raises a rate-dependent ductility.",
            "(a) If the ductility depends on strain rate ($0 < n_1 < 1$), the right side of",
            "@eq:law",
            "changes sign once, when $sigma_T = x^* sigma_0$. Neither the fastest nor the",
            "slowest law is then always the worst. (b) If the ductility depends on stress",
            "alone ($n_1 = 0$), the fastest law gives the most damage. (c) If the damage rate",
            "depends on stress alone ($n_1 = 1$), the slowest law does. Constant-load tests",
            "on one cast cannot tell the three cases apart. Case (a) is therefore a property",
            "of the ductility model assumed. It has not been shown for the steel.",
        ),
        text(
            "**5. A uniform layer gives the right creep rate, but too low a stress and",
            "damage rate at the surface** (Part III; the ratios are proved in Lean; the sizes",
            "are computed). A carburised layer is hardest at the surface. Replace it by a",
            "uniform layer with the same mean creep strength, so that both give the same",
            "steady creep rate. Let slice $i$ of the graded layer have creep strength",
            "$kappa_i$, and let $overline(kappa)$ be the mean. Creep follows Norton's law",
            "with one exponent, and the ductility is that of result 1. In the steady state,",
            "the stress and the damage rate in slice $i$, relative to the uniform layer",
            "(subscript $U$), are",
        ),
        tb.equation(
            "sigma_i^* / sigma_U^* = kappa_i / overline(kappa), quad "
            "dot(D)_i / dot(D)_U = (kappa_i / overline(kappa))^(m_1)",
            label="eq:layer",
        ),
        text(
            "The sizes need two assumptions. The first is that creep strength is",
            "proportional to hardness, for which there is no direct evidence. The surface",
            f"stress in the published layers is then {_span(surface_stress)} times that in",
            "the uniform layer. The second is a stress-dependent ductility fitted to a",
            f"different cast. The surface damage rate is then {_span(surface_damage)} times",
            "that in the uniform layer.",
        ),
        text(
            "**6. A carburised tube under internal pressure is predicted to reach a creep",
            "damage of one through its layer at a hoop creep strain of about",
            f"{_span(in_a_tube)} %** (Part IV; a prediction from the model; not tested). In",
            "steady creep, the hoop creep strain at the outer surface, $epsilon_theta (b)$,",
            "fixes the equivalent creep strain at every depth $x$, whatever the wall is made",
            "of. Here $b$ is the outer radius. This step is standard [@webster1994]. Suppose",
            "that the damage at depth $x$ reaches",
            "one when the equivalent creep strain there is $F d(x)$. Here $d(x)$ is the",
            "strain at which the same happens in a uniaxial test, and $F$ is a multiaxial",
            "ductility factor. Then",
        ),
        tb.equation("epsilon_theta (b) = sqrt(3) / 2 ((b - x) / b)^2 F d(x)", label="eq:tube"),
        text(
            "At a free surface with no axial creep, the stress ratios are",
            "$sigma_m \\/ overline(sigma) = 1 \\/ sqrt(3)$ and",
            "$sigma_1 \\/ overline(sigma) = 2 \\/ sqrt(3)$, however the creep strength varies",
            "through the wall (proved in Lean). The value of $F$ at the surface therefore",
            "depends only on which published factor is used, and the range quoted covers the",
            "factors evaluated. The constants advised for carburised material",
            "[@chevalier2018] give the lower end. The value of $d$ was read from the mean",
            "crack depths in one set of published tests [@eatonmckay2022]. That is not",
            "conservative, because the deepest cracks are deeper than the mean. I found no",
            "test on a pressurised carburised tube.",
        ),
        text(
            "**7. In a dwell, elastic follow-up acts on the whole section and not on the",
            "layer** (Part V; proved in Lean). A section is cut into slices that share one",
            "strain. Slice $i$ has modulus $E_i$ and stress $sigma_i$. The mean stress is",
            "$S$, the mean modulus $overline(E)$, and the section relaxes with follow-up",
            "factor $Z$. For any creep laws, the creep strain of slice $i$ in the dwell is",
        ),
        tb.equation(
            "epsilon^c_i (t) = (Z - 1) (S(0) - S(t)) / overline(E) + "
            "(sigma_i (0) - sigma_i (t)) / E_i",
            label="eq:slice",
        ),
        text(
            "The first term is the same for every slice. A layer that is loaded to a higher",
            "stress than the bulk therefore does not receive the follow-up strain of its own",
            "stress. It exceeds the mean creep strain of the section by at most its own",
            "elastic strain at the start of the dwell, $sigma_i (0) \\/ E_i$, whatever $Z$ is.",
        ),
        text(
            "**8. Under strain cycling, the dwells of a hard layer start at a lower stress",
            "each cycle. The highest start-of-dwell stress is in the material whose yield",
            "stress is half the elastic stress range, not in the hardest material** (Part V;",
            "proved in Lean for strain control and perfect plasticity; not tested). Each slice",
            "is elastic and perfectly plastic",
            "with a yield stress $sigma_y$. The strain is cycled through an elastic stress",
            "range $R$, with a tensile dwell. The cycle returns a slice to its yield stress",
            "only if $2 sigma_y <= R$. A harder slice does not yield again in tension, so",
            "the stress it loses in a dwell is not recovered. Its next dwell starts lower,",
            "and its start-of-dwell stress falls from cycle to cycle to",
        ),
        tb.equation("sigma_0^oo = max(0, min(sigma_y, R - sigma_y))", label="eq:start"),
        text(
            "For one material this is the simple estimate that R5 is reported to use",
            "[@bradfordnotes]. I did not find it applied slice by slice to a hard layer. A",
            "second proved result says what a start stress leads to. In a strain-controlled",
            "dwell, a slice that creeps $k$ times more slowly than the bulk has more creep",
            "strain than the bulk for every dwell length if its start stress is at least",
            "$k^(1 \\/ n)$ times the bulk's, and less if it is no higher. An internal report",
            "states this balance in words [@chevalier2014b]. Together the two results give",
            "the following for the proof stresses of one published cast [@eatonmckay2022].",
            "The surface of the layer has less creep strain per cycle than the bulk up to a",
            f"total strain range of {_percent(cyclic['surface_no_higher_than_bulk'])} %, and",
            f"more above {_percent(cyclic['surface_ahead_for_any_dwell'])} %. By @eq:start",
            "the start-of-dwell stress is highest in the slice with $sigma_y = R \\/ 2$. Below",
            f"a strain range of {_percent(cyclic['surface_yields_both_ways'])} % that slice",
            "lies under the surface. The yield stresses are those of first loading, and",
            "cyclic hardening would change these numbers.",
        ),
        text(
            "**Limits.** Results 1 to 7 are for a single dwell or a constant load. The",
            "concern with carburisation in assessment is cyclic loading [@hughes2019].",
            "Result 8 treats it only for strain control and perfect plasticity. Results 1, 4",
            "and 5 assume Norton's law with one exponent.",
            "The layers are those of laboratory specimens that were carburised before",
            "loading. Part III finds that cracking is insensitive to creep rate. That",
            "conflicts with the rate-dependent ductility assumed in results 1 and 4. A",
            f"computer checked the proofs ({EARLIER_STATEMENTS} statements in Part I and",
            f"{_statements_proved()} in Parts II to V). It did not check the assumptions,",
            "which need review by a specialist.",
        ),
        "**The papers.** Each paper gives its proofs in an appendix and in Lean.",
        bullets(
            *listed,
            f"The proofs and the code are at [{EARLIER_URL.removeprefix('https://')}]"
            f"({EARLIER_URL}) and [{url.removeprefix('https://')}]({url}).",
        ),
        "## The method",
        method.TOOL,
        tb.figure(method.method(), caption=method.CAPTION),
        method.TRUST,
    ]


def build() -> tb.Report:
    report = tb.Report(
        TITLE,
        subtitle=SUBTITLE,
        date=f"Note, {DATE}",
        brand=KIT,
        layout="paper",
        bibliography=HERE / "refs.bib",
        citation_style="ieee",
        section_numbers=False,
    )
    report.place(authors=AUTHORS, status=STATUS)
    report.add(*_body())
    report.add(tb.references())
    return report


if __name__ == "__main__":
    save(build(), HERE / "research-note.pdf", HERE / "pages", "note")
