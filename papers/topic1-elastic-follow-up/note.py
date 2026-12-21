"""Typeset the short note: the results of the Topic 1 paper that were not found in the
literature, with the evidence for each, in a few pages.

    python note.py    # writes part-1-note.pdf, and pages/note-NN.png to look at, next to this file

Like the paper, the note types in no number: each comes from results.json or from the
Lean statement list, through sources.py.
"""

from __future__ import annotations

import math

import tabard as tb

import figures
import sources
import tables
from wording import bullets, sig, steps, text

TITLE = "The most damaging creep rate in a relaxation dwell"
SUBTITLE = "A short note on elastic follow-up and ductility exhaustion"
DATE = "21 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = (
    "Merry Christmas, Robert! I hope you and your family are well. I produced this “short” "
    "note with the help of AI. My PhD topic has been *creeping* up on me for years, and I "
    "wanted to see whether my AI engineering skills offer a “fun” way back to long-forgotten "
    "problems, before my enthusiasm relaxes."
)

# The Lean statements behind the four claims, as the statement list names them.
LEAN = ("F9", "F3", "F4", "F5", "F10", "F11", "F12", "E11")


def _body(loaded: sources.Sources) -> list:
    results = loaded.results
    curve = results["master_curve"]
    worst, peak = curve["worst_relaxation_ratio"], curve["peak"]
    variants = {row["constant"]: row for row in results["ductility_ranges"]["variants"]}
    published = variants["published curve"]
    rate_only = variants["cast BQ, rate only"]
    modified = variants["cast BQ, stress-modified"]
    shelved = variants["cast BQ, stress-modified, shelved"]
    base_scatter = results["creep_scatter"]["variants"]["primary creep restarted"]
    summary = curve["bound"]["summary"]
    bound_cases = sum(model["cases"] for model in summary.values())
    bound_above = sum(model["above_bound"] for model in summary.values())
    bound_closest = max(model["largest_damage_over_bound"] for model in summary.values())
    assert bound_above == 0, "the note says no case exceeded the bound"
    bound_rows = tables.bound_rows(
        results, model="full law, primary creep restarted", follow_up=3.0, dwell=1500.0
    )
    over_mean = [row["bound"] / row["mean_law_damage"] for row in bound_rows]
    growth = results["follow_up_scan"]["proportional_growth"]["primary_creep_restarted"]
    tests = results["relaxation_tests"]["rows"] + results["follow_up_tests"]["rows"]
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in tests)
    ratios = [row["measured_end_stress"] / row["start_stress"] for row in tests]
    search = curve["solver_search"]
    search_gap = max(abs(point["relaxation_ratio"] / worst - 1) for point in search)
    highest_full = max(p["damage_over_reference"] for p in curve["full_model_points"])
    proved = [loaded.statements[name] for name in LEAN]
    assert all(statement.proved for statement in proved), "the note says these are proved"
    url = loaded.repository.url
    replot = tables.replot_summary(results)
    cast = results["creep_fatigue_replot"]
    assert replot["recorded_above_bound"] == 0, "the note says every point is below the bound"
    held_rate, held_modified = results["constraint"]["cases"]
    held = [
        case["held_mean_stress"]["spindler_rate_dependent"]["critical"]
        for case in (held_rate, held_modified)
    ]
    constraint = [loaded.statements[name] for name in ("H1", "H2", "H3", "H4")]
    assert all(statement.proved for statement in constraint), "the note says these are proved"

    return [
        "## Why this note",
        text(
            "Some background first. Recently, AI models have begun to produce",
            "mathematics that is checked, step by step, by a proof assistant; the",
            "best-known case is the reported work on a Millennium Prize problem. That made",
            "me wonder whether the same could be done for the rules in R5 and R6. Those",
            "rules rest on arguments that a simplification is conservative, and such an",
            "argument is a mathematical statement: it can be written as a theorem and",
            "proved, and the proof shows exactly which assumptions it needs and where it",
            "stops holding.",
        ),
        text(
            "This note is a “quick” sense check of that approach on a deliberately simple",
            "problem, one relaxation dwell with elastic follow-up: formal proofs for what",
            "follows from the model, numerical solutions for the size of the effects and",
            "for what the proofs do not reach, and a comparison with published tests to",
            "show where experiments support it and where they are missing. Where I want to",
            "take the method is the more nuanced problem my PhD left open: non-homogeneous",
            "material, above all the carburised layer on Type 316H, including crack growth",
            "through it.",
        ),
        text(
            "The work was produced with Claude, an AI model made by Anthropic, under my",
            "direction. The AI wrote the mathematics, but it did not verify it. Every",
            "theorem is a formal proof checked by [Lean 4](https://lean-lang.org), a proof",
            "assistant that accepts a proof only if every step follows from what precedes it.",
            "The check is mechanical and anyone can rerun it, so I am confident that the",
            "reasoning is sound. What Lean cannot judge is the starting point: a proof is",
            "only as good as the definitions and assumptions it begins from, and whether",
            "those represent R5 faithfully is a matter of engineering judgement.",
        ),
        text(
            "That is where I would value your view. I have been away from the field for",
            "eight years, and the work was done without access to R5 and R6 themselves or",
            "to most of the journal literature: it rests on openly available sources and a",
            "few papers I had to hand. So I cannot yet say whether these results are already",
            "known or how much they matter in practice. This is only a note: I have a full",
            "manuscript with all the proofs and evidence, which I would gladly share.",
        ),
        "## What this note claims",
        text(
            "For one relaxation dwell with a constant follow-up factor $Z$, Norton creep and",
            "a ductility that rises with strain rate:",
        ),
        steps(
            """**One curve.** The damage of the dwell is a reference damage times a single
            function of the relaxation ratio $x = sigma_T \\/ sigma_0$. The reference damage
            needs no creep coefficient.""",
            """**The worst creep rate need not be the fastest.** As the creep coefficient
            varies, the damage has exactly one maximum. It is reached when the stress relaxes
            to a fixed fraction $x^*$ of its start value, and $x^*$ depends only on the
            exponents. Faster creep than that gives less damage. This depends on the
            ductility being a function of strain rate (see the condition below).""",
            """**A bound without a creep coefficient.** The peak of the curve bounds the
            damage of the dwell for every creep rate.""",
            """**Proportional growth.** The damage of a dwell grows at most in proportion to
            $Z$, for any creep law and any ductility law.""",
        ),
        text(
            "**Whether this is new.** None of the four was found in the sources read. The",
            "search could not cover R5, the R66 handbook, or one paper that is a likely",
            "place for such a result [@spindlerpayten2011], so they may be known.",
        ),
        "## The setting",
        text(
            "The stress relaxes by the usual equation with follow-up [@ainsworth2006], the",
            "creep law is Norton's, and the ductility is the stress-modified form between its",
            "shelves [@spindler2007]:",
        ),
        tb.equation(
            "dot(sigma) = -E/Z A sigma^n, quad "
            "d_c = integral_0^T dot(epsilon)_c / epsilon_f dif t, quad "
            "epsilon_f = C dot(epsilon)_c^(n_1) sigma^(-m_1)",
            label="eq:setting",
        ),
        text(
            "with $n > 1$, $0 < n_1 < 1$ and $m_1 >= 0$. Setting $m_1 = 0$ gives a ductility",
            "that depends on strain rate only.",
        ),
        "## The results",
        tb.equation(
            'd_c = d_"ref" Phi(x), quad '
            'd_"ref" = (Z sigma_0 \\/ E)/(epsilon_f (dot(epsilon)_"ref", sigma_0)), quad '
            'dot(epsilon)_"ref" = (Z sigma_0)/(E T)',
            label="eq:master",
        ),
        tb.equation(
            "Phi(x) = ((x^(1-n) - 1)/(n - 1))^(-n_1) integral_x^1 s^(q-1) dif s, quad "
            "q = 1 + m_1 - n n_1",
            label="eq:phi",
        ),
        text(
            "**Claim 1** is @eq:master with @eq:phi. The reference damage is the strain the",
            "follow-up can supply over the ductility at the average rate that would supply",
            "it; the creep coefficient enters only through $x$. For a constant ductility",
            "$Phi(x) = 1 - x$, the familiar lower-shelf estimate. Given an end-of-dwell",
            "stress, @eq:master gives the damage without a time integration.",
        ),
        tb.equation(
            "x^q (1 - x^(n-1)) = n_1 (n - 1) integral_x^1 s^(q-1) dif s",
            label="eq:root",
        ),
        tb.equation(
            'd_c <= kappa d_"ref", quad kappa = Phi(x^*)',
            label="eq:kappa",
        ),
        text(
            "**Claim 2.** @eq:root has exactly one solution $x^*$ in $(0, 1)$. The damage",
            "rises with the creep coefficient $A$ up to the value that relaxes the stress to",
            "$x^* sigma_0$ by the end of the dwell, and falls beyond it. So the fastest creep",
            "law of a scatter band is the worst case only if it leaves the end-of-dwell",
            "stress above $x^* sigma_0$. **Claim 3** is @eq:kappa, for every $A$. The reason:",
            "faster creep runs further along the stress history, which adds damage, but also",
            "raises the ductility at every instant, which removes the fraction $n_1$ of it;",
            "once the stress has relaxed far enough the second effect wins.",
        ),
        text(
            "**The condition on claims 2 and 3.** Which creep law is conservative depends on",
            "the ductility model. If the ductility depends on stress only, the fastest law is",
            "always the worst. If the damage rate depends on stress only, as in a",
            "time-fraction rule, the slowest is. Claim 2 lies between, for a ductility",
            "assigned to strain rate with the same constants for fast and slow casts. Under",
            "Norton creep the strain rate is a function of the stress, so tests on one cast",
            "cannot tell these models apart. Claim 2 is therefore a property of the",
            "rate-assigned model, not a finding about the steel.",
        ),
        text(
            "**Claim 4.** For any creep and ductility law, with constant $Z$ and no primary",
            "load, $d_c (Z_2) <= (Z_2 \\/ Z_1) d_c (Z_1)$ for $Z_1 <= Z_2$: a follow-up factor",
            "too large by a factor $r$ over-estimates the damage by at most $r$.",
        ),
        "## The evidence",
        text(
            f"**Machine-checked proofs.** Claims 1 to 4 are {len(proved)} Lean 4 statements,",
            "checked by its kernel with no gaps and only the standard axioms.",
        ),
        text(
            "**Numerical check.** @fig:master shows the curve for exponents fitted to public",
            f"Type 316H data at 550 °C. Solver results for {len(curve['norton_points'])}",
            "Norton dwells lie on it. A numerical search for the most damaging creep rate, in",
            f"{len(search)} cases, ended each time within {sig(search_gap * 1e6, 1)} parts in",
            "a million of $x^*$.",
        ),
        tb.figure(
            _curve_with_tests(results, ratios),
            caption=(
                "The master curve for n = 8.2, n₁ = 0.28 and m₁ = 0. Open circles: solver "
                "results for Norton creep, which the theorem covers. Grey points: the same "
                "dwells with primary creep and a shelved ductility, which it does not. Ticks "
                "at the top: measured relaxation ratios of the published tests."
            ),
            label="fig:master",
        ),
        text(
            "**How large the effect is.** @tbl:size gives $x^*$, $kappa$ and the largest",
            "damage in a creep-rate band of ×0.17 to ×6 over the damage with the fastest",
            "creep. With the public curve of the first row the effect is small at 1500 h",
            f"({sig(tables.largest_ratio(base_scatter, follow_up=1.0), 3)} at $Z = 1$ and",
            f"{sig(tables.largest_ratio(base_scatter, follow_up=3.0), 3)} at $Z = 3$),",
            "because much of the damage accumulates on the lower shelf. With the published",
            "stress-modified exponents of one cast [@spindler2006] the worst case sits at",
            f"$x^* = {sig(modified['worst_relaxation_ratio'], 2)}$, that is after very little",
            "relaxation, and with the shelves of that cast's other fit the fastest creep law",
            "under-estimates the damage by a factor of up to",
            f"{sig(shelved['largest_worst_over_fastest'], 2)}. The stress-modified fit as",
            "published has no shelves, and no size is quoted for it.",
        ),
        tb.table(
            [
                _row("Public 316H curve, rate only, with shelves", published),
                _row("Cast BQ, rate only, with shelves", rate_only),
                _row("Cast BQ, stress-modified, no shelves", modified, size=False),
                _row("Cast BQ, stress-modified, with shelves", shelved),
            ],
            caption=(
                "Worst-case relaxation ratio, peak of the master curve, and largest damage "
                "in the creep-rate band over the damage with the fastest creep (n = 8.2; "
                "full creep law with primary creep for the last column). The cell left "
                "empty belongs to the fit as published, which has no shelves."
            ),
            label="tbl:size",
        ),
        text(
            f"**The bound.** In {bound_cases} computed cases, with creep rates from 0.01 to",
            "1000 times the mean and primary creep included, none exceeded the bound",
            f"(closest {sig(bound_closest, 2)}). The price: it is {sig(min(over_mean), 2)} to",
            f"{sig(max(over_mean), 2)} times the mean-law damage at $Z = 3$ and 1500 h.",
        ),
        text(
            "**The relaxation model against tests.** With nothing fitted, the relaxation",
            f"equation and a public creep law reproduce {len(misses) - 1} of {len(misses)}",
            "published relaxation tests on Type 316H within",
            f"{math.ceil(misses[-2]):.0f} MPa in the end-of-dwell stress, including tests",
            "with measured follow-up factors up to 23 [@wang2016; @wang2018]. One low-stress",
            f"test is missed by {misses[-1]:.0f} MPa.",
        ),
        text(
            "**Existing tests, replotted.** From Table 1 of [@spindler2006] I recomputed the",
            f"published damage of {replot['tests']} creep-fatigue tests on cast BQ at 570 °C",
            f"within {sig(100 * replot['recompute_gap'], 1)} % (taking",
            f"$E = {cast['modulus'] / 1e3:.0f}$ GPa) and divided each test's damage per dwell",
            "by its reference damage (@fig:replot). The spread falls from a factor of",
            f"{sig(replot['spread_per_dwell'], 2)} to {sig(replot['spread_recorded'], 2)}, but",
            "that is not evidence for claim 1: the division cancels stress, $Z$ and modulus",
            "exactly, so it could not have failed. What the records show is their shape:",
            "close to logarithmic in time, which Norton creep matches only with an exponent",
            f"of {replot['implied'][0]:.0f} to {replot['implied'][1]:.0f}, against the cast's",
            f"{cast['creep_exponent']:g} from creep tests. At the same end stress the Norton",
            f"curve with the tabulated exponent gives {sig(1 / replot['over_paper'][1], 2)} to",
            f"{sig(1 / replot['over_paper'][0], 2)} times the calculated damage. All points",
            "lie below the bound (an observation; it is proved for Norton relaxation only).",
        ),
        tb.figure(
            _shorter(figures.creep_fatigue_replot(results)),
            caption=(
                f"The {replot['tests']} creep-fatigue tests of [@spindler2006], replotted. "
                "Filled: dwell damage calculated from each test's recorded relaxation. Open: "
                "dwell damage implied by the cycles to failure, for failure at a total "
                "damage of one."
            ),
            label="fig:replot",
        ),
        text(
            "**The experimental gap.** The filled points are calculated damage, with",
            "ductility constants fitted to these same tests, so they do not test the damage",
            "law. The damage a dwell really did can only be inferred from the cycles to",
            "failure (open circles), which scatter over a factor of",
            f"{sig(replot['spread_at_failure'], 2)}: existing data neither confirm nor refute",
            "a single curve or its maximum. Yet real dwells sit where the question matters:",
            f"all but {replot['above_worst']} of these tests, and all {len(tests)} relaxation",
            "tests marked in @fig:master, end below the stress-modified",
            f"$x^* = {sig(modified['worst_relaxation_ratio'], 2)}$, the side on which claim 2",
            "says slower creep does more damage. No test was found that varies the dwell",
            "length or $Z$ at one strain range and measures the damage per dwell.",
        ),
        "## Limits",
        bullets(
            """Claims 1 to 3 are proved for Norton creep without shelves. With primary creep
            and shelves they are numerical observations (the grey points in @fig:master,"""
            f" highest at {sig(highest_full, 2)} against the peak of {sig(peak, 2)}).",
            """Claim 4 needs a constant $Z$, no primary load and no hardening. With primary
            creep restarted at each dwell it failed in"""
            f" {growth['above_proportional']} of {growth['cases']} computed cases, by up to"
            f" {100 * (growth['largest_growth_over_proportional'] - 1):.0f} %.",
            """Claims 2 and 3 need the stress components to relax in proportion, as at a
            free surface. If a mean stress $sigma_h$ is held in place while the equivalent
            stress relaxes, and the multiaxial ductility falls as
            $exp(-lambda sigma_h \\/ sigma)$ [@spindler2004], the damage is unbounded in $A$,
            and from $lambda sigma_h \\/ sigma_0 >= 1 + m_1 - n_1$ the fastest creep is always
            the worst case"""
            f" ({len(constraint)} more Lean statements). Numerically the turning point of"
            f" claim 2 is gone from a held mean stress of {100 * held[0]:.0f} % of the start"
            " stress for the public curve, but only from"
            f" {100 * held[1]:.0f} % for the stress-modified exponents ($lambda = 3.94$)."
            " How much mean stress a component holds is a structural question.",
            """The model is one point in one dwell, not cycle-to-cycle behaviour, and
            assessment ductility constants are not public.""",
        ),
        "## Where this is meant to go (not checked against the literature)",
        text(
            "The target is non-homogeneous material: a carburised or clad wall, whose layers",
            "differ in creep rate, strength and ductility.",
        ),
        bullets(
            """**Cyclic loading of a two-layer wall:** closed-form shakedown and ratchet
            boundaries, and the damage per cycle in each layer.""",
            """**Crack growth through the layer.** A reference stress relaxing under secondary
            load obeys the same kind of equation, so a master curve and a worst creep rate
            are plausible.""",
            """**Which input is bounding.** With two materials there are more inputs, and a
            proof can map where each is not bounding, as in claim 2.""",
        ),
        "## The full work",
        text(
            f"Lean proofs and code: {url}." if url else "Lean proofs and code on request.",
        ),
        text(
            f"Full manuscript: {url}/blob/main/papers/topic1-elastic-follow-up/{sources.PAPER_PDF}."
            if url
            else "Full manuscript on request.",
            "It is Part I of a series; its appendices hold the proofs, the numerical study",
            "and the comparison with published tests.",
        ),
    ]


def _curve_with_tests(results: dict, ratios: list[float]):
    """The paper's master-curve figure, with the relaxation ratios that the published tests
    reached marked along the top: where real dwells sit, though none measured damage."""
    fig = _shorter(figures.master_curve(results))
    (ax,) = fig.axes
    ax.vlines(ratios, 0.955, 1.0, color=figures.INK, linewidth=0.9)
    ax.annotate(
        f"{len(ratios)} published tests (stress only)",
        xy=(1.0, 0.86),
        ha="right",
        va="center",
        color=figures.MUTED,
    )
    return fig


def _shorter(fig, height: float = 0.42):
    """The same figure at `height` times its width, to save space in the note."""
    width = fig.get_size_inches()[0]
    fig.set_size_inches(width, width * height)
    return fig


def _row(name: str, variant: dict, size: bool = True) -> dict:
    """One row of the size table. `size` is false for the fit without shelves, whose ratio
    is not limited by a lower shelf and is not quoted as a size."""
    return {
        "Exponents": name,
        "n₁": sig(variant["rate_exponent"], 2),
        "m₁": sig(variant["stress_exponent"], 2),
        "x*": sig(variant["worst_relaxation_ratio"], 2),
        "κ": sig(variant["peak"], 2),
        "Worst ÷ fastest": sig(variant["largest_worst_over_fastest"], 3) if size else "",
    }


def build() -> tb.Report:
    loaded = sources.load()
    report = tb.Report(
        TITLE,
        subtitle=SUBTITLE,
        date=f"Note, {DATE}",
        brand=sources.KIT,
        layout="paper",
        bibliography=sources.HERE / "refs.bib",
        citation_style="ieee",
        section_numbers=True,
    )
    report.place(authors=AUTHORS, status=STATUS)
    report.add(*_body(loaded))
    report.add(tb.references())
    return report


if __name__ == "__main__":
    pages = sources.HERE / "pages"
    for stale in pages.glob("note-*.png"):
        stale.unlink()
    problems = build().save(sources.HERE / sources.NOTE_PDF, pages / "note.png")
    if problems:
        raise SystemExit("the layout has problems:\n" + "\n".join(str(p) for p in problems))
    print(f"wrote {sources.HERE / sources.NOTE_PDF} and page images in {pages}")
