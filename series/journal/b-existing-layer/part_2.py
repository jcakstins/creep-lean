"""What the article takes from the technical paper on two materials in parallel: the bound on the
excess creep strain (Theorem 1) and the tests of carburised bars.

The bars whose bulk yields are new. They come from bar_runs.json, which bar_runs.py writes.
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
from paperkit import Context, sig

import figures as drawings

OWN = json.loads(Path(__file__).with_name("bar_runs.json").read_text("utf-8"))
DUCTILITY = 0.75  # %, the bounding creep ductility of the layer at 550 °C [@chevalier2018]
SHOWN = 12_000.0  # hours on the time axis of Figure 3(b)
# Equations that the article states in its own symbols or derives from the results it cites.
EQUATIONS = {
    "eq:bars": r"\sum_i \phi_i \sigma_i = P, \quad \frac{\sigma_i}{E_i} + c_i + e_i = \varepsilon,"
    r" \quad \dot{c}_i = f_i\left(\sigma_i\right), \quad c_i(0) = 0",
    "eq:homogeneous": r"D_h = \frac{c_0(t)}{\varepsilon_{fL}}, \quad D_L = "
    r"\frac{c_L(t)}{\varepsilon_{fL}}",
    "eq:ratios": r"\tau = \frac{\sigma_L(0)}{\sigma_B(0)}, \quad "
    r"\rho = \frac{\sigma_L^{\ast}}{\sigma_B^{\ast}}",
    "eq:onset": r"\tau = m\left(1 + \frac{E_B \varepsilon_p}{\sigma_B(0)}\right)",
    "eq:over": r"q_i = \frac{\sigma_i(0) - \sigma_i^{\ast}}{E_i}",
    "eq:many": r"q_i - q_{\max} \leq c_i(t) - \dot{\varepsilon}^{\ast} t \leq q_i - q_{\min}",
    "eq:excess": r"c_i(t) \leq c_0(t) + q_i - q_{\min}",
    "eq:vanish": r"c_0(t) \geq \frac{q_i - q_{\min}}"
    r"{1 - \dot{\varepsilon}^{\ast} / \dot{\varepsilon}_0}",
    "eq:allowance": r"q_L - q_{\min} = K\left(\sigma_L(0) - \sigma_L^{\ast}\right), \quad "
    r"K = \frac{1}{E_L} + \frac{\phi}{\left(1 - \phi\right) E_B}",
    "eq:yield": r"c_L(t) \leq c_0(t) + K\left(\sigma_L(0) - \sigma_{\min}\right) + "
    r"\varepsilon_p(P) - \varepsilon_p\left(\sigma_B(0)\right)",
    "eq:rate": r"K \frac{d\sigma_L}{dt} = f_B\left(\sigma_B\right) + a - f_L\left(\sigma_L\right)",
    "eq:integral": r"c_L(t) = \int_0^t f_B\left(\sigma_B\right) dt' + p(t) - p(0) + "
    r"K\left(\sigma_L(0) - \sigma_L(t)\right)",
}
BAR = "the bars of the tests whose bulk yields, computed by bar_runs.py"
NEW = dict.fromkeys(
    (
        "bar_layer",
        "bar_bulk",
        "bar_tau",
        "bar_shed",
        "bar_flow_low",
        "bar_flow_high",
        "bar_early",
        "bar_late",
        "bar_early_assessed",
        "reached_soft",
        "reached_assessed",
        "shed_most",
        "missed_soft",
        "missed_middle",
        "missed_hard",
        "missed_soft_share",
        "missed_bars",
        "missed_strong",
        "strain_low",
        "strain_high",
        "longer_low",
        "longer_high",
        "early_low",
        "early_high",
        "rate",
        "rho_hollow",
    ),
    BAR,
)


def reached(creep: list[float], hours: float) -> float:
    """The creep strain of a stored history in % at this time."""
    return float(np.interp(hours, OWN["bar"]["hours"], creep))


def numbers(paper: Context) -> dict[str, str]:
    tests = paper.results["published_tests"]
    ratio = paper.results["cases"]["modulus_ratio"]
    deep, shallow = tests["rows"][:5], tests["rows"][5]
    needed = [row["strength_ratio_needed"] for row in deep]
    reductions = [row["measured_reduction"] for row in deep]
    bar, bars = OWN["bar"], OWN["bars"]
    slopes = sorted({row["hardening"] for row in bars})
    most = [max(row["missed"] for row in bars if row["hardening"] == h) for h in slopes]
    drawn = [
        row
        for row in bars
        if (row["load"], row["share"], row["strength"])
        == (240.0, deep[0]["layer_share"], min(needed))
    ]
    flows = [row["flow"] for row in drawn]
    solid = [row["missed"] for row in bars if row["strength"] >= min(needed)]
    strong = [row["missed"] for row in bars if row["strength"] == max(needed)]
    strain = bar["strain after 100 h"]
    longer = bar["strength ratio for the strain without a layer after 100 h"]
    before = bar["strength ratio for the ductility at the assessed time"]
    assert max(longer + before) < max(needed), "no early failure for the highest ratio"
    rate = 3600 * tests["fitted_coefficient_per_second"] * 200 ** tests["fitted_exponent"]
    early = [reached(bar["creep"][f"{h:g}"], 1000.0) for h in slopes]
    return {
        "n": f"{tests['fitted_exponent']:.2f}",
        "modulus": f"{tests['modulus_as_received'] / 1e3:.0f}",
        "proof": f"{tests['proof_stress_as_received']:.0f}",
        "layer_proof": f"{tests['layer_proof_stress']:.0f}",
        "tau": f"{tests['proof_stress_ratio']:.2f}",
        "m": f"{ratio:.2f}",
        "deep": f"{100 * deep[0]['layer_share']:.1f}",
        "shallow": f"{100 * shallow['layer_share']:.1f}",
        "rho_hollow": f"{min(row['strength'] for row in bars):.2f}",
        "rho_low": f"{min(needed):.2f}",
        "rho_high": f"{max(needed):.2f}",
        "slower_low": sig(min(reductions), 2),
        "slower_high": sig(max(reductions), 2),
        "bar_layer": f"{bar['layer at the start']:.0f}",
        "bar_bulk": f"{bar['bulk at the start']:.0f}",
        "bar_tau": f"{bar['layer at the start'] / bar['bulk at the start']:.2f}",
        "bar_shed": sig(drawn[0]["shed"], 1),
        "bar_flow_low": sig(min(flows), 2),
        "bar_flow_high": sig(max(flows), 2),
        "bar_early": sig(max(early), 2),
        "bar_late": sig(min(early), 2),
        "bar_early_assessed": sig(reached(bar["without a layer"], 1000.0), 1),
        "reached_soft": sig(bar["ductility reached"][f"{slopes[0]:g}"], 2),
        "reached_assessed": f"{round(bar['ductility reached without a layer'], -3):,.0f}".replace(
            ",", "\u00a0"
        ),
        "shed_most": sig(max(row["shed"] for row in bars), 2),
        "missed_soft": sig(most[0], 2),
        "missed_middle": sig(most[1], 2),
        "missed_hard": sig(most[2], 2),
        "missed_soft_share": sig(most[0] / DUCTILITY, 2),
        "missed_bars": sig(max(solid), 2),
        "missed_strong": sig(max(strong), 1),
        "strain_low": sig(min(strain), 2),
        "strain_high": sig(max(strain), 2),
        "longer_low": sig(min(longer), 2),
        "longer_high": sig(max(longer), 2),
        "early_low": sig(min(before), 2),
        "early_high": sig(max(before), 2),
        "rate": f"{1e8 * rate:.2f}",
    }


CURVES = (  # the hardening in MPa, or none for a bulk that does not yield in the dwell
    ("2000", "$H$ = 2 GPa", dict(color=drawings.ACCENT, linestyle="-", marker="o")),
    ("5000", "$H$ = 5 GPa",
     dict(color=drawings.SECOND, linestyle="--", marker="s", markerfacecolor="white")),
    ("20000", "$H$ = 20 GPa", dict(color=drawings.CONTEXT, linestyle="-.", marker="^")),
    ("none", "no yielding in the dwell", dict(color=drawings.MUTED, linestyle="-")),
)  # fmt: skip


def bar_with_yielding():
    """A test bar loaded beyond the yield stress of the bulk: the stress of the layer, and its creep
    strain beside that of the bar without a layer."""
    bar = OWN["bar"]
    hours = np.array(bar["hours"])
    fig, (left, right) = drawings._figure(0.50, 1, 2)
    for place, (key, name, look) in enumerate(CURVES):
        look = look | {"linewidth": 1.5, "markersize": 4.5}
        even = np.searchsorted(hours, np.geomspace(20, 1.1e4, 6) * 1.15**place)
        left.semilogx(hours[1:], bar["stress"][key][1:], markevery=list(even - 1), **look)
        even = np.searchsorted(hours, np.linspace(1500, 10500, 5) + 350 * place)
        shown = hours <= SHOWN
        right.plot(hours[shown], np.array(bar["creep"][key])[shown], label=name,
                   markevery=list(even), **look)  # fmt: skip
    left.axhline(bar["layer in the steady state"], color=drawings.MUTED, linewidth=1.0,
                 linestyle=":")  # fmt: skip
    left.text(12, bar["layer in the steady state"] - 4, "steady state", color=drawings.MUTED,
              va="top")  # fmt: skip
    left.set_xlim(10, hours[-1])
    left.set_ylim(370, 525)
    left.set_xlabel("Time (h)")
    left.set_ylabel(r"Stress of the layer, $\sigma_L$ (MPa)")
    left.set_title("(a) Stress of the layer", loc="left")
    right.plot(hours[shown], np.array(bar["without a layer"])[shown], color=drawings.SECOND,
               linestyle=":", linewidth=1.9, label="homogeneous assessment")  # fmt: skip
    right.axhline(DUCTILITY, color=drawings.MUTED, linewidth=0.9, linestyle="-.")
    right.text(200, DUCTILITY + 0.02, "ductility of the layer", color=drawings.MUTED, va="bottom")
    right.set_xlim(0, SHOWN)
    right.set_ylim(0, 1.8)
    right.set_xticks([0, 4000, 8000, 12000])
    right.set_yticks([0, 0.25, 0.5, 0.75, 1.0])
    right.set_xlabel("Time (h)")
    right.set_ylabel("Creep strain (%)")
    right.set_title("(b) Creep strain", loc="left")
    right.legend(frameon=False, loc="upper left", handlelength=2.8)
    names = [key for key, _, _ in CURVES]
    rows = [("hours", *(f"layer_{name}" for name in names), "without_a_layer")]
    rows += [
        tuple(f"{value:.6g}" for value in row)
        for row in zip(
            hours, *(bar["creep"][k] for k in names), bar["without a layer"], strict=True
        )
    ]
    return fig, rows


def figures(paper: Context) -> dict[str, object]:
    return {"fig-3": bar_with_yielding()}
