# Part VIII: A layer that grows under load

**Question.** Boiler steel in hot gas takes up carbon, and a hard layer forms on its face. In tests the layer is there
before the load. In service it forms *under* the load. How much creep damage does it take then, and which bounds
survive a metal whose stiffness, strength and ductility change while it creeps?

The paper is [`part-8-growing-layer.pdf`](part-8-growing-layer.pdf). This page is the short version.

**Model.** New stiffness that forms in a strained metal carries no stress at first. So the elastic law connects *rates*:

```math
S(t)\,\dot\sigma + \dot c + \dot m = \dot\varepsilon
```

$S(t)$ is the compliance, one over the modulus in a bar, which never rises. $c$ is the creep and plastic strain, which
never jumps, $m$ the thermal strain or swelling. The usual law of a finite element program is
$S(t)\,\sigma + c + m = \varepsilon$. There the stress jumps when the modulus grows, although nothing has moved.

If the metal hardens, its back stress $X$ follows the plastic strain $p$ in rates as well, with a hardening modulus
$H(t)$ that never falls:

```math
\dot X = H(t)\,\dot p
```

For a constant $H$ this is the law $X = H p$ of Part VII.

**It builds on** [Part I](../part-1-elastic-follow-up) (its comparison of two histories, in the proofs),
[Part III](../part-3-layer-damage) (a layer that hardens under load, with one constant modulus) and
[Part VII](../part-7-bounding-creep-data) (bounds for any body, with constant moduli).

## Key results

### 1. Growth of the stiffness costs nothing

Take two runs $\sigma$, $\hat\sigma$ of one body in which the stiffness grows alike, in any finite element model with
positive integration weights. Let $\mathcal W = \tfrac12\int x:S(t):x\,dV$ be the energy of their difference
$x = \hat\sigma - \sigma$. The growth of the stiffness never adds to it. Three things follow:

- Two histories of one part have the same loads, thermal strains and swelling and a creep law in which more stress never
  means less creep. Once their properties are the same, $\mathcal W$ never grows. This is about the energy of the whole
  body: the strains, the damage and the stresses at one place may still move apart.
- The bounds of Part VII on displacement and creep damage still hold while the modulus and the hardening grow and the
  yield stress, the creep rate and the ductility change in any way.
- One steady state bounds the damage for *every* course of the change, if the load, the thermal strains and the swelling
  are steady. Nobody needs to know how fast the layer forms. The bound is exact for a bar under a dead load that creeps
  by a power law.

**Evidence.** Proved in Lean (W1 to W9, W18 to W23). Computed for walls and a boiler tube.

### 2. A layer that forms under load never leads

A layer of the modulus $E_L$, which changes all at once over its depth, on metal of the modulus $E_B$, in a section that
stays straight under the steady stress $P$. If it forms after the load, its stress starts at $P$ and stays between $P$ and $s$, that of steady creep, and its
creep strain is at most that of the same section without a layer:

```math
c_L \le \varepsilon - \varepsilon_0 \le t\,f_B(P)
```

So the usual assessment, the creep strain of the plain metal over the least ductility of the layer, is safe for it. This
needs moduli that only grow, a metal whose creep rate $f_B$ depends on its stress alone and does not fall with it, and a
layer that creeps no faster than the metal does at the same stress. If it is open whether the layer creeps no faster
than the metal, the assessment with the fastest metal is safe. The limit $s$ also needs a layer that never creeps more
slowly than the finished layer, whose creep rate does not fall with stress. The creep strain of the face of a layer that
grows inwards with any profile is also at most that of the section without a layer, if at every stress no metal creeps
more slowly than the face or faster than the core, if the laws of these two do not fall with stress and that of the core
does not change, and if the modulus is the same everywhere and stays so.

**Evidence.** Proved in Lean (W10 to W13, W16, W24, W26).

### 3. What it costs if the layer was there before the load

Compare it with a layer as in result 2 that forms under the same load, on the same metal with a constant modulus, and with
the same share of the section. It strains at least as fast as the finished layer would, and its modulus never passes that
of the finished layer. Let the finished layer creep no faster than the metal beside it up to the stress $s$, and let its
creep rate not fall with stress. Then the layer that was there before never has less stress. Its extra creep strain is
at most a fixed value, however long the service and however the other layer forms. If the load stays elastic, this value
is

```math
s\left(\frac1{E_B} - \frac1{E_L}\right)
```

At first a thin layer that was there before creeps $(E_L/E_B)^n$ times as fast as one that forms at once after the load:
15 times for Type 316H steel at 550 °C.

In a test bar above the yield stress of the metal, the metal beside such a layer also flows again while the layer
relaxes. If the yield stress of the metal rises with its plastic strain, this adds at most the plastic strain that the
metal has still to do when the load has come. It can be the larger part.

**Evidence.** Proved in Lean (W14, W15, W25). The factor is computer algebra. The bars are computed in `paper/study.py`.

### 4. In numbers: 3.5 to 11 times less damage

Creep damage of a layer of 0.25 mm after 250 000 hours at 550 °C:

| Part | Layer before the load | Layer formed under load in 20 000 h | The same, usual finite element law |
|---|---|---|---|
| Flat wall of 3 mm, straight, 100 MPa | 0.0013 | 0.00013 | 0.0013 |
| Flat wall of 3 mm, straight, 120 MPa | 0.0095 | 0.0016 | 0.0095 |
| Flank of a boiler tube with a branch, 12.9 MPa inside | 0.0069 | 0.00085 | 0.0054 |

How long the layer takes to form hardly matters. The usual law of finite element programs hides the difference.

**Evidence.** Computed in `paper/study.py` and `paper/tube.py`. CalculiX shows the jump of the stress, and none if the
strain rate $-\dot S\,\sigma$ is added to the creep rate.

### 5. A test that can decide

When the load is taken off, a layer that formed under it is left in compression, and one that was there before is not. In
a section that stays straight and whose metal has not crept, the stress left is

```math
\sigma_{\text{left}} = -\frac{(1-\varphi)(E_L-E_B)}{\varphi E_L+(1-\varphi)E_B}\,P
```

with $\varphi$ the share of the area that the layer takes. No published test of this was found.

## Limits

- That new stiffness forms free of stress is an assumption. It has not been tested for a carburised layer.
- The back stress of a metal that hardens follows $\dot X = H(t)\,\dot p$. A program that sets $X = H(t)\,p$ is outside
  the theorems if $H$ changes, and the bounds can fail for it.
- Results 2 and 3 are proved for steady tension in a section that stays straight. The creep rate of the metal depends on
  its stress alone. For the tube these results are computed. They are for a layer that changes all at once over its depth.
  For one that grows inwards only the bound on the face is proved, and only with one modulus that stays the same. A layer
  that grows inwards while its modulus grows is computed and not proved.
- Swelling of the layer is left out of the numbers. It would press the layer and lower its tension.
- The data of the layer are few: its creep rate comes from one test.
- The bound for the tube is loose. For every creep rate in wide bands the damage of the layer that forms under load is
  at most 0.26, and the worst metal found has 0.016.
- The modulus and the hardening may only grow. Cracks, oxide and damage that softens the metal are not covered.

## In this folder

| Path | What it is |
|---|---|
| [`part-8-growing-layer.pdf`](part-8-growing-layer.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part8` |
| `numerics/` | The Python package `part8` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the study `study.py` with its `results.json`, the runs of the tube `tube.py` with `tube.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation and formula in the code (written, and the page generated from it) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
