module

public import Part7.Example.Body
public import Part7.Example.Shapes

/-!
# Every numbered statement, applied to a case with numbers

A statement whose conditions contradict each other would be true and say nothing. Here each
statement of the paper is applied to a case that is written out, so its conditions can all hold at
once. The conclusions are numbers, or closed functions of the time.

| Module | Cases |
|---|---|
| `TwoBars` | two bars side by side, one three times slower: two runs, damage and life (A, B, F) |
| `Mesh` | the same as a mesh of two elements in shear: one run and its gap (J, K, M, R) |
| `Metal` | the same with yield and hardening, a steady load, and a locked-in stress (P, Q, R4) |
| `Body` | the same as a body, with integrals in place of sums (N2 to N4, P8, P9, Q6 to Q8) |
| `Shapes` | matrices, a tube, a held bar, a layer and two blocks (C, D, E, G, H, I, L, N, O) |

Status: every statement here is **proved** (no `sorry`).
-/
