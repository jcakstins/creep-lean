module

public import Part7.Comparison

/-!
# Life, competing mechanisms and tests

What two runs say about a component and about a test, once they bound the creep strain (`A2`,
`B1`, `D3`). A mechanism here is a creep strain at one point that reaches a limit, which is itself
known only within a band: ductility exhaustion, or a limit on distortion.

| Part | Content |
|---|---|
| F | life lies between two runs; which mechanism comes first; when a test rejects the band |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set

namespace Part7

/-- The creep strain `x` has reached the limit `L` by time `t`. -/
def ReachedBy (x : ℝ → ℝ) (L t : ℝ) : Prop := ∃ u ∈ Icc 0 t, L ≤ x u

section
variable {T t : ℝ} {x xLo xHi y yLo yHi : ℝ → ℝ} {L Lmin Lmax M Mmin Mmax : ℝ}

/-- **F1 (life lies between the two runs).** Let the creep strain at a point lie between those of
the slow and the fast run, and the limit between `Lmin` and `Lmax`. If the slow run has reached
the highest limit by time `t`, so has every material reached its own; and a material can have
reached its limit only if the fast run has reached the lowest. -/
theorem reachedBy_of_two_runs (hx : ∀ u ∈ Icc 0 T, x u ∈ Icc (xLo u) (xHi u))
    (hL : L ∈ Icc Lmin Lmax) (ht : t ≤ T) :
    (ReachedBy xLo Lmax t → ReachedBy x L t) ∧ (ReachedBy x L t → ReachedBy xHi Lmin t) :=
  ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, hL.2.trans (h.trans (hx u ⟨hu.1, hu.2.trans ht⟩).1)⟩,
    fun ⟨u, hu, h⟩ => ⟨u, hu, hL.1.trans (h.trans (hx u ⟨hu.1, hu.2.trans ht⟩).2)⟩⟩

/-- **F2 (which mechanism comes first).** Two mechanisms compete, one through the creep strain `x`
and one through `y`, at the same point or at different ones. If at some time the slow run has
reached the highest limit of the first, while the fast run has not reached the lowest limit of the
second, then the first comes first in every material of the band. Where no such time exists, the
band does not decide the order by this test. -/
theorem first_mechanism (hx : ∀ u ∈ Icc 0 T, x u ∈ Icc (xLo u) (xHi u))
    (hy : ∀ u ∈ Icc 0 T, y u ∈ Icc (yLo u) (yHi u)) (hL : L ∈ Icc Lmin Lmax)
    (hM : M ∈ Icc Mmin Mmax) (ht : t ≤ T) (h1 : ReachedBy xLo Lmax t)
    (h2 : ¬ ReachedBy yHi Mmin t) : ReachedBy x L t ∧ ¬ ReachedBy y M t :=
  ⟨(reachedBy_of_two_runs hx hL ht).1 h1, fun h => h2 ((reachedBy_of_two_runs hy hM ht).2 h)⟩

/-- **F3 (what a test can reject).** A creep strain measured outside the two runs, at any one
instant, cannot come from any material of the band in this structure under this load. One of the
assumptions is then wrong: the band, the geometry, the load, or small-strain creep as the
mechanism. No refitting of a law inside the band can repair it. -/
theorem not_in_band_of_measured {xm : ℝ} (ht : t ∈ Icc 0 T) (hm : xm < xLo t ∨ xHi t < xm) :
    ¬ ∃ x : ℝ → ℝ, (∀ u ∈ Icc 0 T, x u ∈ Icc (xLo u) (xHi u)) ∧ x t = xm := by
  rintro ⟨x, hx, rfl⟩
  rcases hm with h | h
  · exact absurd (hx t ht).1 (not_le.2 h)
  · exact absurd (hx t ht).2 (not_le.2 h)

end

end Part7
