module

public import CreepExponent.History

/-!
# Straight edge dislocations in an elastic crystal

Their elastic forces meet the condition of the balance. The velocity in proportion to the force
beyond a friction stress has `m = 1`, glide by thermal activation has `m = 0`.
-/

open MeasureTheory

@[expose] public noncomputable section

namespace CreepExponent

variable {E Ω ι κ : Type*} [MeasurableSpace Ω]

/-- The force that an edge dislocation at the origin exerts on one of the same sign at `r`, along
the glide plane and in the climb direction. The unit is `μ b² / (2π(1 - ν))` per length. It is 0 at
`r = 0`. -/
def push (r : ℝ × ℝ) : ℝ × ℝ :=
  (r.1 * (r.1 ^ 2 - r.2 ^ 2) / (r.1 ^ 2 + r.2 ^ 2) ^ 2,
    r.2 * (3 * r.1 ^ 2 + r.2 ^ 2) / (r.1 ^ 2 + r.2 ^ 2) ^ 2)

/-- At a distance `c` times as small the force is `c` times as high. -/
theorem push_smul {c : ℝ} (hc : 0 < c) (r : ℝ × ℝ) : push (c⁻¹ • r) = c • push r := by
  obtain ⟨x, y⟩ := r
  rcases eq_or_ne (x ^ 2 + y ^ 2) 0 with h | h
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [push, hx, hy]
  · have h' : (c⁻¹ * x) ^ 2 + (c⁻¹ * y) ^ 2 ≠ 0 := by
      rw [mul_pow, mul_pow, ← mul_add]; positivity
    simp only [push, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;>
    · rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
      field_simp

/-- On the opposite side the force is opposite. -/
theorem push_neg (r : ℝ × ℝ) : push (-r) = -push r := by
  simp only [push, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg, neg_sq, neg_mul, neg_div]

/-- The copies of the periodic cell, `N` in each direction. -/
def copies (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]

/-- The force on dislocation `i` from the applied stress and from all dislocations and their copies.
`b` is the Burgers vector, `B` is `μ b² / (2π(1 - ν))` and `sign` is `1` or `-1`. A dislocation does
not act on itself: `push 0 = 0`. The first part of the state of a dislocation is its place. -/
def force (b B : ℝ) (sign : ℕ → ℝ) (N : ℕ) (S : Setting ι κ) (s : State ((ℝ × ℝ) × F) Ω)
    (i : ℕ) : ℝ × ℝ :=
  (sign i * b * S.stress, 0) + (sign i * B) • ∑ j ∈ s.1, ∑ k ∈ copies N,
    sign j • push ((s.2.1 i).1 - (s.2.1 j).1 - S.cell • ((k.1 : ℝ), (k.2 : ℝ)))

omit [MeasurableSpace Ω] [MeasurableSpace F] in
/-- The elastic forces have no length of their own. -/
theorem force_zoom (b B : ℝ) (sign : ℕ → ℝ) (N : ℕ) {c : ℝ} (hc : 0 < c) (S : Setting ι κ)
    (s : State ((ℝ × ℝ) × F) Ω) (i : ℕ) :
    force b B sign N (S.zoom c) (shrink c s) i = c • force b B sign N S s i := by
  have h : ∀ j, ∀ k : ℤ × ℤ, ((shrink c s).2.1 i).1 - ((shrink c s).2.1 j).1
      - (S.zoom c).cell • ((k.1 : ℝ), (k.2 : ℝ))
      = c⁻¹ • ((s.2.1 i).1 - (s.2.1 j).1 - S.cell • ((k.1 : ℝ), (k.2 : ℝ))) := by
    intro j k
    simp only [shrink, Setting.zoom, smul_sub, smul_smul, Prod.smul_fst]
    congr 2; field_simp
  simp only [force, h, push_smul hc, smul_add, smul_comm _ c, ← Finset.smul_sum]
  congr 1
  simp only [Setting.zoom, Prod.smul_mk, smul_eq_mul, mul_zero]
  ring_nf

/-- A speed law. The velocity may depend on the setting, on the whole state and on the force. -/
abbrev Speed (F Ω ι κ : Type*) :=
  Setting ι κ → State ((ℝ × ℝ) × F) Ω → ℕ → ℝ × ℝ → (ℝ × ℝ) × F

/-- The speed goes with the power `m` of the force, if lengths and strengths change with it. -/
def Speed.Power (V : Speed F Ω ι κ) (m : ℝ) : Prop :=
  ∀ c > 0, ∀ S s i f, V (S.zoom c) (shrink c s) i (c • f) = c ^ m • V S s i f

/-- The dipole moment of the cell: the sum of sign times place along the glide planes. -/
def moment (sign : ℕ → ℝ) (s : State ((ℝ × ℝ) × F) Ω) : ℝ := ∑ i ∈ s.1, sign i * (s.2.1 i).1.1

omit [MeasurableSpace Ω] [MeasurableSpace F] in
/-- The moment of the smaller picture is `c` times as small. -/
theorem moment_shrink (sign : ℕ → ℝ) (c : ℝ) (s : State ((ℝ × ℝ) × F) Ω) :
    moment sign (shrink c s) = c⁻¹ * moment sign s := by
  simp only [moment, shrink, Prod.smul_fst, smul_eq_mul, mul_left_comm _ c⁻¹, ← Finset.mul_sum]

/-- Edge dislocations with the speed law `V` and with any events. The slip of an event is `b` times
the change of the dipole moment, with the cell added as often as `turns` says. This is needed
because the places here go on beyond the cell: two dislocations that vanish together can be some
cells apart, and one of them meets a copy of the other. Without it all slip would cancel out in
time. -/
def edges (b B : ℝ) (sign : ℕ → ℝ) (N : ℕ) (V : Speed F Ω ι κ)
    (event : Setting ι κ → State ((ℝ × ℝ) × F) Ω → State ((ℝ × ℝ) × F) Ω → Prop)
    (calm : Setting ι κ → State ((ℝ × ℝ) × F) Ω → Prop)
    (start : Setting ι κ → Measure (State ((ℝ × ℝ) × F) Ω))
    (turns : Setting ι κ → State ((ℝ × ℝ) × F) Ω → State ((ℝ × ℝ) × F) Ω → ℤ)
    (prob : ∀ S, IsProbabilityMeasure (start S)) : Law ((ℝ × ℝ) × F) Ω ι κ where
  velocity S s i := V S s i (force b B sign N S s i)
  event := event
  calm := calm
  start := start
  share i := (sign i * b) •
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) F)
  slip S x y := b * (moment sign y - moment sign x + turns S x y * S.cell)
  prob := prob

/-- **The conditions hold for elastic edge dislocations** whose speed goes with the power `m` of the
force, if the rules for events and start have no length and no stress beyond the list. -/
theorem edges_covariant {b B : ℝ} {sign : ℕ → ℝ} {N : ℕ} {V : Speed F Ω ι κ} {m : ℝ}
    (hV : V.Power m)
    {event : Setting ι κ → State ((ℝ × ℝ) × F) Ω → State ((ℝ × ℝ) × F) Ω → Prop}
    {calm : Setting ι κ → State ((ℝ × ℝ) × F) Ω → Prop}
    {start : Setting ι κ → Measure (State ((ℝ × ℝ) × F) Ω)}
    {turns : Setting ι κ → State ((ℝ × ℝ) × F) Ω → State ((ℝ × ℝ) × F) Ω → ℤ}
    {prob : ∀ S, IsProbabilityMeasure (start S)}
    (he : ∀ c > 0, ∀ S a b, event S a b → event (S.zoom c) (shrink c a) (shrink c b))
    (hq : ∀ c > 0, ∀ S s, calm S s → calm (S.zoom c) (shrink c s))
    (hs : ∀ c > 0, ∀ S, start (S.zoom c) = (start S).map (shrink c))
    (ht : ∀ c > 0, ∀ S x y, turns (S.zoom c) (shrink c x) (shrink c y) = turns S x y) :
    (edges b B sign N V event calm start turns prob).Covariant m :=
  ⟨fun c hc S s i => by simp only [edges, force_zoom b B sign N hc, hV c hc], he, hq, hs,
    fun c hc S x y => by
      simp only [edges, moment_shrink, ht c hc]
      rw [show (S.zoom c).cell = S.cell / c from rfl]
      ring⟩

/-- The speed law of the simulation. Glide starts at the friction stress `strength ()` and is then
proportional to the rest of the force. Climb is proportional to the force. The further coordinate is
the distance that the dislocation has glided. -/
def friction (b M C : ℝ) : Speed ℝ Ω ι Unit := fun S _ _ f =>
  ((M * (max (|f.1| - b * S.strength ()) 0 * (f.1 / |f.1|)), C * f.2),
    |M * (max (|f.1| - b * S.strength ()) 0 * (f.1 / |f.1|))|)

omit [MeasurableSpace Ω] in
/-- With friction in the list, `m` is one. -/
theorem friction_power (b M C : ℝ) : (friction b M C : Speed ℝ Ω ι Unit).Power 1 := by
  intro c hc S s i f
  have h1 : c * f.1 / |c * f.1| = f.1 / |f.1| := by
    rw [abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']
  have h2 : max (|c * f.1| - b * (c * S.strength ())) 0
      = c * max (|f.1| - b * S.strength ()) 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, abs_mul, abs_of_pos hc]
    congr 1 <;> ring
  have h3 : M * (max (|c * f.1| - b * (c * S.strength ())) 0 * (c * f.1 / |c * f.1|))
      = c * (M * (max (|f.1| - b * S.strength ()) 0 * (f.1 / |f.1|))) := by
    rw [h1, h2]
    ring
  have h4 : C * (c * f.2) = c * (C * f.2) := by ring
  have h5 : ∀ x, |c * x| = c * |x| := fun x => by rw [abs_mul, abs_of_pos hc]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simpa [friction, Setting.zoom] using h3
  · simpa [friction, Setting.zoom] using h4
  · simpa only [friction, Setting.zoom, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.rpow_one,
      h5] using (congrArg abs h3).trans (h5 _)

/-- Glide by thermal activation and climb by drag. Glide has a fixed speed `v` times the hyperbolic
sine of the stress over the strength `0`, which is `kT` divided by the activation volume. Climb has
the mobility `v / (b * strength 1)`, so the drag of climb is listed as a strength. The further
coordinate is the distance that the dislocation has glided. -/
def thermal (b v : ℝ) : Speed ℝ Ω ι (Fin 2) := fun S _ _ f =>
  ((v * Real.sinh (f.1 / (b * S.strength 0)), v * (f.2 / (b * S.strength 1))),
    |v * Real.sinh (f.1 / (b * S.strength 0))|)

omit [MeasurableSpace Ω] in
/-- With both strengths in the list, `m` is zero, not one. -/
theorem thermal_power (b v : ℝ) : (thermal b v : Speed ℝ Ω ι (Fin 2)).Power 0 := by
  intro c hc S s i f
  have h : ∀ x y, c * x / (b * (c * y)) = x / (b * y) := fun x y => by
    rw [show b * (c * y) = c * (b * y) by ring, mul_div_mul_left _ _ hc.ne']
  simp only [thermal, Setting.zoom, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h, Real.rpow_zero,
    one_smul]

/-- With a fixed mobility `C` of climb that is not listed, `m` is zero only if there is no climb. -/
theorem thermal_climb {b v C : ℝ} (h : Speed.Power (F := ℝ) (Ω := Unit) (ι := Unit) (κ := Unit)
    (fun S _ _ f => ((v * Real.sinh (f.1 / (b * S.strength ())), C * f.2), 0)) 0) : C = 0 := by
  have := h 2 two_pos ⟨0, 0, fun _ => 0, fun _ => 0⟩ (∅, fun _ => 0, ()) 0 (0, 1)
  simp [Setting.zoom] at this
  linarith

end CreepExponent
