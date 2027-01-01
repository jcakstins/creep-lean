module

public import CreepExponent.Zoom
public import CreepExponent.EdgeDislocation

/-!
# A wall of edge dislocations, in which everything is known

A wall of edge dislocations of one sign, one above the other, glides. The forces between them have
no component along the glide planes. The number of dislocations at the start is set by the stress,
by one fixed length and by one fixed strength. There are no events. The creep rate of this wall is
proved, so that the conditions of the theorems can hold together (`Wall.bulkRate`).
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace CreepExponent

namespace Wall

/-- The number of dislocations in the cell of the side `L`, at the stress `σ`, with the fixed length
`l` and the fixed strength `τ`: the whole part of `(σ L / a)² (σ l / a)^p (σ / τ)^q`. The constant
`a` is a stress times a length. -/
def count (a p q : ℝ) (S : Setting Unit Unit) : ℕ :=
  ⌊(S.stress * S.cell / a) ^ 2 * (S.stress * S.length () / a) ^ p *
    (S.stress / S.strength ()) ^ q⌋₊

/-- The wall after gliding the distance `d`. The dislocations stand one above the other at equal
distances. -/
def wall (a p q : ℝ) (S : Setting Unit Unit) (d : ℝ) : State ((ℝ × ℝ) × ℝ) Unit :=
  (Finset.range (count a p q S), fun k => ((d, k * (S.cell / count a p q S)), |d|), ())

/-- Glide in proportion to the force, with the mobility `M`, and no climb. -/
def glide (M : ℝ) : Speed ℝ Unit Unit Unit := fun _ _ _ f => ((M * f.1, 0), |M * f.1|)

/-- The law of the wall: each dislocation glides in proportion to the force on it, nothing appears
or vanishes, and the motion starts from the wall at the place 0. -/
def law (b B M a p q : ℝ) (N : ℕ) : Law ((ℝ × ℝ) × ℝ) Unit Unit Unit :=
  edges b B (fun _ => 1) N (glide M) (fun _ _ _ => False) (fun _ _ => True)
    (fun S => Measure.dirac (wall a p q S 0)) (fun _ _ _ => 0) fun _ => inferInstance

/-- At `c` times the stress, with lengths `c` times as short and a strength `c` times as high, the
cell has as many dislocations. -/
theorem count_zoom (a p q : ℝ) {c : ℝ} (hc : 0 < c) (S : Setting Unit Unit) :
    count a p q (S.zoom c) = count a p q S := by
  have h : ∀ y, c * S.stress * (y / c) = S.stress * y := fun y => by field_simp
  simp only [count, Setting.zoom, h, mul_div_mul_left _ _ hc.ne']

/-- The wall meets the condition of the balance with `m = 1`. -/
theorem covariant (b B M a p q : ℝ) (N : ℕ) : (law b B M a p q N).Covariant 1 := by
  refine edges_covariant (fun c hc S s i f => ?_) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun c hc S => ?_) fun _ _ _ _ _ => rfl
  · have h : M * (c * f.1) = c * (M * f.1) := by ring
    simp [glide, h, abs_mul c, abs_of_pos hc]
  · refine Eq.trans ?_ (Measure.map_dirac' (measurable_shrink c) _).symm
    refine congrArg Measure.dirac ?_
    simp only [wall, shrink, count_zoom a p q hc]
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    simp only [Setting.zoom, Prod.smul_mk, smul_eq_mul, mul_zero, abs_zero]
    ring_nf

/-- The forces of the dislocations on each other have the sum 0. -/
theorem inner_zero (A : Finset ℕ) (x : ℕ → ℝ × ℝ) (L : ℝ) (N : ℕ) :
    ∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ copies N, push (x i - x j - L • ((k.1 : ℝ), (k.2 : ℝ))) = 0 := by
  have h : ∀ i j, ∑ k ∈ copies N, push (x i - x j - L • ((k.1 : ℝ), (k.2 : ℝ)))
      = -∑ k ∈ copies N, push (x j - x i - L • ((k.1 : ℝ), (k.2 : ℝ))) := by
    intro i j
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ (by simp) (by simp) fun k _ => ?_
    · intro k hk
      simp only [copies, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg] at hk ⊢
      omega
    · intro k hk
      simp only [copies, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg] at hk ⊢
      omega
    · rw [← push_neg]
      congr 1
      ext <;> simp <;> ring
  set T := ∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ copies N, push (x i - x j - L • ((k.1 : ℝ), (k.2 : ℝ)))
    with hT
  have h2 : T = -T := by
    conv_lhs => rw [hT, Finset.sum_comm]
    rw [hT, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h j i
  exact self_eq_neg.1 h2

/-- The strain rate at any time depends only on the number of dislocations. -/
theorem rate_eq (b B M a p q : ℝ) (N : ℕ) (S : Setting Unit Unit)
    (x : ℝ → State ((ℝ × ℝ) × ℝ) Unit) (t : ℝ) :
    strainRate (law b B M a p q N) S x t
      = (x t).1.card * (M * b ^ 2 * S.stress) / S.cell ^ 2 := by
  have hs : ∀ v : (ℝ × ℝ) × ℝ, ((1 * b) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) v = b * v.1.1 := fun v => by simp
  have h := congrArg Prod.fst (inner_zero (x t).1 (fun i => ((x t).2.1 i).1) S.cell N)
  simp only [Prod.fst_sum, Prod.fst_zero] at h
  simp only [strainRate, law, edges, force, glide, hs]
  congr 1
  simp only [one_mul, one_smul, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.fst_sum, mul_add,
    Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The forces along the glide planes cancel in the wall. -/
theorem glide_zero (y L : ℝ) (N : ℕ) :
    ∑ k ∈ copies N, (push ((0, y) - L • ((k.1 : ℝ), (k.2 : ℝ)))).1 = 0 := by
  have h : ∑ k ∈ copies N, (push ((0, y) - L • ((k.1 : ℝ), (k.2 : ℝ)))).1
      = -∑ k ∈ copies N, (push ((0, y) - L • ((k.1 : ℝ), (k.2 : ℝ)))).1 := by
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => (-k.1, k.2)) (fun k => (-k.1, k.2)) ?_ ?_ (by simp) (by simp)
      fun k _ => ?_
    · intro k hk
      simp only [copies, Finset.mem_product, Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [copies, Finset.mem_product, Finset.mem_Icc] at hk ⊢
      omega
    · simp [push]
      ring
  exact self_eq_neg.1 h

/-- The wall that glides with the speed `M b σ` follows the law. -/
theorem exists_history (b B M a p q : ℝ) (N : ℕ) (S : Setting Unit Unit)
    (y : ℝ → State ((ℝ × ℝ) × ℝ) Unit) :
    IsHistory (law b B M a p q N) S ∅ y fun t => wall a p q S (M * (b * S.stress) * t) := by
  refine ⟨by simp, by simp, fun _ _ _ => trivial, fun t ht _ => ⟨by simp [wall], fun i _ => ?_⟩,
    fun t _ => ⟨by simp [wall], fun i _ => ?_⟩, by simp, fun T _ => ?_⟩
  · have hv : (law b B M a p q N).velocity S (wall a p q S (M * (b * S.stress) * t)) i
        = ((M * (b * S.stress), 0), |M * (b * S.stress)|) := by
      simp only [law, edges, glide, force, wall, one_mul, one_smul, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sum, Prod.mk_sub_mk, sub_self, glide_zero, Finset.sum_const_zero, smul_zero,
        add_zero]
    have h1 : HasDerivAt (fun s : ℝ => M * (b * S.stress) * s) (M * (b * S.stress)) t := by
      simpa using (hasDerivAt_id t).const_mul (M * (b * S.stress))
    have h2 : HasDerivAt (fun s : ℝ => |M * (b * S.stress) * s|) |M * (b * S.stress)| t := by
      have h3 : HasDerivAt (fun s : ℝ => |M * (b * S.stress)| * s) |M * (b * S.stress)| t := by
        simpa using (hasDerivAt_id t).const_mul |M * (b * S.stress)|
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [abs_mul _ s, abs_of_pos hs]
    rw [hv]
    exact (h1.prodMk (hasDerivAt_const t _)).prodMk h2
  · have cont : Continuous fun s : ℝ => (((M * (b * S.stress) * s,
        i * (S.cell / count a p q S)), |M * (b * S.stress) * s|) : (ℝ × ℝ) × ℝ) := by fun_prop
    exact cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · generalize hx : (fun t : ℝ => wall a p q S (M * (b * S.stress) * t)) = x
    have h : strainRate (law b B M a p q N) S x = fun _ =>
        (Finset.range (count a p q S)).card * (M * b ^ 2 * S.stress) / S.cell ^ 2 := by
      funext t; rw [rate_eq, ← hx]; rfl
    rw [h]; exact intervalIntegrable_const

/-- The creep rate of a cell. A whole number of dislocations stands in it. -/
theorem creepRate (b B M a p q : ℝ) (N : ℕ) (S : Setting Unit Unit) :
    CreepRate (law b B M a p q N) S
      (count a p q S * (M * b ^ 2 * S.stress) / S.cell ^ 2) := by
  have : (law b B M a p q N).start S = Measure.dirac (wall a p q S 0) := rfl
  rw [CreepRate, this, ae_dirac_eq, eventually_pure]
  refine ⟨⟨∅, fun _ => wall a p q S 0, _, exists_history b B M a p q N S _, by simp⟩,
    fun J y x hx h0 => ?_⟩
  have hJ : J = ∅ := eq_empty_of_forall_notMem fun t ht => (hx.jump t ht).1
  subst hJ
  let _ : TopologicalSpace (Finset ℕ) := ⊥
  have _ : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  have hcont : ContinuousOn (fun t => (x t).1) (Ici 0) := by
    intro t ht
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    rcases (mem_Ici.1 ht).eq_or_lt with h | h
    · subst h
      rw [← insert_Ioi, nhdsWithin_insert, eventually_sup, eventually_pure]
      exact ⟨rfl, (hx.right 0 le_rfl).1.mono fun _ h => h.1⟩
    · exact nhdsWithin_le_nhds ((hx.motion t h (by simp)).1.mono fun _ h => h.1)
  have hcard : ∀ t, 0 ≤ t → (x t).1.card = count a p q S := by
    intro t ht
    have : (x t).1 = (x 0).1 := isPreconnected_Ici.constant hcont ht self_mem_Ici
    rw [this, h0]; simp [wall]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : strain (law b B M a p q N) S ∅ y x t
      = ∫ _ in (0 : ℝ)..t, count a p q S * (M * b ^ 2 * S.stress) / S.cell ^ 2 := by
    rw [strain, empty_inter, finsum_mem_empty, add_zero]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.le] at hs
    simp only [rate_eq, hcard s hs.1]
  rw [this, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- The creep rate of the wall: stress exponent `3 + p + q`, exponent of the length `p`, exponent of
the strength `-q`. -/
theorem bulkRate {b B M a p q σ : ℝ} (N : ℕ) {l τ : Unit → ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hl : 0 < l ()) (hτ : 0 < τ ()) : BulkRate (law b B M a p q N) σ l τ
      (M * b ^ 2 / a ^ 2 * σ ^ 3 * (σ * l () / a) ^ p * (σ / τ ()) ^ q) := by
  refine ⟨_, Eventually.of_forall fun L => creepRate b B M a p q N ⟨σ, L, l, τ⟩, ?_⟩
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ)
    (a := (σ / a) ^ 2 * (σ * l () / a) ^ p * (σ / τ ()) ^ q) (by positivity)).comp
      (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have h2 := h1.mul_const (M * b ^ 2 * σ)
  convert h2 using 2 with L
  · simp only [count, Function.comp]
    rw [show (σ * L / a) ^ 2 * (σ * l () / a) ^ p * (σ / τ ()) ^ q
      = (σ / a) ^ 2 * (σ * l () / a) ^ p * (σ / τ ()) ^ q * L ^ 2 by ring]
    ring
  · ring

end Wall

end CreepExponent
