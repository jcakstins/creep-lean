module

public import Mathlib

/-!
# Integrals over one triangle of a mesh

Every triangle of a mesh is the image of `simplex` under a linear map. The integrals over it follow
from integration along its two axes.

* `simplex`, `inside`, `green_fst`, `green_snd`: integration along one axis.
* `aff`, `triangle_work`: linear functions, and the work of a linear stress in one triangle.
* `share`, `corner`: the linear functions that are 1 at one corner.
* `integral_cubic`, `integral_shares`: integrals of polynomials of the third degree.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

/-! ## Integration along the axes -/

/-- The triangle with the corners `(0,0)`, `(1,0)`, `(0,1)`. Every triangle of a mesh is its image
under a linear map. -/
def simplex : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- Its inner points. -/
def inside : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1}

theorem mem_simplex {u v : ℝ} : (u, v) ∈ simplex ↔ 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 := Iff.rfl

theorem simplex_closed : IsClosed simplex :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem simplex_compact : IsCompact simplex := by
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset simplex_closed ?_
  rintro ⟨u, v⟩ h
  obtain ⟨h1, h2, h3⟩ := mem_simplex.1 h
  exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩

/-- A continuous function on the sides of the triangle is integrable along each of them. -/
theorem side_int {f : ℝ × ℝ → ℝ} (cf : ContinuousOn f simplex) :
    IntervalIntegrable (fun t => f (1 - t, t)) volume 0 1 ∧
      IntervalIntegrable (fun t => f (0, t)) volume 0 1 ∧
      IntervalIntegrable (fun t => f (t, 0)) volume 0 1 := by
  have side : ∀ s : ℝ → ℝ × ℝ, Continuous s → (∀ t ∈ Icc (0 : ℝ) 1, s t ∈ simplex) →
      IntervalIntegrable (fun t => f (s t)) volume 0 1 := fun s hs h => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact cf.comp hs.continuousOn h
  refine ⟨side _ (by fun_prop) fun t ht => ?_, side _ (by fun_prop) fun t ht => ?_,
    side _ (by fun_prop) fun t ht => ?_⟩
  all_goals
    have := ht.1
    have := ht.2
    exact mem_simplex.2 ⟨by linarith, by linarith, by linarith⟩

/-- Integration along the first axis. -/
theorem green_fst {f fu : ℝ × ℝ → ℝ} (cf : ContinuousOn f simplex)
    (hf : ∀ x ∈ inside, HasDerivAt (fun u => f (u, x.2)) (fu x) x.1)
    (hi : IntegrableOn fu simplex) :
    ∫ x in simplex, fu x = ∫ t in (0 : ℝ)..1, (f (1 - t, t) - f (0, t)) := by
  have hi' : Integrable (simplex.indicator fu) (volume.prod volume) :=
    (integrable_indicator_iff simplex_closed.measurableSet).2 hi
  rw [← integral_indicator simplex_closed.measurableSet, Measure.volume_eq_prod,
    integral_prod_symm _ hi', intervalIntegral.integral_of_le zero_le_one,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hi'.prod_left_ae, Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume (1 : ℝ)]
    with v iv v0 v1
  by_cases hv : v ∈ Ioc (0 : ℝ) 1
  · -- the line at the height `v` meets the triangle from `0` to `1 - v`
    have v2 : v < 1 := lt_of_le_of_ne hv.2 v1
    have e : (fun u => simplex.indicator fu (u, v))
        = (Icc 0 (1 - v)).indicator fun u => fu (u, v) := by
      funext u
      have : (u, v) ∈ simplex ↔ u ∈ Icc 0 (1 - v) := by
        rw [mem_simplex, mem_Icc, le_sub_iff_add_le]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hv.1.le, h.2⟩⟩
      simp only [indicator, this]
    rw [e] at iv
    rw [e, integral_indicator measurableSet_Icc, indicator_of_mem hv,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      (f := fun u => f (u, v)) ?_ (fun u hu => ?_) ?_
    · exact cf.comp (by fun_prop) fun u hu =>
        mem_simplex.2 ⟨hu.1, hv.1.le, by linarith [hu.2]⟩
    · exact hf (u, v) ⟨hu.1, hv.1, lt_sub_iff_add_lt.1 hu.2⟩
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact (integrable_indicator_iff measurableSet_Icc).1 iv
  · rw [indicator_of_notMem hv]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u =>
      indicator_of_notMem (fun h => hv ?_) _)
    obtain ⟨h1, h2, h3⟩ := mem_simplex.1 h
    exact ⟨lt_of_le_of_ne h2 (Ne.symm v0), by linarith⟩

theorem swap_simplex : Prod.swap ⁻¹' simplex = simplex := by
  ext ⟨u, v⟩
  rw [mem_preimage, Prod.swap_prod_mk, mem_simplex, mem_simplex, add_comm, and_left_comm]

theorem swap_measure :
    MeasurePreserving Prod.swap (volume.restrict simplex) (volume.restrict simplex) := by
  have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).restrict_preimage simplex_closed.measurableSet
  rwa [swap_simplex] at this

/-- Integration along the second axis. -/
theorem green_snd {f fv : ℝ × ℝ → ℝ} (cf : ContinuousOn f simplex)
    (hf : ∀ x ∈ inside, HasDerivAt (fun v => f (x.1, v)) (fv x) x.2)
    (hi : IntegrableOn fv simplex) :
    ∫ x in simplex, fv x = ∫ t in (0 : ℝ)..1, (f (1 - t, t) - f (t, 0)) := by
  have cs : ContinuousOn (f ∘ Prod.swap) simplex :=
    cf.comp continuous_swap.continuousOn fun x hx => by
      rwa [← swap_simplex] at hx
  have h := green_fst (f := f ∘ Prod.swap) (fu := fv ∘ Prod.swap) cs
    (fun x hx => hf x.swap ⟨hx.2.1, hx.1, (add_comm _ _).trans_lt hx.2.2⟩)
    (swap_measure.integrable_comp_of_integrable hi)
  have e : ∫ x in simplex, (fv ∘ Prod.swap) x = ∫ x in simplex, fv x :=
    swap_measure.integral_comp' (f := MeasurableEquiv.prodComm) fv
  rw [← e, h]
  obtain ⟨c1, -, c2⟩ := side_int cf
  have c3 := (side_int cs).1
  simp only [Function.comp, Prod.swap_prod_mk] at c3 ⊢
  rw [intervalIntegral.integral_sub c3 c2, intervalIntegral.integral_sub c1 c2]
  congr 1
  have := intervalIntegral.integral_comp_sub_left (fun t : ℝ => f (t, 1 - t)) (a := 0) (b := 1) 1
  simp only [sub_sub_cancel, sub_self, sub_zero] at this
  exact this.symm

/-! ## Linear functions -/

/-- The linear function with the values `c` at the three corners. -/
def aff (c : Fin 3 → ℝ) (x : ℝ × ℝ) : ℝ := (1 - x.1 - x.2) * c 0 + x.1 * c 1 + x.2 * c 2

theorem aff_cont (c : Fin 3 → ℝ) : Continuous (aff c) := by
  unfold aff
  fun_prop

/-- The derivative of a linear function along the first axis. -/
theorem aff_fst (c : Fin 3 → ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun u => aff c (u, x.2)) (c 1 - c 0) x.1 := by
  have := ((((hasDerivAt_id' x.1).const_sub 1).sub_const x.2).mul_const (c 0)).add
    ((hasDerivAt_id' x.1).mul_const (c 1)) |>.add_const (x.2 * c 2)
  exact this.congr_deriv (by ring)

/-- The derivative of a linear function along the second axis. -/
theorem aff_snd (c : Fin 3 → ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun v => aff c (x.1, v)) (c 2 - c 0) x.2 := by
  have := (((hasDerivAt_id' x.2).const_sub (1 - x.1)).mul_const (c 0)).add_const (x.1 * c 1)
    |>.add ((hasDerivAt_id' x.2).mul_const (c 2))
  exact this.congr_deriv (by ring)

/-- A linear function with positive values at the corners is positive in the whole triangle. -/
theorem Mesh.aff_pos {c : Fin 3 → ℝ} (hc : ∀ k, 0 < c k) {x : ℝ × ℝ} (hx : x ∈ simplex) :
    0 < aff c x := by
  obtain ⟨h1, h2, h3⟩ := hx
  have h0 : 0 ≤ 1 - x.1 - x.2 := by linarith
  set m := min (c 0) (min (c 1) (c 2))
  have m0 : 0 < m := by simp [m, hc]
  have l0 : m ≤ c 0 := by simp [m]
  have l1 : m ≤ c 1 := by simp [m]
  have l2 : m ≤ c 2 := by simp [m]
  calc 0 < m := m0
    _ = (1 - x.1 - x.2) * m + x.1 * m + x.2 * m := by ring
    _ ≤ aff c x := by
        unfold aff
        gcongr

/-- **Work in one triangle.** `W` is a velocity, `Wu` and `Wv` its derivatives, which may be
unbounded at a corner. `aff q` and `aff r` are a linear field. The integral over the triangle is the
sum of the integrals over its three sides. -/
theorem triangle_work {W Wu Wv : ℝ × ℝ → ℝ} (cW : ContinuousOn W simplex)
    (hu : ∀ x ∈ inside, HasDerivAt (fun u => W (u, x.2)) (Wu x) x.1)
    (hv : ∀ x ∈ inside, HasDerivAt (fun v => W (x.1, v)) (Wv x) x.2)
    (iu : IntegrableOn Wu simplex) (iv : IntegrableOn Wv simplex) (q r : Fin 3 → ℝ) :
    IntegrableOn
      (fun x => aff q x * Wu x + aff r x * Wv x + ((q 1 - q 0) + (r 2 - r 0)) * W x) simplex ∧
    ∫ x in simplex, (aff q x * Wu x + aff r x * Wv x + ((q 1 - q 0) + (r 2 - r 0)) * W x)
      = (∫ t in (0 : ℝ)..1, (aff q (1 - t, t) + aff r (1 - t, t)) * W (1 - t, t))
        + (∫ t in (0 : ℝ)..1, -aff q (0, 1 - t) * W (0, 1 - t))
        + ∫ t in (0 : ℝ)..1, -aff r (t, 0) * W (t, 0) := by
  have mul : ∀ (c : Fin 3 → ℝ) (g : ℝ × ℝ → ℝ), IntegrableOn g simplex →
      IntegrableOn (fun x => aff c x * g x) simplex := fun c g hg =>
    hg.continuousOn_mul (aff_cont c).continuousOn simplex_compact
  have iW : IntegrableOn W simplex := cW.integrableOn_compact simplex_compact
  have i1 : IntegrableOn (fun x => (q 1 - q 0) * W x + aff q x * Wu x) simplex :=
    (iW.const_mul _).add (mul q _ iu)
  have i2 : IntegrableOn (fun x => (r 2 - r 0) * W x + aff r x * Wv x) simplex :=
    (iW.const_mul _).add (mul r _ iv)
  have cont : ∀ c : Fin 3 → ℝ, ContinuousOn (fun x => aff c x * W x) simplex := fun c =>
    (aff_cont c).continuousOn.mul cW
  have h1 := green_fst (cont q) (fun x hx => (aff_fst q x).mul (hu x hx)) i1
  have h2 := green_snd (cont r) (fun x hx => (aff_snd r x).mul (hv x hx)) i2
  have e : (fun x => aff q x * Wu x + aff r x * Wv x + ((q 1 - q 0) + (r 2 - r 0)) * W x)
      = fun x => ((q 1 - q 0) * W x + aff q x * Wu x)
        + ((r 2 - r 0) * W x + aff r x * Wv x) := by
    funext x
    ring
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, h1, h2]
  obtain ⟨q0, q1, -⟩ := side_int (cont q)
  obtain ⟨r0, -, r2⟩ := side_int (cont r)
  rw [intervalIntegral.integral_sub q0 q1, intervalIntegral.integral_sub r0 r2]
  have f := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => -aff q (0, t) * W (0, t)) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at f
  rw [f]
  simp only [neg_mul, intervalIntegral.integral_neg, add_mul]
  rw [intervalIntegral.integral_add q0 r0]
  ring

/-! ## The shares of the corners -/

/-- The three linear functions that are 1 at one corner and 0 at the others. -/
def share (k : Fin 3) (x : ℝ × ℝ) : ℝ := ![1 - x.1 - x.2, x.1, x.2] k

/-- The corners. -/
def corner (k : Fin 3) : ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)] k

theorem share_nonneg (k : Fin 3) {x : ℝ × ℝ} (hx : x ∈ simplex) : 0 ≤ share k x := by
  obtain ⟨h1, h2, h3⟩ := hx
  fin_cases k <;> simp [share] <;> linarith

theorem share_sum (x : ℝ × ℝ) : ∑ k, share k x = 1 := by
  simp [share, Fin.sum_univ_three]
  ring

/-- A share is the linear function with the value 1 at its corner and 0 at the others. -/
theorem share_eq (k : Fin 3) : share k = aff (Pi.single k 1) := by
  funext x
  fin_cases k <;> simp [share, aff]

theorem share_cont (k : Fin 3) : Continuous (share k) := by
  rw [share_eq]
  exact aff_cont _

theorem aff_share (c : Fin 3 → ℝ) (x : ℝ × ℝ) : aff c x = ∑ k, share k x * c k := by
  simp [share, aff, Fin.sum_univ_three]

theorem corner_mem (k : Fin 3) : corner k ∈ simplex := by
  fin_cases k <;> simp [corner, simplex]

theorem aff_corner (c : Fin 3 → ℝ) (k : Fin 3) : aff c (corner k) = c k := by
  fin_cases k <;> simp [aff, corner]

/-! ## Integrals of polynomials -/

/-- The integral from 0 to 1 of a polynomial of the fourth degree. -/
theorem integral_poly (a b c d e : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4)
      = a + b / 2 + c / 3 + d / 4 + e / 5 := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => a * t + b / 2 * t ^ 2 + c / 3 * t ^ 3 + d / 4 * t ^ 4 + e / 5 * t ^ 5)
      (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) t := fun t _ => by
    have p := fun (m : ℕ) (k : ℝ) => (hasDerivAt_pow m t).const_mul k
    refine (((((((hasDerivAt_id' t).const_mul a).add (p 2 (b / 2))).add (p 3 (c / 3))).add
      (p 4 (d / 4))).add (p 5 (e / 5)))).congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The integral over the triangle of a polynomial of the third degree. -/
theorem integral_cubic (c0 cu cv cuu cuv cvv cuuu cuuv cuvv cvvv : ℝ) :
    ∫ x in simplex, (c0 + cu * x.1 + cv * x.2 + cuu * x.1 ^ 2 + cuv * x.1 * x.2 + cvv * x.2 ^ 2
      + cuuu * x.1 ^ 3 + cuuv * x.1 ^ 2 * x.2 + cuvv * x.1 * x.2 ^ 2 + cvvv * x.2 ^ 3)
      = c0 / 2 + (cu + cv) / 6 + (cuu + cvv) / 12 + cuv / 24 + (cuuu + cvvv) / 20
        + (cuuv + cuvv) / 60 := by
  have h := green_fst
    (f := fun x => c0 * x.1 + cu / 2 * x.1 ^ 2 + cv * x.1 * x.2 + cuu / 3 * x.1 ^ 3
      + cuv / 2 * x.1 ^ 2 * x.2 + cvv * x.1 * x.2 ^ 2 + cuuu / 4 * x.1 ^ 4
      + cuuv / 3 * x.1 ^ 3 * x.2 + cuvv / 2 * x.1 ^ 2 * x.2 ^ 2 + cvvv * x.1 * x.2 ^ 3)
    (fu := fun x => c0 + cu * x.1 + cv * x.2 + cuu * x.1 ^ 2 + cuv * x.1 * x.2 + cvv * x.2 ^ 2
      + cuuu * x.1 ^ 3 + cuuv * x.1 ^ 2 * x.2 + cuvv * x.1 * x.2 ^ 2 + cvvv * x.2 ^ 3)
    (Continuous.continuousOn (by fun_prop))
    (fun x _ => by
      have p := fun (m : ℕ) (k : ℝ) => (hasDerivAt_pow m x.1).const_mul k
      have one := fun k : ℝ => (hasDerivAt_id' x.1).const_mul k
      refine (((((((((one c0).add (p 2 (cu / 2))).add ((one cv).mul_const x.2)).add
        (p 3 (cuu / 3))).add ((p 2 (cuv / 2)).mul_const x.2)).add
        ((one cvv).mul_const (x.2 ^ 2))).add (p 4 (cuuu / 4))).add
        ((p 3 (cuuv / 3)).mul_const x.2)).add ((p 2 (cuvv / 2)).mul_const (x.2 ^ 2))).add
        ((one cvvv).mul_const (x.2 ^ 3)) |>.congr_deriv ?_
      norm_num
      ring)
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact simplex_compact)
  -- along the inclined side the difference is a polynomial of the fourth degree
  rw [h, intervalIntegral.integral_congr
    (g := fun t => (c0 + cu / 2 + cuu / 3 + cuuu / 4)
      + (-c0 - cu + cv - cuu + cuv / 2 - cuuu + cuuv / 3) * t
      + (cu / 2 - cv + cuu - cuv + cvv + 3 / 2 * cuuu - cuuv + cuvv / 2) * t ^ 2
      + (-cuu / 3 + cuv / 2 - cvv - cuuu + cuuv - cuvv + cvvv) * t ^ 3
      + (cuuu / 4 - cuuv / 3 + cuvv / 2 - cvvv) * t ^ 4)
    fun t _ => by
      simp only
      ring, integral_poly]
  ring

/-- The integral of a linear function is the mean of its corner values times the area `1 / 2`. -/
theorem integral_aff (c : Fin 3 → ℝ) : ∫ x in simplex, aff c x = (c 0 + c 1 + c 2) / 6 := by
  have h := integral_cubic (c 0) (c 1 - c 0) (c 2 - c 0) 0 0 0 0 0 0 0
  simp only [zero_mul, add_zero] at h
  rw [show aff c = fun x => c 0 + (c 1 - c 0) * x.1 + (c 2 - c 0) * x.2 from funext fun x => by
    unfold aff
    ring, h]
  ring

theorem integral_share (k : Fin 3) : ∫ x in simplex, share k x = 1 / 6 := by
  rw [share_eq, integral_aff]
  fin_cases k <;> simp

/-- The integral of the product of three of these functions. -/
theorem integral_shares (a b c : Fin 3) : ∫ x in simplex, share a x * share b x * share c x
    = ![![![6, 2, 2], ![2, 2, 1], ![2, 1, 2]], ![![2, 2, 1], ![2, 6, 2], ![1, 2, 2]],
        ![![2, 1, 2], ![1, 2, 2], ![2, 2, 6]]] a b c / 120 := by
  set α : Fin 3 → ℝ := ![1, 0, 0] with hα
  set β : Fin 3 → ℝ := ![-1, 1, 0] with hβ
  set γ : Fin 3 → ℝ := ![-1, 0, 1] with hγ
  have e : ∀ k, share k = fun x => α k + β k * x.1 + γ k * x.2 := fun k => by
    funext x
    fin_cases k <;> simp [share, α, β, γ]
    ring
  have h := integral_cubic (α a * α b * α c)
    (β a * α b * α c + α a * β b * α c + α a * α b * β c)
    (γ a * α b * α c + α a * γ b * α c + α a * α b * γ c)
    (β a * β b * α c + β a * α b * β c + α a * β b * β c)
    (β a * γ b * α c + β a * α b * γ c + α a * β b * γ c + γ a * β b * α c + γ a * α b * β c
      + α a * γ b * β c)
    (γ a * γ b * α c + γ a * α b * γ c + α a * γ b * γ c)
    (β a * β b * β c) (β a * β b * γ c + β a * γ b * β c + γ a * β b * β c)
    (β a * γ b * γ c + γ a * β b * γ c + γ a * γ b * β c) (γ a * γ b * γ c)
  rw [e, e, e, show (fun x : ℝ × ℝ => _) = _ from funext fun x => ?_, h]
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [α, β, γ]
  · ring

end CrackLifeNotes
