module

public import Part7.Example.TwoBars
public import Part7.Section
public import Part7.Tube
public import Part7.HeldBar
public import Part7.Layer
public import Part7.WeakForm

/-!
# Matrices, a tube, a held bar, a wall with a layer, and two blocks

The statements about one kind of structure (C, D, E, G, H, I, L, O) and about equilibrium in its
weak form (N1, N5, N6), applied to cases in closed form.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Module
open scoped InnerProductSpace ENNReal

namespace Part7.Example

/-! ## Matrices: bars, a finite element model and a section (C, D, E, I) -/

/-- The strain of two bars that one displacement stretches. -/
def bars₂Strain : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ => 1

theorem bars₂_held (u : Fin 1 → ℝ) (h : bars₂Strain.mulVec u = 0) : u = 0 := by
  have h1 := congrFun h 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, bars₂Strain, one_mul] at h1
  exact funext (Fin.forall_fin_one.2 h1)

theorem bars₂_stiffness :
    stiffnessMatrix (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1 / 2) bars₂Strain = 1 := by
  ext a b
  rw [stiffnessMatrix, Matrix.mul_apply, Subsingleton.elim a b, Matrix.one_apply_eq]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, bars₂Strain, Fin.sum_univ_two]
  norm_num

theorem bars₂_redistribution (i j : Fin 2) :
    redistribution (fun _ => 1) (fun _ => 1 / 2) bars₂Strain i j = 1 / 2 := by
  rw [redistribution, bars₂_stiffness, inv_one, Matrix.mul_one, Matrix.mul_diagonal,
    Matrix.mul_apply]
  simp [bars₂Strain]

/-- The conditions of `I1` and `I3` hold for the two bars as a finite element model. The stress of
the first bar is the elastic stress 1, less half of the creep strain that it leads by. -/
theorem stress_of_model {t : ℝ} (ht : 0 ≤ t) : stress₂ 1 (1 / 2) 0 t =
    1 - (creep₂ 1 (1 / 2) 0 t - creep₂ 1 (1 / 2) 1 t) / 2 := by
  have h : IsFiniteElement (fun _ => 1) (fun _ => 1 / 2) bars₂Strain (fun _ _ => 1)
      (fun _ _ => 0) t (fun _ => strain₂ 1 (1 / 2)) (stress₂ 1 (1 / 2)) (creep₂ 1 (1 / 2)) :=
    ⟨fun _ t _ => by
      have h1 := balance₂ 1 (1 / 2) t
      simp only [Fin.sum_univ_two, bars₂Strain]
      linarith, fun i t _ => by
      have h1 := fit₂ 1 (1 / 2) i t
      simp only [Fin.sum_univ_one, bars₂Strain]
      linarith⟩
  have hE : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ => one_pos
  have hφ : ∀ _ : Fin 2, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have h1 := (finiteElement_redistribution hE hφ (isUnit_stiffnessMatrix hE hφ bars₂_held) h).2 0 t
    ⟨ht, le_rfl⟩
  have h2 : modelElasticStress (fun _ : Fin 2 => 1) (fun _ => 1 / 2) bars₂Strain (fun _ _ => 1)
      (fun _ _ => 0) 0 t = 1 := by
    rw [modelElasticStress, bars₂_stiffness, inv_one, Matrix.mul_one]
    simp [Matrix.mulVec, dotProduct, bars₂Strain]
  rw [h1, stress, h2]
  simp only [couplingOf, bars₂_redistribution, Fin.sum_univ_two]
  norm_num
  ring

/-- The conditions of `I2` hold: two runs bound every material in the two bars. -/
theorem two_runs_of_model : TwoRunsBound
    (couplingOf (fun _ : Fin 2 => 1) fun _ _ => 1 / 2) fun _ => 1 := by
  have hE : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ => one_pos
  have hφ : ∀ _ : Fin 2, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have h1 := (finiteElement_twoRunsBound_iff (s := fun _ => 1) hE hφ
    (isUnit_stiffnessMatrix hE hφ bars₂_held) fun _ => Or.inl rfl).2 fun i j _ => by
      rw [bars₂_redistribution]
      norm_num
  rwa [show redistribution (fun _ => 1) (fun _ => 1 / 2) bars₂Strain = fun _ _ => 1 / 2 from
    funext fun i => funext fun j => bars₂_redistribution i j] at h1

/-- The conditions of `E1` and `D4` hold, and with them those of `D1` to `D3` and `C1`. Three equal
fibres at the depths -1, 0 and 1 cannot be split into structures with one displacement each. -/
theorem fibres_do_not_split : ¬ ∃ (g : Fin 3 → Set (Fin 3)) (b : Fin 3 → ℝ), ∀ i j,
    (g i = g j → sectionMatrix (fun _ => 1) ![-1, 0, 1] i j = b i * (1 * b j)) ∧
      (g i ≠ g j → sectionMatrix (fun _ => 1) ![-1, 0, 1] i j = 0) := by
  have hy : ∑ i : Fin 3, (1 : ℝ) * ![-1, 0, 1] i = 0 := by
    norm_num [Fin.sum_univ_three]
  have hR := section_isRedistribution (W := fun _ => 1) (fun _ => one_pos) hy
    ⟨0, by norm_num⟩
  rw [← exists_twoRunsBound_iff_splits (E := fun _ => 1) (fun _ => one_pos) hR]
  rintro ⟨s, hs, h⟩
  exact section_not_twoRunsBound (fun _ => one_pos) (fun _ => one_pos) hy hs (i := 0) (j := 1)
    (k := 2) (by norm_num) (by norm_num) (by norm_num) h

/-! ## A tube under a rising pressure (G, H)

The bore is 1, the outside radius 2 and the pressure `3 (1 + t) / 8`. The hoop stress less the
radial stress is `(1 + t) / r ^ 2`. Creep at any rate that falls with the square of the radius does
not change this. -/

theorem tube {C : ℝ → ℝ} (T : ℝ) : IsTube 1 2 (3 / 4) (fun t => 3 / 8 * (1 + t)) T
    (fun r t => (1 + t + C t) / r) (fun r t => (1 + t) * (1 / 8 - 1 / (2 * r ^ 2)))
    (fun r t => (1 + t) * (1 / 8 + 1 / (2 * r ^ 2))) fun r t => C t / r ^ 2 where
  incompressible t _ r hr := by
    have h1 : r ≠ 0 := by linarith [hr.1]
    refine (((hasDerivAt_inv h1).const_mul (1 + t + C t)).congr_deriv ?_).hasDerivWithinAt
    field_simp
  equil t _ r hr := by
    have h1 : r ≠ 0 := by linarith [hr.1]
    have h2 := (((hasDerivAt_pow 2 r).const_mul 2).inv (by positivity)).const_sub (1 / 8)
    simp only [← one_div] at h2
    refine ((h2.const_mul (1 + t)).congr_deriv ?_).hasDerivWithinAt
    simp
    field_simp
    ring
  inner t _ := by ring
  outer t _ := by ring
  hoop t _ r hr := by
    have h1 : r ≠ 0 := by linarith [hr.1]
    field_simp
    ring
  integrable t _ := by
    refine ContinuousOn.intervalIntegrable_of_Icc one_le_two ?_
    have h1 : ∀ r ∈ Icc (1 : ℝ) 2, r ≠ 0 := fun r hr => by linarith [hr.1]
    have h2 : ∀ r ∈ Icc (1 : ℝ) 2, 2 * r ^ 2 ≠ 0 := fun r hr =>
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (h1 r hr))
    fun_prop (disch := assumption)

/-- The conditions of `H1`, `H2` and `H7` hold. At the time 1 the hoop strain outside is a quarter
of that at the bore, the pressure is 3/4, and the axial force is `3 π / 4`. -/
theorem tube_numbers : ∫ r in (1 : ℝ)..2, ((1 + 1) * (1 / 8 + 1 / (2 * r ^ 2)) -
      (1 + 1) * (1 / 8 - 1 / (2 * r ^ 2))) / r = 3 / 4 ∧
    ∫ r in (1 : ℝ)..2, ((1 + 1) * (1 / 8 - 1 / (2 * r ^ 2)) +
      (1 + 1) * (1 / 8 + 1 / (2 * r ^ 2))) / 2 * (2 * Real.pi * r) = 3 * Real.pi / 4 ∧
    (1 + 1 + 5 : ℝ) / 2 / 2 = (1 + 1 + 5) / 1 / 1 * (1 / 2) ^ 2 := by
  have h := tube (C := fun _ => 5) 1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨(h.pressure_eq one_le_two h1).trans (by norm_num),
    (h.axial_force one_pos one_le_two h1).trans (by ring),
    h.hoopStrain_eq one_pos h1 ⟨one_le_two, le_rfl⟩⟩

/-- The creep strain at the bore of a tube whose creep rate at the stress `s` is `s` at the most and
`s / 3` at the least, and that of the two runs. -/
theorem tube_history {C C' : ℝ → ℝ} (hC : ∀ t, HasDerivAt C (C' t) t) (T : ℝ) :
    IsHistory T (fun (x : Icc (1 : ℝ) 2) t => C t / (x : ℝ) ^ 2) fun x t => C' t / (x : ℝ) ^ 2 :=
  ⟨fun _ t _ => ((hC t).div_const _).continuousAt.continuousWithinAt,
    fun _ t _ => ((hC t).div_const _).hasDerivWithinAt⟩

/-- The conditions of `H5` hold, and with them those of `G1` and `G2`. The metal creeps at the rate
`(1 / 2 + t) / r ^ 2`, which starts at half of the stress and then grows faster than the stress. -/
theorem tube_two_runs {t : ℝ} (ht : 0 ≤ t) :
    (t + t ^ 2) / 2 ∈ Icc ((t + t ^ 2 / 2) / 3) (t + t ^ 2 / 2) := by
  have hC : ∀ t, HasDerivAt (fun t : ℝ => (t + t ^ 2) / 2) (1 / 2 + t) t := fun t =>
    (((hasDerivAt_id' t).add ((hasDerivAt_id' t).pow 2)).div_const 2).congr_deriv (by
      simp
      ring)
  have hL : ∀ t, HasDerivAt (fun t : ℝ => (t + t ^ 2 / 2) / 3) ((1 + t) / 3) t := fun t =>
    (((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const 2)).div_const 3).congr_deriv (by
      simp)
  have hH : ∀ t, HasDerivAt (fun t : ℝ => t + t ^ 2 / 2) (1 + t) t := fun t =>
    ((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv (by simp)
  have hS : ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ, (1 + t) * (1 / 8 + 1 / (2 * x ^ 2)) -
      (1 + t) * (1 / 8 - 1 / (2 * x ^ 2)) = (1 + t) / x ^ 2 := fun x hx t => by
    have : x ≠ 0 := by linarith
    field_simp
    ring
  have h := tube_mem_two_runs (M := 1 + t) (r := fun x t => (1 / 2 + t) / x ^ 2)
    (rLo := fun x t => (1 + t) / 3 / x ^ 2) (rHi := fun x t => (1 + t) / x ^ 2)
    (lo := fun _ _ s => s / 3) (hi := fun _ _ s => s)
    one_pos one_lt_two (by norm_num) (fun _ _ _ _ => third_monotone) (fun _ _ _ _ => monotone_id)
    (tube (C := fun t => (t + t ^ 2) / 2) t) (tube (C := fun t => (t + t ^ 2 / 2) / 3) t)
    (tube (C := fun t => t + t ^ 2 / 2) t) (tube_history hC t) (tube_history hL t)
    (tube_history hH t)
    (fun x hx s hs => ?_) (fun x hx s _ => ?_) (fun x hx s _ => (hS x hx.1 s).symm)
    (fun x hx s hs => ?_) (fun _ _ => by simp) (fun _ _ => by simp) 1 ⟨le_rfl, one_le_two⟩ t
    ⟨ht, le_rfl⟩
  · simpa using h.1
  · have h1 : 0 < x ^ 2 := by have := hx.1; positivity
    rw [hS x hx.1 s, div_right_comm]
    constructor <;> refine div_le_div_of_nonneg_right ?_ h1.le <;> linarith [hs.1]
  · rw [hS x hx.1 s, div_right_comm]
  · have h1 : 1 ≤ x ^ 2 := one_le_pow₀ hx.1
    have h2 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 + t → |y / x ^ 2| ≤ 1 + t := fun y h3 h4 => by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_self h3 h1).trans h4
    exact ⟨h2 _ (by linarith [hs.1]) (by linarith [hs.2]),
      h2 _ (by linarith [hs.1]) (by linarith [hs.1, hs.2]),
      h2 _ (by linarith [hs.1]) (by linarith [hs.2])⟩

/-- The conditions of `H3` hold: a tube without axial creep strain fulfils the equations, and it is
the only one. The factor of the flow rule here is `1 + t`. -/
theorem no_axial_creep : ∃! p : ℝ → ℝ × ℝ, (∀ t ∉ Icc (0 : ℝ) 1, p t = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (p t).1 / 2 + (p t).2 = 0) ∧
    ContinuousOn (fun t => (p t).2) (Icc 0 1) ∧ (∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun t => (p t).2) ((1 + t) * (p t).1) (Ici t) t) ∧ (p 0).2 = 0 := by
  refine ⟨fun _ => 0, ⟨fun _ _ => rfl, fun _ _ => by simp, continuousOn_const, fun t _ => by
    simpa using hasDerivWithinAt_const t (Ici t) (0 : ℝ), rfl⟩, ?_⟩
  rintro p ⟨h1, h2, h3, h4, h5⟩
  have h := axial_creep_zero (g := fun t => 1 + t) (d := fun t => (p t).1) two_pos
    (fun t ht => by linarith [ht.1]) h2 h3 h4 h5
  funext t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact Prod.ext (h t ht).2 (h t ht).1
  · exact h1 t ht

/-- The conditions of `H4` hold for the creep rate `σ ^ 3` in a tension test. A tube with the radial
stress -1 and the hoop stress 3 then has the hoop creep rate 36. -/
theorem tube_rate : hoopFlow (fun x => x ^ 3) (-1) 3 1 = 36 := by
  have h := (tube_flow (f := fun x => x ^ 3) (by norm_num) fun a ha b _ hab =>
    pow_le_pow_left₀ ha hab 3).2.1 (-1) 3
  rw [show ((-1 : ℝ) + 3) / 2 = 1 by norm_num, tubeCurve_of_nonneg (by norm_num) (by norm_num)] at h
  rw [h]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (4 * √3 ^ 2 + 12) * h3

/-! ## A bar that is held (L)

The bar has the modulus 1 and is held from the stress 1. Its stress is `exp (-2 t)`. The creep rate
lies between the stress and three times the stress up to the time 1. The metal also takes up a
delayed strain that goes to its stress with the time constant 1. -/

theorem held_exp (a t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(a * t))) (-a * Real.exp (-(a * t))) t :=
  ((hasDerivAt_id' t).const_mul a).neg.exp.congr_deriv (by
    simp
    ring)

/-- The conditions of `L1`, `L2` and `L3` hold. The delayed strain is at most that in a creep test
at the stress 1. The fast run and the slow run with it have the stresses on the two sides. -/
theorem held_bar {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp (-(2 * t)) ∈
    Icc ((3 * Real.exp (-(3 * t)) - Real.exp (-(1 * t))) / 2) (1 - t * Real.exp (-(1 * t))) := by
  have hpow : ∀ t : ℝ, Real.exp (-(2 * t)) = Real.exp (-(1 * t)) * Real.exp (-(1 * t)) :=
    fun t => by
      rw [← Real.exp_add]
      congr 1
      ring
  have hc : ∀ t, HasDerivAt (fun t => 1 - Real.exp (-(1 * t))) (Real.exp (-(1 * t))) t := fun t =>
    ((held_exp 1 t).const_sub 1).congr_deriv (by ring)
  have hx : ∀ t, HasDerivAt (fun t => Real.exp (-(1 * t)) - Real.exp (-(2 * t)))
      (2 * Real.exp (-(2 * t)) - Real.exp (-(1 * t))) t := fun t =>
    ((held_exp 1 t).sub (held_exp 2 t)).congr_deriv (by ring)
  have hC : ∀ t, HasDerivAt (fun t => 3 / 2 * (Real.exp (-(1 * t)) - Real.exp (-(3 * t))))
      (3 * (1 - 1 * (3 / 2 * (Real.exp (-(1 * t)) - Real.exp (-(3 * t))) +
        (1 - Real.exp (-(1 * t)))))) t := fun t =>
    (((held_exp 1 t).sub (held_exp 3 t)).const_mul (3 / 2)).congr_deriv (by ring)
  have hS : ∀ t, HasDerivAt (fun t => t * Real.exp (-(1 * t)))
      (1 - 1 * (t * Real.exp (-(1 * t)) + (1 - Real.exp (-(1 * t))))) t := fun t =>
    ((hasDerivAt_id' t).mul (held_exp 1 t)).congr_deriv (by ring)
  have hcont : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → ContinuousOn f (Icc 0 1) :=
    fun h t _ => (h t).continuousAt.continuousWithinAt
  -- the delayed strain and its rate
  have hdelay : ∀ t ∈ Ico (0 : ℝ) 1,
      Real.exp (-(1 * t)) - Real.exp (-(2 * t)) ≤ 1 - Real.exp (-(1 * t)) ∧
        2 * Real.exp (-(2 * t)) - Real.exp (-(1 * t)) ≤ Real.exp (-(1 * t)) := fun t ht => by
    have h := delayedStrain_le (κ := Fin 1) (J := fun _ => 1) (τ := fun _ => 1) (q := fun _ => 0)
      (y := fun _ t => Real.exp (-(1 * t)) - Real.exp (-(2 * t))) (s := 1) (s₀ := 0)
      (σ := fun t => Real.exp (-(2 * t))) (T := 1)
      (fun _ => zero_le_one) (fun _ => one_pos) (fun _ => le_rfl)
      (fun a _ b _ hab => Real.exp_le_exp.2 (by linarith))
      (fun t ht => Real.exp_le_one_iff.2 (by linarith [ht.1])) (fun _ => by simp)
      (fun _ => hcont hx) (fun _ t _ => ((hx t).congr_deriv (by ring)).hasDerivWithinAt) t ht
    simp only [Fin.sum_univ_one, div_one, one_mul, mul_one, sub_zero] at h ⊢
    exact ⟨h.1, by linarith [h.2]⟩
  have hthree : ∀ t ∈ Ico (0 : ℝ) 1, 1 ≤ 3 * Real.exp (-(1 * t)) := fun t ht => by
    have h1 : Real.exp (-1) ≤ Real.exp (-(1 * t)) := Real.exp_le_exp.2 (by linarith [ht.2])
    have h2 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (-1)]
  have hstress : ∀ t, 1 - 1 * (1 - Real.exp (-(1 * t)) +
      (Real.exp (-(1 * t)) - Real.exp (-(2 * t)))) = Real.exp (-(2 * t)) := fun t => by ring
  have h1 := heldBar_stress_ge (E := 1) (s := 1) (T := 1) (hi := fun σ _ => 3 * σ) one_pos
    (fun _ _ _ h => by linarith) (fun _ _ _ _ => le_rfl) (hcont hc)
    (fun t _ => (hc t).hasDerivWithinAt) (hcont hx) (fun t _ => (hx t).hasDerivWithinAt)
    (hcont hc) (fun t _ => (hc t).hasDerivWithinAt) (hcont hC)
    (fun t _ => (hC t).hasDerivWithinAt)
    (fun t ht => by
      rw [hstress, hpow]
      nlinarith [hthree t ht, Real.exp_pos (-(1 * t))])
    (fun _ _ => rfl) (fun t ht => (hdelay t ht).1) (fun t ht => (hdelay t ht).2) (by simp) t
    ⟨ht, ht1⟩
  have h2 := heldBar_stress_le (E := 1) (s := 1) (T := 1) (lo := fun σ _ => σ) one_pos
    (fun _ => monotone_id) (fun _ _ _ _ => le_rfl) (hcont hc)
    (fun t _ => (hc t).hasDerivWithinAt) (hcont hS) (fun t _ => (hS t).hasDerivWithinAt)
    (fun t ht => by
      rw [hstress, hpow]
      have h3 : Real.exp (-(1 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      nlinarith [Real.exp_pos (-(1 * t))])
    (fun _ _ => rfl) (fun t ht => (hdelay t ht).1) (by simp) (j := fun _ => 0) (S := 1)
    (fun _ _ => le_rfl)
    (fun t ht => by
      rw [zero_mul, neg_zero]
      exact sub_nonneg.2 (Real.exp_le_exp.2 (by linarith [ht.1]))) t ⟨ht, ht1⟩
  rw [hstress] at h1 h2
  exact ⟨by linarith, by linarith [h2.2]⟩

/-- The conditions of `L2` and `L4` hold for a bar whose delayed strain comes back. The bar has
rested at the stress 1 until its delayed strain was 1. It is then held, and its stress falls as
`exp (-2 t)`. The delayed strain falls by `(1 - exp (-t)) ^ 2` and the creep strain is
`2 - 2 exp (-t)`. The creep rate is at least twice the stress. -/
theorem held_bar_recovers {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp (-(2 * t)) ≤
    1 - (1 - Real.exp (-(2 * t))) / (2 - Real.exp (-(1 * t))) := by
  have hpow : ∀ t : ℝ, Real.exp (-(2 * t)) = Real.exp (-(1 * t)) * Real.exp (-(1 * t)) :=
    fun t => by
      rw [← Real.exp_add]
      congr 1
      ring
  have hc : ∀ t, HasDerivAt (fun t => 2 - 2 * Real.exp (-(1 * t))) (2 * Real.exp (-(1 * t))) t :=
    fun t => (((held_exp 1 t).const_mul 2).const_sub 2).congr_deriv (by ring)
  have hz : ∀ t, HasDerivAt (fun t => 2 * Real.exp (-(1 * t)) - Real.exp (-(2 * t)))
      ((1 * Real.exp (-(2 * t)) - (2 * Real.exp (-(1 * t)) - Real.exp (-(2 * t)))) / 1) t :=
    fun t => (((held_exp 1 t).const_mul 2).sub (held_exp 2 t)).congr_deriv (by ring)
  have hC : ∀ t, HasDerivAt (fun t => 1 - Real.exp (-(2 * t)))
      (2 * (1 - 1 * (1 - Real.exp (-(2 * t)) + 0))) t := fun t =>
    ((held_exp 2 t).const_sub 1).congr_deriv (by ring)
  have hcont : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → ContinuousOn f (Icc 0 1) :=
    fun h t _ => (h t).continuousAt.continuousWithinAt
  have hstress : ∀ t, 1 - 1 * (2 - 2 * Real.exp (-(1 * t)) +
      (2 * Real.exp (-(1 * t)) - Real.exp (-(2 * t)) - 1)) = Real.exp (-(2 * t)) :=
    fun t => by ring
  have hone : ∀ t : ℝ, 0 ≤ t → Real.exp (-(1 * t)) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (by linarith)
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, -((1 - Real.exp (-(1 * t))) * (1 - Real.exp (-(2 * t)))) ≤
      2 * Real.exp (-(1 * t)) - Real.exp (-(2 * t)) - 1 := fun t ht => by
    have h := delayedStrain_ge (κ := Fin 1) (J := fun _ => 1) (τ := fun _ => 1)
      (z := fun _ t => 2 * Real.exp (-(1 * t)) - Real.exp (-(2 * t))) (S := 1)
      (σ := fun t => Real.exp (-(2 * t))) (T := 1) (fun _ => zero_le_one) (fun _ => one_pos)
      (fun a _ b _ hab => Real.exp_le_exp.2 (by linarith)) (fun _ => by norm_num)
      (fun _ => hcont hz) (fun _ t _ => (hz t).hasDerivWithinAt) t ht
    simp only [Fin.sum_univ_one, div_one, one_mul, mul_zero, neg_zero, Real.exp_zero] at h ⊢
    linarith
  have h := heldBar_stress_le (E := 1) (s := 1) (S := 1) (T := 1) (lo := fun σ _ => 2 * σ)
    (X := fun _ => 0) (j := fun t => 1 - Real.exp (-(1 * t)))
    (x := fun t => 2 * Real.exp (-(1 * t)) - Real.exp (-(2 * t)) - 1) one_pos
    (fun _ _ _ h => by linarith) (fun _ _ _ _ => le_rfl) (hcont hc)
    (fun t _ => (hc t).hasDerivWithinAt) (hcont hC) (fun t _ => (hC t).hasDerivWithinAt)
    (fun t ht => by
      rw [hstress, hpow]
      nlinarith [hone t ht.1, Real.exp_pos (-(1 * t))])
    (fun _ _ => rfl)
    (fun t _ => by
      rw [hpow]
      nlinarith [sq_nonneg (Real.exp (-(1 * t)) - 1)])
    (by norm_num) (fun t ht => sub_nonneg.2 (hone t ht.1))
    (fun t ht => by
      rw [hstress]
      exact hback t ht) t ⟨ht, ht1⟩
  rw [hstress] at h
  convert h.2 using 2
  ring_nf

/-! ## A wall with a layer (O) -/

/-- The conditions of `O2` hold for a curved stress under the mean stress 1 without a moment. The
layer takes a quarter of the wall. The bound for the top stress is 8/9, and the stress at the far
face is 3/2. -/
theorem wall_top : (1 - 2 * (1 / 4 : ℝ)) / (1 - 1 / 4) ^ 2 ≤ 3 / 2 := by
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => z + 1 / 2 * (2 * z ^ 3 - 3 * z ^ 2 + z))
      (1 + 1 / 2 * (6 * z ^ 2 - 6 * z + 1)) z := fun z =>
    ((hasDerivAt_id' z).add (((((hasDerivAt_pow 3 z).const_mul 2).sub
      ((hasDerivAt_pow 2 z).const_mul 3)).add (hasDerivAt_id' z)).const_mul
        (1 / 2))).congr_deriv (by
          simp
          ring)
  have hd' : ∀ z : ℝ, HasDerivAt
      (fun z : ℝ => z ^ 2 / 2 + 1 / 2 * (3 / 2 * z ^ 4 - 2 * z ^ 3 + z ^ 2 / 2))
      (z * (1 + 1 / 2 * (6 * z ^ 2 - 6 * z + 1))) z := fun z =>
    (((hasDerivAt_pow 2 z).div_const 2).add (((((hasDerivAt_pow 4 z).const_mul (3 / 2)).sub
      ((hasDerivAt_pow 3 z).const_mul 2)).add ((hasDerivAt_pow 2 z).div_const 2)).const_mul
        (1 / 2))).congr_deriv (by
          simp
          ring)
  refine layer_bending (σ := fun z => 1 + 1 / 2 * (6 * z ^ 2 - 6 * z + 1)) (by norm_num)
    (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ ?_ (fun z _ => ?_)
    fun z hz => ?_
  · rw [integral_closed hd (by fun_prop)]
    norm_num
  · rw [integral_closed hd' (by fun_prop)]
    norm_num
  · nlinarith [sq_nonneg (z - 1 / 2)]
  · nlinarith [hz.1, hz.2]

/-- The rate of the near face of a wall that creeps linearly, whose layer creeps four times more
slowly and takes the share `φ`. -/
noncomputable def nearRate (φ : ℝ) : ℝ :=
  (1 / 12 + φ ^ 3 - 3 * φ ^ 2 / 4) / ((1 + 3 * φ) * (1 / 3 + φ ^ 3) - (1 / 2 + 3 * φ ^ 2 / 2) ^ 2)

/-- The slope of the creep rate through this wall. -/
noncomputable def rateSlope (φ : ℝ) : ℝ :=
  (3 * φ / 2 - 3 * φ ^ 2 / 2) / ((1 + 3 * φ) * (1 / 3 + φ ^ 3) - (1 / 2 + 3 * φ ^ 2 / 2) ^ 2)

/-- The conditions of `O4` hold, and with them those of `O3`. The near face starts to creep more
slowly by 12 times the share of the layer, and the far face faster by 6 times that share. -/
theorem wall_rates : deriv nearRate 0 = -12 ∧ deriv (fun φ => nearRate φ + rateSlope φ) 0 = 6 := by
  have h0 : ((1 + 3 * 0) * (1 / 3 + 0 ^ 3) - (1 / 2 + 3 * 0 ^ 2 / 2) ^ 2 : ℝ) ≠ 0 := by norm_num
  have hα : ContDiffAt ℝ 1 nearRate 0 := by
    unfold nearRate
    fun_prop (disch := assumption)
  have hκ : ContDiffAt ℝ 1 rateSlope 0 := by
    unfold rateSlope
    fun_prop (disch := assumption)
  have hdet : ∀ᶠ φ in 𝓝[≥] (0 : ℝ),
      (1 + 3 * φ) * (1 / 3 + φ ^ 3) - (1 / 2 + 3 * φ ^ 2 / 2) ^ 2 ≠ 0 :=
    nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).eventually_ne h0)
  have hnear : ∀ φ : ℝ, (1 + 3 * φ) * (1 / 3 + φ ^ 3) - (1 / 2 + 3 * φ ^ 2 / 2) ^ 2 ≠ 0 →
      nearRate φ * ((1 + 3 * φ) * (1 / 3 + φ ^ 3) - (1 / 2 + 3 * φ ^ 2 / 2) ^ 2) =
        1 / 12 + φ ^ 3 - 3 * φ ^ 2 / 4 := fun _ h => div_mul_cancel₀ _ h
  have hslope : ∀ φ : ℝ, (1 + 3 * φ) * (1 / 3 + φ ^ 3) - (1 / 2 + 3 * φ ^ 2 / 2) ^ 2 ≠ 0 →
      rateSlope φ * ((1 + 3 * φ) * (1 / 3 + φ ^ 3) - (1 / 2 + 3 * φ ^ 2 / 2) ^ 2) =
        3 * φ / 2 - 3 * φ ^ 2 / 2 := fun _ h => div_mul_cancel₀ _ h
  have hline : ∀ a b φ : ℝ, ∫ z in 0..φ, (a + b * z) = a * φ + b * φ ^ 2 / 2 := fun a b φ => by
    rw [integral_closed (F := fun z => a * z + b * z ^ 2 / 2) (fun z =>
      (((hasDerivAt_id' z).const_mul a).add (((hasDerivAt_pow 2 z).const_mul b).div_const
        2)).congr_deriv (by
          simp
          ring)) (by fun_prop)]
    ring
  have hline' : ∀ a b φ : ℝ, ∫ z in 0..φ, z * (a + b * z) = a * φ ^ 2 / 2 + b * φ ^ 3 / 3 :=
    fun a b φ => by
      rw [integral_closed (F := fun z => a * z ^ 2 / 2 + b * z ^ 3 / 3) (fun z =>
        ((((hasDerivAt_pow 2 z).const_mul a).div_const 2).add (((hasDerivAt_pow 3 z).const_mul
          b).div_const 3)).congr_deriv (by
            simp
            ring)) (by fun_prop)]
      ring
  have h := layer_first_order_powerLaw (n := 1) (s := 4) one_pos
    (hα.hasStrictDerivAt_deriv one_ne_zero) (hκ.hasStrictDerivAt_deriv one_ne_zero)
    (by norm_num [nearRate]) (by norm_num [rateSlope]) (by
      filter_upwards [hdet] with φ hφ
      have h1 : ∀ z, (4 : ℝ) ^ (1 / 1 : ℝ) * (nearRate φ + rateSlope φ * z) ^ (1 / 1 : ℝ) -
          (nearRate φ + rateSlope φ * z) ^ (1 / 1 : ℝ) =
          3 * nearRate φ + 3 * rateSlope φ * z := fun z => by
        rw [div_one, Real.rpow_one, Real.rpow_one]
        ring
      simp only [h1, hline]
      simp only [div_one, Real.rpow_one, hline]
      refine mul_left_cancel₀ hφ ?_
      linear_combination (1 + 3 * φ) * hnear φ hφ + (1 / 2 + 3 * φ ^ 2 / 2) * hslope φ hφ) (by
      filter_upwards [hdet] with φ hφ
      have h1 : ∀ z, z * ((4 : ℝ) ^ (1 / 1 : ℝ) * (nearRate φ + rateSlope φ * z) ^ (1 / 1 : ℝ) -
          (nearRate φ + rateSlope φ * z) ^ (1 / 1 : ℝ)) =
          z * (3 * nearRate φ + 3 * rateSlope φ * z) := fun z => by
        rw [div_one, Real.rpow_one, Real.rpow_one]
        ring
      simp only [h1, hline']
      simp only [div_one, Real.rpow_one, hline']
      refine mul_left_cancel₀ hφ ?_
      linear_combination
        (1 / 2 + 3 * φ ^ 2 / 2) * hnear φ hφ + (1 / 3 + φ ^ 3) * hslope φ hφ)
  norm_num at h
  refine ⟨h.2, ?_⟩
  rw [deriv_fun_add (hα.differentiableAt one_ne_zero) (hκ.differentiableAt one_ne_zero)]
  exact h.1

/-! ## Two blocks that share a face, and weights (N1, N5, N6) -/

/-- The stress of a block with the constant principal stresses `s` along its sides. -/
def principal (s : Fin 2 → ℝ) (_ : Fin 2 → ℝ) (i j : Fin 2) : ℝ := if i = j then s i else 0

/-- A constant stress balances no force in a block whose corners are `a` and `b`. The displacement
of a point is its place, so every strain is 1 along the sides. -/
theorem principal_balances (s : Fin 2 → ℝ) {a b : Fin 2 → ℝ} (hab : a ≤ b) :
    BalancesInBlock a b (principal s) (fun _ _ => 0) (fun x => x) (fun _ _ _ => 0)
      fun _ j => ContinuousLinearMap.proj j where
  le := hab
  contσ _ _ := continuousOn_const
  contv j := (continuous_apply j).continuousOn
  derivσ x _ _ _ := hasFDerivAt_const _ x
  derivv x _ j := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).hasFDerivAt
  symm _ _ i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [principal, principal, ite_eq_right h, ite_eq_right h.symm]
  bal _ _ _ := by simp
  work := (Continuous.continuousOn (by unfold principal; fun_prop)).integrableOn_Icc
  force := (Continuous.continuousOn (by fun_prop)).integrableOn_Icc

/-- The work on a face `x i = z`, where the traction is `s i`: the area of the face times `s i * z`.
-/
theorem principal_face (s : Fin 2 → ℝ) {a b : Fin 2 → ℝ} (hab : a ≤ b) (i : Fin 2) (z : ℝ) :
    faceWork a b (principal s) (fun x => x) i z =
      (b (i.succAbove 0) - a (i.succAbove 0)) * (s i * z) := by
  have h1 : ∀ x : Fin 1 → ℝ, ∑ j, principal s (i.insertNth z x) i j *
      (i.insertNth z x : Fin 2 → ℝ) j = s i * z := fun x => by
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [principal, ite_eq_right hj.symm, zero_mul]) (by simp), principal, ite_eq_left rfl,
      Fin.insertNth_apply_same]
  rw [faceWork]
  simp only [h1]
  rw [setIntegral_const, Measure.real, Real.volume_Icc_pi, Fin.prod_univ_one, smul_eq_mul]
  exact congrArg (· * (s i * z)) (ENNReal.toReal_ofReal (sub_nonneg.2 (hab (i.succAbove 0))))

/-- The conditions of `N5` hold, and with them those of `N1`. A square of the side 1 has a layer up
to `x = 1/4`. The stress across the layer is 1 on both sides of the shared face. The stress along
the face jumps there, from 3 to 1. The work of the stress in both blocks is that of the outer faces.
-/
theorem layer_work :
    (∫ x in Icc (0 : Fin 2 → ℝ) (Function.update 1 0 (1 / 4)), ∑ i, ∑ j, principal ![1, 3] x i j *
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j (Pi.single i 1) +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i (Pi.single j 1)) / 2)) +
      (∫ x in Icc (Function.update (0 : Fin 2 → ℝ) 0 (1 / 4)) 1, ∑ i, ∑ j,
        principal ![1, 1] x i j *
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j (Pi.single i 1) +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i (Pi.single j 1)) / 2)) =
      5 / 2 := by
  have h1 : (0 : Fin 2 → ℝ) ≤ Function.update (1 : Fin 2 → ℝ) 0 (1 / 4) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> norm_num [Function.update]
  have h2 : Function.update (0 : Fin 2 → ℝ) 0 (1 / 4) ≤ 1 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> norm_num [Function.update]
  have h3 : (0 : Fin 2 → ℝ) ≤ 1 := zero_le_one
  have h4 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [virtualWork_layers (principal_balances ![1, 3] h1) (principal_balances ![1, 1] h2)
    fun x _ j => by simp [principal]]
  simp only [principal_face _ h1, principal_face _ h2, principal_face _ h3, h4,
    Finset.sum_singleton]
  norm_num [Function.update]

/-- The conditions of `N6` hold: a damage of 1 at the middle of a bar, and none elsewhere, has the
weak form of no damage, so it is none at almost every point. -/
theorem damage_at_one_point : (Set.indicator {(1 / 2 : ℝ)} 1 : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 1)]
    fun _ => 0 := by
  have h1 : ∀ Z : Set ℝ, ∫ x in Icc (0 : ℝ) 1, Z.indicator 1 x *
      (Set.indicator {(1 / 2 : ℝ)} 1 x : ℝ) = 0 := fun Z => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.ae_ne (volume.restrict (Icc (0 : ℝ) 1)) (1 / 2)] with x hx
    have h2 : (Set.indicator {(1 / 2 : ℝ)} 1 x : ℝ) = 0 := Set.indicator_of_notMem hx _
    rw [h2, mul_zero, Pi.zero_apply]
  refine ae_eq_of_weights ?_ (integrable_const 0) fun Z _ => ?_
  · exact (integrable_const 1).indicator (measurableSet_singleton _)
  · rw [h1]
    simp

end Part7.Example
