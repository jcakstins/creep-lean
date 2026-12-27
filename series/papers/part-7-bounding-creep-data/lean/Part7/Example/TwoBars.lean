module

public import Part7.OneParameter
public import Part7.Life

/-!
# Two bars that creep, in closed form

Two bars side by side share one displacement. One creeps at the rate of its stress, the other at a
third of that. Their stresses and creep strains are written out, and the statements on two runs (A,
B) and on the life (F) are applied to them. The other examples use the same functions of time.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Module
open scoped InnerProductSpace ENNReal

namespace Part7.Example

/-! ## Two bars that creep, and what they do in closed form -/

/-- How far the bars still are from their steady state. -/
noncomputable def fading (t : ℝ) : ℝ := Real.exp (-(2 / 3 * t))

theorem fading_mem {t : ℝ} (ht : 0 ≤ t) : fading t ∈ Icc 0 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

theorem fading_zero : fading 0 = 1 := by simp [fading]

theorem fading_deriv (t : ℝ) : HasDerivAt fading (-(2 / 3 * fading t)) t :=
  ((hasDerivAt_id t).const_mul (2 / 3)).neg.exp.congr_deriv (by simp [fading, mul_comm])

@[fun_prop]
theorem fading_cont : Continuous fading := by
  unfold fading
  fun_prop

/-- The stresses of two bars side by side under the mean stress `P`. The first creeps at the rate of
its stress, the second at a third of that. `A` says how far they are from the steady state at the
start: they start elastic with `A = P / 2`, and any other `A` is a locked-in stress. -/
noncomputable def stress₂ (P A : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => P / 2 + A * fading t, fun t => 3 * P / 2 - A * fading t]

/-- The creep rates of the two bars. -/
noncomputable def rate₂ (P A : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => P / 2 + A * fading t, fun t => (3 * P / 2 - A * fading t) / 3]

/-- The strains of the two bars that are not elastic. -/
noncomputable def creep₂ (P A : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => P / 2 - A + P * t / 2 + 3 / 2 * A * (1 - fading t),
    fun t => A - P / 2 + P * t / 2 - A / 2 * (1 - fading t)]

/-- The strain that the two bars share. -/
noncomputable def strain₂ (P A t : ℝ) : ℝ := P + A / 2 + P * t / 2 - A * fading t / 2

theorem balance₂ (P A t : ℝ) : stress₂ P A 0 t + stress₂ P A 1 t = 2 * P := by
  simp [stress₂]
  ring

theorem fit₂ (P A : ℝ) (i : Fin 2) (t : ℝ) : stress₂ P A i t + creep₂ P A i t = strain₂ P A t := by
  fin_cases i <;> simp [stress₂, creep₂, strain₂] <;> ring

theorem creep₂_deriv (P A : ℝ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (creep₂ P A i) (rate₂ P A i t) t := by
  have h1 := (fading_deriv t).const_sub 1
  have h2 := ((hasDerivAt_id t).const_mul P).div_const 2
  fin_cases i
  · exact ((h2.const_add (P / 2 - A)).add (h1.const_mul (3 / 2 * A))).congr_deriv (by
      simp [rate₂]
      ring)
  · exact ((h2.const_add (A - P / 2)).sub (h1.const_mul (A / 2))).congr_deriv (by
      simp [rate₂]
      ring)

@[fun_prop]
theorem stress₂_cont (P A : ℝ) (i : Fin 2) : Continuous (stress₂ P A i) := by
  fin_cases i <;> simp only [stress₂] <;> dsimp <;> fun_prop

@[fun_prop]
theorem rate₂_cont (P A : ℝ) (i : Fin 2) : Continuous (rate₂ P A i) := by
  fin_cases i <;> simp only [rate₂] <;> dsimp <;> fun_prop

/-- An integral in closed form. -/
theorem integral_closed {F f : ℝ → ℝ} (h : ∀ t, HasDerivAt F (f t) t) (hf : Continuous f) (T : ℝ) :
    ∫ t in 0..T, f t = F T - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hf.intervalIntegrable _ _)

/-- Under the mean stress 1, with an elastic start, the bars stay in tension and creep between a
third of the rate of the first and that rate. -/
theorem rate₂_mem {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    0 ≤ stress₂ 1 (1 / 2) i t ∧ stress₂ 1 (1 / 2) i t / 3 ≤ rate₂ 1 (1 / 2) i t ∧
      rate₂ 1 (1 / 2) i t ≤ stress₂ 1 (1 / 2) i t := by
  obtain ⟨h1, h2⟩ := fading_mem ht
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change 0 ≤ (1 : ℝ) / 2 + 1 / 2 * fading t ∧ (1 / 2 + 1 / 2 * fading t) / 3 ≤
      1 / 2 + 1 / 2 * fading t ∧ 1 / 2 + 1 / 2 * fading t ≤ 1 / 2 + 1 / 2 * fading t
    refine ⟨?_, ?_, le_rfl⟩ <;> linarith
  · change 0 ≤ (3 : ℝ) * 1 / 2 - 1 / 2 * fading t ∧ (3 * 1 / 2 - 1 / 2 * fading t) / 3 ≤
      (3 * 1 / 2 - 1 / 2 * fading t) / 3 ∧
      (3 * 1 / 2 - 1 / 2 * fading t) / 3 ≤ 3 * 1 / 2 - 1 / 2 * fading t
    refine ⟨?_, le_rfl, ?_⟩ <;> linarith

/-! ### The bars as a structure with one displacement (A, B, F) -/

/-- The bars as a structure with one displacement, and any creep that is the same in both. -/
theorem bars₂ (T : ℝ) : IsOneParameter (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1)
    (fun (_ : Fin 2) _ => 0) T (strain₂ 1 (1 / 2)) (stress₂ 1 (1 / 2)) (creep₂ 1 (1 / 2)) where
  equil t _ := by
    have h1 := balance₂ 1 (1 / 2) t
    rw [Fin.sum_univ_two]
    linarith
  compat i t _ := by
    have h1 := fit₂ 1 (1 / 2) i t
    simp only [div_one, add_zero, one_mul]
    exact h1

theorem bars₂_history (T : ℝ) : IsHistory T (creep₂ 1 (1 / 2)) (rate₂ 1 (1 / 2)) :=
  ⟨fun i t _ => (creep₂_deriv 1 (1 / 2) i t).continuousAt.continuousWithinAt,
    fun i t _ => (creep₂_deriv 1 (1 / 2) i t).hasDerivWithinAt⟩

/-- The run of two equal bars that creep at the rate `v`. -/
theorem evenly (v T : ℝ) : IsOneParameter (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1)
    (fun (_ : Fin 2) _ => 0) T (fun t => 1 + v * t) (fun _ _ => 1) (fun _ t => v * t) where
  equil t _ := by norm_num
  compat i t _ := by ring

theorem evenly_history (v T : ℝ) : IsHistory T (fun (_ : Fin 2) t => v * t) fun _ _ => v :=
  ⟨fun _ => by fun_prop, fun _ t _ => by
    simpa using ((hasDerivAt_id t).const_mul v).hasDerivWithinAt⟩

theorem third_monotone : Monotone fun x : ℝ => x / 3 := fun _ _ h => by
  dsimp
  linarith

/-- With an elastic start under the mean stress 1 the creep strains of the bars. -/
theorem creep₂_eq (t : ℝ) : creep₂ 1 (1 / 2) 0 t = t / 2 + 3 / 4 * (1 - fading t) ∧
    creep₂ 1 (1 / 2) 1 t = t / 2 - 1 / 4 * (1 - fading t) := by
  constructor
  · change (1 : ℝ) / 2 - 1 / 2 + 1 * t / 2 + 3 / 2 * (1 / 2) * (1 - fading t) = _
    ring
  · change (1 : ℝ) / 2 - 1 / 2 + 1 * t / 2 - 1 / 2 / 2 * (1 - fading t) = _
    ring

theorem creep₂_start (i : Fin 2) : creep₂ 1 (1 / 2) i 0 = 0 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [(creep₂_eq 0).1, fading_zero]
    norm_num
  · rw [(creep₂_eq 0).2, fading_zero]
    norm_num

theorem creep₂_integral (i : Fin 2) (T : ℝ) :
    ∫ t in 0..T, rate₂ 1 (1 / 2) i t = creep₂ 1 (1 / 2) i T := by
  rw [integral_closed (creep₂_deriv 1 (1 / 2) i) (rate₂_cont _ _ _), creep₂_start, sub_zero]

/-- The conditions of `B1` hold, and with them those of `A1` and `A2`. The band is a factor of 3
wide. The slow run has the creep strain `t / 3` in both bars and the fast run `t`. -/
theorem two_runs {T : ℝ} : ∀ t ∈ Icc 0 T,
    (t / 2 + 3 / 4 * (1 - fading t) ∈ Icc (t / 3) t) ∧
      t / 2 - 1 / 4 * (1 - fading t) ∈ Icc (t / 3) t := by
  have h1 := oneParameter_creepStrain (lo := fun _ _ x => x / 3) (hi := fun _ _ x => x)
    (fun _ => one_pos) (fun _ => by norm_num) (fun _ => zero_le_one) ⟨0, one_ne_zero⟩
    (fun _ _ _ => third_monotone) (fun _ _ _ => monotone_id) (bars₂ T) (evenly (1 / 3) T)
    (evenly 1 T) (bars₂_history T) (evenly_history _ T) (evenly_history _ T)
    (fun i t ht => (rate₂_mem ht.1 i).2) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun i => by rw [creep₂_start, mul_zero]) (fun i => by rw [creep₂_start, mul_zero])
  intro t ht
  rw [← (creep₂_eq t).1, ← (creep₂_eq t).2, div_eq_inv_mul, ← one_div]
  simpa only [one_mul] using And.intro (h1 0 t ht) (h1 1 t ht)

theorem creep₂_mem {T : ℝ} (hT : 0 ≤ T) (i : Fin 2) :
    creep₂ 1 (1 / 2) i T ∈ Icc (1 / 3 * T) (1 * T) := by
  have h1 := two_runs T ⟨hT, le_rfl⟩
  rw [← (creep₂_eq T).1, ← (creep₂_eq T).2, div_eq_inv_mul, ← one_div] at h1
  simp only [one_mul] at h1 ⊢
  exact Fin.forall_fin_two (p := fun i => creep₂ 1 (1 / 2) i T ∈ Icc (1 / 3 * T) T) |>.2 h1 i

/-- The conditions of `B2` hold: the strain of the bars is at most that of the fast run. -/
theorem displacement_two_runs {T : ℝ} (hT : 0 ≤ T) :
    5 / 4 + T / 2 - fading T / 4 ≤ 1 + 1 * T := by
  have h1 := oneParameter_displacement_le (fun _ => one_pos)
    (fun _ => by norm_num) (fun _ => zero_le_one) ⟨0, one_ne_zero⟩ (bars₂ T) (evenly 1 T)
    (t := T) ⟨hT, le_rfl⟩ fun i => (creep₂_mem hT i).2
  refine le_trans (le_of_eq ?_) h1
  rw [strain₂]
  ring

/-- The conditions of `B3` hold: the stress of the second bar lies in limits that open with the
difference `2 T / 3` of the two runs. -/
theorem stress_two_runs {T : ℝ} (hT : 0 ≤ T) :
    3 / 2 - fading T / 2 ∈ Icc (1 - 2 * T / 3) (1 + 2 * T / 3) := by
  have h1 := two_runs T ⟨hT, le_rfl⟩
  have h2 := oneParameter_stress_mem (t := T) (fun _ => one_pos) (fun _ => zero_le_one) (bars₂ T)
    (evenly (1 / 3) T) (evenly 1 T) ⟨hT, le_rfl⟩ (creep₂_mem hT)
    (by
      obtain ⟨h3, h4⟩ := fading_mem hT
      rw [strain₂]
      constructor <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]) 1
  have h3 : stress₂ 1 (1 / 2) 1 T = 3 / 2 - fading T / 2 := by
    change (3 : ℝ) * 1 / 2 - 1 / 2 * fading T = _
    ring
  rw [h3] at h2
  constructor <;> linarith [h2.1, h2.2]

/-- The conditions of `B6` hold, and with them those of `B4` and `B5`. The ductility is 1/5 and its
lower limit 1/10. The damage of the first bar is at most that of the fast run, `10 T`. -/
theorem damage_two_runs {T : ℝ} (hT : 0 ≤ T) :
    5 * (T / 2 + 3 / 4 * (1 - fading T)) ≤ 10 * T := by
  have h1 := oneParameter_damage (lo := fun _ _ x => x / 3) (hi := fun _ _ x => x)
    (δ := fun _ _ => 1 / 5) (δmin := fun _ => 1 / 10) hT
    (fun _ => one_pos) (fun _ => by norm_num) (fun _ => zero_le_one) ⟨0, one_ne_zero⟩
    (fun _ _ _ => third_monotone) (fun _ _ _ => monotone_id) (fun _ _ _ => zero_div _)
    (fun _ _ _ => rfl) (bars₂ T) (evenly 1 T) (bars₂_history T) (evenly_history _ T)
    (fun i t ht => (rate₂_mem ht.1 i).2) (fun _ _ _ => rfl)
    (fun i => by rw [creep₂_start, mul_zero]) (fun i => (rate₂_mem le_rfl i).1)
    (fun _ => by norm_num) (fun _ _ _ => by norm_num)
    (fun i => Continuous.intervalIntegrable (by fun_prop) _ _) 0
  have h2 : ∫ t in 0..T, |rate₂ 1 (1 / 2) 0 t| / (1 / 5) = 5 * creep₂ 1 (1 / 2) 0 T := by
    rw [← creep₂_integral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    have h3 := rate₂_mem ht.1 0
    change |_| / _ = _
    rw [abs_of_nonneg (by linarith)]
    ring
  have h3 : ∫ _ in 0..T, abs (1 : ℝ) / (1 / 10) = 10 * T := by
    rw [intervalIntegral.integral_const, abs_one, smul_eq_mul]
    ring
  rwa [h2, (creep₂_eq T).1, h3] at h1

/-- The conditions of `F1` and `F3` hold for the first bar. It fails at a creep strain that is known
to lie between 1 and 2. It is broken at the time 6 and not at the time 1/2, and a creep strain of 7
at the time 6 would be outside the band. -/
theorem life_two_runs :
    ReachedBy (creep₂ 1 (1 / 2) 0) (3 / 2) 6 ∧ ¬ ReachedBy (creep₂ 1 (1 / 2) 0) (3 / 2) (1 / 2) ∧
      ¬ ∃ x : ℝ → ℝ, (∀ u ∈ Icc 0 6, x u ∈ Icc (1 / 3 * u) (1 * u)) ∧ x 6 = 7 := by
  have h1 : ∀ u ∈ Icc 0 6, creep₂ 1 (1 / 2) 0 u ∈ Icc (1 / 3 * u) (1 * u) :=
    fun u hu => creep₂_mem hu.1 0
  refine ⟨(reachedBy_of_two_runs (T := 6) (Lmin := 1) (Lmax := 2) h1 (by norm_num) le_rfl).1
    ⟨6, by norm_num, by norm_num⟩, fun h => ?_, not_in_band_of_measured (by norm_num)
      (Or.inr (by norm_num))⟩
  obtain ⟨u, hu, hu1⟩ := (reachedBy_of_two_runs (T := 6) (Lmin := 1) (Lmax := 2) h1
    (by norm_num) (by norm_num)).2 h
  linarith [hu.2]

/-- The conditions of `F2` hold: by the time 6 the first bar has reached the creep strain 3/2, and
the second has not reached 13/2. -/
theorem first_two_runs : ReachedBy (creep₂ 1 (1 / 2) 0) (3 / 2) 6 ∧
    ¬ ReachedBy (creep₂ 1 (1 / 2) 1) (13 / 2) 6 := by
  refine first_mechanism (T := 6) (Lmin := 1) (Lmax := 2) (Mmin := 25 / 4) (Mmax := 7)
    (fun u hu => creep₂_mem hu.1 0) (fun u hu => creep₂_mem hu.1 1) (by norm_num) (by norm_num)
    le_rfl ⟨6, by norm_num, by norm_num⟩ ?_
  rintro ⟨u, hu, hu1⟩
  linarith [hu.2]

end Part7.Example
