module

public import Part7.Failure

/-!
# A beam section that can stretch and bend

The plane section of a beam under an axial force and a moment has two displacements, the stretch
and the curvature. It is the simplest structure that two runs do not bound.

| Part | Content |
|---|---|
| E | two runs never bound a section with three or more depths; three fibres by hand |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part7

section
variable {ι : Type*} [Fintype ι]

/-- The redistribution matrix of a section that can stretch and bend. Fibre `i` has stiffness
`W i` and lies at depth `y i`, measured from the centroid of the stiffness. -/
noncomputable def sectionMatrix (W y : ι → ℝ) (i j : ι) : ℝ :=
  W j * (1 / ∑ k, W k + y i * y j / ∑ k, W k * y k ^ 2)

theorem section_isRedistribution {W y : ι → ℝ} (hW : ∀ i, 0 < W i) (hy : ∑ i, W i * y i = 0)
    (hb : ∃ i, y i ≠ 0) : IsRedistribution W (sectionMatrix W y) := by
  obtain ⟨i₀, hi₀⟩ := hb
  have hA : 0 < ∑ k, W k := Finset.sum_pos (fun k _ => hW k) ⟨i₀, Finset.mem_univ _⟩
  have hI : 0 < ∑ k, W k * y k ^ 2 :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hW k).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (hW i₀) (by positivity)⟩
  refine ⟨hW, fun i j => by simp only [sectionMatrix]; ring, fun i j => ?_⟩
  simp only [sectionMatrix]
  set A := ∑ k, W k with hAdef
  set I := ∑ k, W k * y k ^ 2 with hIdef
  have e : ∀ k, W k * (1 / A + y i * y k / I) * (W j * (1 / A + y k * y j / I)) =
      W j / A ^ 2 * W k + W j * (y i + y j) / (A * I) * (W k * y k) +
        W j * y i * y j / I ^ 2 * (W k * y k ^ 2) := fun k => by
    field_simp
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hy, ← hAdef, ← hIdef]
  field_simp
  ring

/-- **E1 (stretch and bending together).** Take a section of a beam that can stretch and bend,
with fibres at three or more depths. However the positive directions are chosen, two runs do not
bound every material. -/
theorem section_not_twoRunsBound [DecidableEq ι] {E W y s : ι → ℝ} (hE : ∀ i, 0 < E i)
    (hW : ∀ i, 0 < W i) (hy : ∑ i, W i * y i = 0) (hs : ∀ i, s i = 1 ∨ s i = -1) {i j k : ι}
    (hij : y i ≠ y j) (hik : y i ≠ y k) (hjk : y j ≠ y k) :
    ¬ TwoRunsBound (couplingOf E (sectionMatrix W y)) s := by
  have hb : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hij (by rw [h i, h j])
  have hR := section_isRedistribution hW hy hb
  intro hbound
  obtain ⟨g, b, -, hg⟩ := splits_of_nonneg hR hs ((twoRunsBound_iff hE hR hs).1 hbound)
  have hA : 0 < ∑ k, W k := Finset.sum_pos (fun k _ => hW k) ⟨i, Finset.mem_univ _⟩
  have hI : 0 < ∑ k, W k * y k ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := hb
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hW k).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (hW i₀) (by positivity)⟩
  -- two fibres at different depths are not in one group, so neither strains the other
  have key : ∀ p q, y p ≠ y q → y p * y q = -((∑ k, W k * y k ^ 2) / ∑ k, W k) := by
    intro p q hpq
    have h0 : sectionMatrix W y p q = 0 := by
      refine (hg p q).2 fun e => hpq ?_
      have h1 : sectionMatrix W y p q * sectionMatrix W y q p =
          sectionMatrix W y p p * sectionMatrix W y q q := by
        rw [(hg p q).1 e, (hg q p).1 e.symm, (hg p p).1 rfl, (hg q q).1 rfl]
        ring
      simp only [sectionMatrix] at h1
      have hp := (hW p).ne'
      have hq := (hW q).ne'
      field_simp at h1
      have h2 : ((∑ k, W k) * ∑ k, W k * y k ^ 2) * (y p - y q) ^ 2 = 0 := by linear_combination -h1
      have h3 := (mul_eq_zero.1 h2).resolve_left (mul_pos hA hI).ne'
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]
    have h1 := (mul_eq_zero.1 h0).resolve_left (hW q).ne'
    field_simp at h1
    field_simp
    linarith
  have h1 := key i j hij
  have h2 := key i k hik
  have h3 : y i * (y j - y k) = 0 := by rw [mul_sub, h1, h2, sub_self]
  rcases mul_eq_zero.1 h3 with h | h
  · rw [h, zero_mul] at h1
    have := div_pos hI hA
    linarith
  · exact hjk (by linarith)

end

/-! ## Three equal fibres -/

/-- How much more than the applied stress the outer fibres carry, in the example `E2`. -/
noncomputable def extra (k t : ℝ) : ℝ := (1 - k) / (5 + k) * (1 - Real.exp (-((5 + k) / 6) * t))

/-- The integral of `extra` over time. -/
noncomputable def extraStrain (k t : ℝ) : ℝ :=
  (1 - k) / (5 + k) * (t - (1 - Real.exp (-((5 + k) / 6) * t)) / ((5 + k) / 6))

/-- The creep strains of the three fibres of `E2`: outer, middle, and the outer fibre that creeps
`k` times as fast. -/
noncomputable def threeFibres (k : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun t => t + extraStrain k t, fun t => t - 2 * extraStrain k t,
    fun t => k * (t + extraStrain k t)]

/-- **E2 (three equal fibres, by hand).** Three equal fibres at depths `-1, 0, 1` carry a unit
stress in tension and are free to bend. They creep in proportion to stress, the first two at rate
`σ` and the third at the slower rate `k * σ`, `0 ≤ k < 1`. The first fibre then has the creep
strain `t + extraStrain k t`, which exceeds the strain `t` that it has when all three creep at
rate `σ`. Its stress tends to `6 / (5 + k)`: 9 % more creep for `k = 1/2`, 20 % for `k = 0`. -/
theorem three_fibres {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (T : ℝ) :
    let G := couplingOf (fun _ => 1) (sectionMatrix (fun _ => 1) ![-1, 0, 1])
    IsHistory T (threeFibres k)
        (fun i t => (![1, 1, k] : Fin 3 → ℝ) i * stress G (fun _ _ => 1) (threeFibres k) i t) ∧
      IsHistory T (fun _ t => t) (fun i t => stress G (fun _ _ => 1) (fun _ t => t) i t) ∧
      (∀ t > 0, t < threeFibres k 0 t) ∧
      Tendsto (fun t => stress G (fun _ _ => 1) (threeFibres k) 0 t) atTop (𝓝 (6 / (5 + k))) := by
  intro G
  have h5 : 0 < 5 + k := by linarith
  have hG : ∀ c : Fin 3 → ℝ → ℝ, ∀ t,
      stress G (fun _ _ => 1) c 0 t = 1 - (c 0 t - 2 * c 1 t + c 2 t) / 6 ∧
      stress G (fun _ _ => 1) c 1 t = 1 + (c 0 t - 2 * c 1 t + c 2 t) / 3 ∧
      stress G (fun _ _ => 1) c 2 t = 1 - (c 0 t - 2 * c 1 t + c 2 t) / 6 := by
    intro c t
    simp only [G, stress, couplingOf, sectionMatrix, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> ring
  -- the bending part of the creep strains is what the stresses balance
  have hz : ∀ t, threeFibres k 0 t - 2 * threeFibres k 1 t + threeFibres k 2 t =
      -(6 * extra k t) := by
    intro t
    simp only [threeFibres, extraStrain, extra, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp
    ring
  have hexp : ∀ t, HasDerivAt (extraStrain k) (extra k t) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (-((5 + k) / 6) * t))
        (Real.exp (-((5 + k) / 6) * t) * (-((5 + k) / 6))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-((5 + k) / 6))).exp
    refine (((hasDerivAt_id t).sub ((h1.const_sub 1).div_const ((5 + k) / 6))).const_mul
      ((1 - k) / (5 + k))).congr_deriv ?_
    simp only [extra]
    field_simp
  have hst : ∀ t, stress G (fun _ _ => 1) (threeFibres k) 0 t = 1 + extra k t ∧
      stress G (fun _ _ => 1) (threeFibres k) 1 t = 1 - 2 * extra k t ∧
      stress G (fun _ _ => 1) (threeFibres k) 2 t = 1 + extra k t := by
    intro t
    obtain ⟨h0, h1, h2⟩ := hG (threeFibres k) t
    rw [h0, h1, h2, hz]
    exact ⟨by ring, by ring, by ring⟩
  have hder : ∀ i t, HasDerivAt (threeFibres k i)
      ((![1, 1, k] : Fin 3 → ℝ) i * stress G (fun _ _ => 1) (threeFibres k) i t) t := by
    intro i t
    obtain ⟨h0, h1, h2⟩ := hst t
    fin_cases i
    · change HasDerivAt (fun t => t + extraStrain k t) 
        (1 * stress G (fun _ _ => 1) (threeFibres k) 0 t) t
      rw [h0, one_mul]
      exact (hasDerivAt_id t).add (hexp t)
    · change HasDerivAt (fun t => t - 2 * extraStrain k t) 
        (1 * stress G (fun _ _ => 1) (threeFibres k) 1 t) t
      rw [h1, one_mul]
      exact (hasDerivAt_id t).sub ((hexp t).const_mul 2)
    · change HasDerivAt (fun t => k * (t + extraStrain k t)) 
        (k * stress G (fun _ _ => 1) (threeFibres k) 2 t) t
      rw [h2]
      exact ((hasDerivAt_id t).add (hexp t)).const_mul k
  refine ⟨⟨fun i t _ => (hder i t).continuousAt.continuousWithinAt,
    fun i t _ => (hder i t).hasDerivWithinAt⟩, ⟨fun i => continuousOn_id, fun i t _ => ?_⟩,
    fun t ht => ?_, ?_⟩
  · have h1 : stress G (fun _ _ => 1) (fun _ t => t) i t = 1 := by
      obtain ⟨h0, h1, h2⟩ := hG (fun _ t => t) t
      fin_cases i
      · exact h0.trans (by ring)
      · exact h1.trans (by ring)
      · exact h2.trans (by ring)
    rw [h1]
    exact (hasDerivAt_id t).hasDerivWithinAt
  · -- `1 - exp (-x) < x` for `x > 0`
    change t < t + extraStrain k t
    have hl : 0 < (5 + k) / 6 := by positivity
    have h1 := Real.add_one_lt_exp (x := -((5 + k) / 6) * t) (by
      have := mul_pos hl ht
      intro e
      linarith)
    have h2 : (1 - Real.exp (-((5 + k) / 6) * t)) / ((5 + k) / 6) < t := by
      rw [div_lt_iff₀ hl]
      linarith
    have := mul_pos (div_pos (sub_pos.2 hk1) h5) (sub_pos.2 h2)
    simp only [extraStrain]
    linarith
  · have h1 : Tendsto (fun t => Real.exp (-((5 + k) / 6) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have h2 : Tendsto (fun t => 1 + extra k t) atTop
        (𝓝 (1 + (1 - k) / (5 + k) * (1 - 0))) :=
      ((h1.const_sub 1).const_mul _).const_add 1
    have e : 6 / (5 + k) = 1 + (1 - k) / (5 + k) * (1 - 0) := by
      field_simp
      ring
    rw [e]
    exact h2.congr fun t => (hst t).1.symm

/-- The extra stress of the outer fibres in the steady state of `E3`, as a share of the applied
stress, for the creep exponent `n`. -/
noncomputable def steadyExtra (k n : ℝ) : ℝ :=
  ((2 / (1 + k)) ^ (1 / n) - 1) / (1 + 2 * (2 / (1 + k)) ^ (1 / n))

/-- **E3 (three equal fibres, any power law).** The fibres of `E2` with the creep rates `σ ^ n`,
`σ ^ n` and `k * σ ^ n`. Take the stresses `1 + x`, `1 - 2 x`, `1 + x` with `x = steadyExtra k n`.
They balance the unit tension without a moment, and the three creep rates lie on a line, so the
section stays plane and the stresses do not change. In this steady state the first fibre creeps
`(1 + x) ^ n > 1` times as fast as when all three creep at the rate `σ ^ n`. -/
theorem three_fibres_steady {k n : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hn : 0 < n) :
    let x := steadyExtra k n
    (0 < x ∧ x < 1 / 2) ∧ (1 + x) + (1 - 2 * x) + (1 + x) = 3 ∧
      -1 * (1 + x) + 0 * (1 - 2 * x) + 1 * (1 + x) = 0 ∧
      (1 + x) ^ n + k * (1 + x) ^ n = 2 * (1 - 2 * x) ^ n ∧ 1 < (1 + x) ^ n := by
  intro x
  set q := (2 / (1 + k)) ^ (1 / n) with hq
  have h1k : 0 < 1 + k := by linarith
  have hq1 : 1 < q := Real.one_lt_rpow (by rw [lt_div_iff₀ h1k]; linarith) (by positivity)
  have hx : x = (q - 1) / (1 + 2 * q) := rfl
  have hd : 0 < 1 + 2 * q := by linarith
  have h0 : 0 < x := by
    rw [hx]
    exact div_pos (by linarith) hd
  have hhalf : x < 1 / 2 := by
    rw [hx, div_lt_div_iff₀ hd (by norm_num)]
    linarith
  have hqn : q ^ n = 2 / (1 + k) := by
    rw [hq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hn.ne', Real.rpow_one]
  have e : 1 + x = q * (1 - 2 * x) := by
    rw [hx]
    field_simp
    ring
  refine ⟨⟨h0, hhalf⟩, by ring, by ring, ?_, Real.one_lt_rpow (by linarith) hn⟩
  rw [e, Real.mul_rpow (by linarith) (by linarith), hqn]
  field_simp

end Part7
