module

public import Part7.Example.Mesh
public import Part7.LockedIn
public import Part8.GrowingMetal

/-!
# Relations for the chapter on a band of creep rates

The theorems of the chapter are in `part-7-bounding-creep-data` and `part-8-growing-layer`. This file
proves the closed forms that its pages print beside them: the bar for which the bound of a trial
solution is exact, the mean damage of a structure of bars under a steady load, a held bar with a
short region that creeps, and the work put into a bar whose stiffness grows without stress.
-/

@[expose] public section

open Set MeasureTheory Part7

namespace CreepBandNotes

/-- **A bar for which the bound is exact.** The bar has the steady stress `q`. At the stress `x ≥ 0`
it creeps at a rate between `A x / F` and `A F x`. The trial has the stress `q + k` and creeps at the
rate `A F (q - k)`, with `q (F - 1) / (F + 1) ≤ k ≤ q`. Then its least gap is `A F k²`. The bound on
the strain at the time `T`, which is the strain of the trial less `k / E` plus the gap times `T / k`,
is the strain of the bar that creeps fastest. -/
theorem exact_bar {E A F q k T : ℝ} (hA : 0 ≤ A) (hF : 1 ≤ F) (hk : 0 < k)
    (hk1 : q * (F - 1) / (F + 1) ≤ k) (hk2 : k ≤ q) :
    IsLeast {Φ | GapLE {p : ℝ × ℝ | 0 ≤ p.1 ∧ A * p.1 / F ≤ p.2 ∧ p.2 ≤ A * F * p.1}
      (q + k) (A * F * (q - k)) Φ} (A * F * k ^ 2) ∧
    (q + k) / E + A * F * (q - k) * T - k / E + T * (A * F * k ^ 2) / k
      = q / E + A * F * q * T := by
  have hF0 : 0 < F := by linarith
  have hk3 : q * (F - 1) ≤ k * (F + 1) := (div_le_iff₀ (by linarith)).1 hk1
  refine ⟨⟨?_, ?_⟩, by field_simp; ring⟩
  · rintro ⟨x, y⟩ ⟨hx, h1, h2⟩
    simp only [RCLike.inner_apply, conj_trivial] at h1 h2 ⊢
    rcases le_total x (q + k) with h | h
    · have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h)
      nlinarith [mul_nonneg (mul_nonneg hA hF0.le) (sq_nonneg (x - q))]
    · have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h)
      have h4 : A * x / F * (x - (q + k)) = A / F * (x * (x - (q + k))) := by ring
      have h5 : A * F * k ^ 2 - (A * F * (q - k) - A * x / F) * (x - (q + k))
          = A / F * ((F * k - (x - (q + k)) / 1) ^ 2
            + (x - (q + k)) * (2 * F * k + (q + k) - F ^ 2 * (q - k))) := by
        field_simp
        ring
      have h6 : 0 ≤ 2 * F * k + (q + k) - F ^ 2 * (q - k) := by nlinarith
      have h7 := mul_nonneg (div_nonneg hA hF0.le)
        (add_nonneg (sq_nonneg (F * k - (x - (q + k)) / 1)) (mul_nonneg (sub_nonneg.2 h) h6))
      nlinarith
  · intro Φ hΦ
    have hq : 0 ≤ q := by linarith
    have h1 := hΦ (q, A * F * q) ⟨hq, by
      rw [div_le_iff₀ hF0]; nlinarith [mul_nonneg hA hq, mul_self_nonneg (F - 1)], le_rfl⟩
    simp only [RCLike.inner_apply, conj_trivial] at h1
    nlinarith

/-- **Mean damage of bars under a steady load.** A structure of bars has points with one stress each,
whose shares of the volume add up to 1. Load and thermal strains are steady. The uniform stress `P` is
in equilibrium with the load. At every point the creep rate `r` has the direction of the stress and is
at most `A |σ|^n` with `n ≥ 1`. The ductility is at least `δ`. Then the mean damage in the time `T` is
at most that of the uniform stress, plus `n / (P δ)` times the elastic energy of the difference
between the initial stress and the uniform one. -/
theorem steady_damage {ι U : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] {B : Solid ι U ℝ}
    {Q : U →ₗ[ℝ] ℝ} {m : ι → ℝ} {T A P n δ : ℝ} {u : ℝ → U} {σ c r : ι → ℝ → ℝ} (hT : 0 < T)
    (hA : 0 ≤ A) (hP : 0 < P) (hn : 1 ≤ n) (hδ : 0 < δ) (hφ : ∑ i, B.φ i = 1)
    (h : B.IsRun (fun _ => Q) (fun i _ => m i) T u σ c r) (hPQ : B.Balances (fun _ => P) Q)
    (hr : ∀ i, ∀ t ∈ Ioo 0 T, 0 ≤ σ i t * r i t ∧ |r i t| ≤ A * |σ i t| ^ n)
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * (‖r i t‖ / δ)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * (‖r i t‖ / δ)
      ≤ T * (A * P ^ n / δ) + n / (P * δ) * B.energy fun i => σ i 0 - P := by
  have hk : 0 < P * δ / n := by positivity
  have h1 := harm_le_of_balanced (B := B) (Q := Q) (m := m) (α := fun _ _ => (0 : ℝ))
    (b := fun _ _ => 0) (a := fun _ _ => 0) (r := r) (c := c) (u := u) (σ := σ)
    (M := fun _ => {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ |p.2| ≤ A * |p.1| ^ n})
    (g := fun _ _ y => ‖y‖ / δ) (σ' := fun _ => P)
    (Φ := fun _ => P * δ / n * (A * P ^ n / δ)) hT hk (by simpa using h)
    (fun _ => continuousOn_const) (fun _ t _ => hasDerivWithinAt_const t _ _) hr (by simp) hPQ
    (fun _ => (Part8.steady_bar (M := {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ |p.2| ≤ A * |p.1| ^ n})
      hA hP hn hδ (fun _ hp => hp) ⟨by positivity, by
      rw [abs_of_nonneg (by positivity : 0 ≤ A * P ^ n), abs_of_pos hP]⟩).1) hg
  refine h1.trans_eq ?_
  rw [← Finset.sum_mul, hφ]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Finset.sum_const_zero, add_zero]
  field_simp

/-- **A held bar with a short region that creeps.** The region has the length `l` and the area `a`,
the rest of the bar the length `L` and the area `b`, and both the modulus `E`. The region has the
stress `s` and the creep strain `c`, and the rest, which does not creep, the stress `a s / b`. The ends
of the bar are fixed, and the region had the stress `s₀` before it crept. Then with the follow-up
`Z = 1 + a L / (b l)` the creep strain is `Z (s₀ - s) / E`, and the elastic energy of the bar is
`Z s² / (2 E)` times the volume of the region. -/
theorem short_region {E a b l L s s₀ c : ℝ} (hE : E ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0)
    (held : l * (s / E + c) + L * (a * s / b / E) = l * (s₀ / E) + L * (a * s₀ / b / E)) :
    c = (1 + a * L / (b * l)) * (s₀ - s) / E ∧
    (a * l * (s ^ 2 / E) + b * L * ((a * s / b) ^ 2 / E)) / 2
      = a * l * ((1 + a * L / (b * l)) * s ^ 2 / (2 * E)) := by
  constructor
  · field_simp at held ⊢
    linear_combination held
  · field_simp

/-- The creep strain at the time `t` of a region with the follow-up `Z`, the initial stress `s₀` and
the Norton law `A s^n`. -/
noncomputable def relaxing (E A n Z s₀ t : ℝ) : ℝ :=
  Z * s₀ / E * (1 - (1 + (n - 1) / Z * (A * E * s₀ ^ (n - 1) * t)) ^ (-(1 / (n - 1))))

/-- **Creep strain of a stress that relaxes.** With the follow-up `Z` the stress is `s₀ - E c / Z` at
the creep strain `c`. The creep strain `relaxing` starts from zero and grows at the rate of the Norton
law at this stress. -/
theorem relaxing_rate {E A n Z s₀ t : ℝ} (hE : 0 < E) (hA : 0 ≤ A) (hn : 1 < n) (hZ : 0 < Z)
    (hs : 0 < s₀) (ht : 0 ≤ t) :
    relaxing E A n Z s₀ 0 = 0 ∧
    HasDerivAt (relaxing E A n Z s₀) (A * (s₀ - E * relaxing E A n Z s₀ t / Z) ^ n) t := by
  have hn1 : 0 < n - 1 := by linarith
  refine ⟨by simp [relaxing], ?_⟩
  set b := 1 + (n - 1) / Z * (A * E * s₀ ^ (n - 1) * t) with hb
  have hb0 : 0 < b := by positivity
  have h1 : HasDerivAt (fun t => 1 + (n - 1) / Z * (A * E * s₀ ^ (n - 1) * t))
      ((n - 1) / Z * (A * E * s₀ ^ (n - 1))) t := by
    simpa using (((hasDerivAt_id t).const_mul (A * E * s₀ ^ (n - 1))).const_mul
      ((n - 1) / Z)).const_add 1
  have h2 := ((h1.rpow_const (p := -(1 / (n - 1))) (Or.inl hb0.ne')).const_sub 1).const_mul
    (Z * s₀ / E)
  have h3 : s₀ - E * relaxing E A n Z s₀ t / Z = s₀ * b ^ (-(1 / (n - 1))) := by
    rw [relaxing, ← hb]
    field_simp
    ring
  have h4 : (b ^ (-(1 / (n - 1)))) ^ n = b ^ (-(1 / (n - 1)) - 1) := by
    rw [← Real.rpow_mul hb0.le]
    congr 1
    field_simp
    ring
  have h5 : s₀ ^ n = s₀ * s₀ ^ (n - 1) := by
    rw [← Real.rpow_one_add' hs.le (by linarith)]
    ring_nf
  rw [h3, Real.mul_rpow hs.le (by positivity), h4, h5]
  refine h2.congr_deriv ?_
  rw [← hb]
  field_simp

/-- **New stiffness that forms without stress.** A bar is strained to `x` with the modulus `E`. Its
modulus then grows to `E'`, without a change of stress. The bar is unloaded with the modulus `E'` until
its stress is zero. The work put in over the cycle is not negative. -/
theorem rate_form {E E' x : ℝ} (hE : 0 < E) (hE' : E ≤ E') :
    (∫ y in (0 : ℝ)..x, E * y) + (∫ y in x..(x - E * x / E'), (E * x + E' * (y - x)))
      = E * x ^ 2 / 2 * (1 - E / E') ∧
    0 ≤ E * x ^ 2 / 2 * (1 - E / E') := by
  have h0 : 0 < E' := by linarith
  constructor
  · rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_add (by simp)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp),
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    ring
  · exact mul_nonneg (by positivity) (sub_nonneg.2 ((div_le_one h0).2 hE'))

end CreepBandNotes

/-! ### Cases with numbers -/

namespace CreepBandNotes.Example

open Part7.Example (bars)

/-- Scatter factor 2, stress 1, `A = 1`. The choice `k = 1/2` is allowed, and the least gap is 1/2. -/
theorem exact_bar_applies :
    IsLeast {Φ | GapLE {p : ℝ × ℝ | 0 ≤ p.1 ∧ 1 * p.1 / 2 ≤ p.2 ∧ p.2 ≤ 1 * 2 * p.1}
      (1 + 1 / 2) (1 * 2 * (1 - 1 / 2)) Φ} (1 / 2) := by
  have h := (exact_bar (E := 1) (A := 1) (F := 2) (q := 1) (k := 1 / 2) (T := 1) zero_le_one
    one_le_two (by norm_num) (by norm_num) (by norm_num)).1
  convert h using 1
  norm_num

/-- The initial excess of the stress of each bar over the uniform stress 1. -/
noncomputable def excess : Fin 2 → ℝ := ![1 / 2, -1 / 2]

/-- The two bars creep at a rate equal to the stress, and start with the stresses 3/2 and 1/2. All
conditions of `steady_damage` hold. With the ductility 1/2 the mean damage in the time 1 is at most
`2 + 1/4`. -/
theorem steady_damage_applies :
    ∫ t in (0 : ℝ)..1, ∑ i, bars.φ i * (‖1 + excess i * Real.exp (-t)‖ / (1 / 2))
      ≤ 2 + 1 / 4 := by
  have hp (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 1 + excess i * Real.exp (-t) := by
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-t)
    fin_cases i <;> simp [excess] <;> linarith
  have hrun : bars.IsRun (fun _ => LinearMap.id) (fun i _ => -excess i) 1 (fun t => 1 + t)
      (fun i t => 1 + excess i * Real.exp (-t)) (fun i t => t + excess i * (1 - Real.exp (-t)))
      fun i t => 1 + excess i * Real.exp (-t) :=
    { equil := fun t _ v => by
        simp [bars, excess, Fin.sum_univ_two]
        ring
      compat := fun i t _ => by
        simp [bars]
        ring
      cont := fun i => by fun_prop
      rate := fun i t _ => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        have h2 := (hasDerivAt_id t).add ((h1.const_sub 1).const_mul (excess i))
        refine (h2.congr_deriv ?_).hasDerivWithinAt
        ring }
  have h := steady_damage (B := bars) (A := 1) (P := 1) (n := 1) (δ := 1 / 2) one_pos zero_le_one
    one_pos le_rfl (by norm_num) (by simp [bars]) hrun (fun v => by simp [bars])
    (fun i t ht => ⟨mul_self_nonneg _, by simp⟩) (by
      apply Continuous.integrableOn_Icc
      fun_prop)
  refine h.trans_eq ?_
  simp [Solid.energy, bars, excess, Fin.sum_univ_two]
  norm_num

/-- A region of the length 1 and a rest of the length 2 with twice the area. The follow-up is 2. -/
theorem short_region_applies :
    (1 : ℝ) / 2 = (1 + 1 * 2 / (2 * 1)) * (1 - 3 / 4) / 1 :=
  (short_region (E := 1) (a := 1) (b := 2) (l := 1) (L := 2) (s := 3 / 4) (s₀ := 1) (c := 1 / 2)
    one_ne_zero two_ne_zero one_ne_zero (by norm_num)).1

/-- The exponent 2, the follow-up 1 and the unit for all others: the creep strain at the time 1 is
one half. -/
theorem relaxing_applies : relaxing 1 1 2 1 1 1 = 1 / 2 := by
  norm_num [relaxing, Real.rpow_neg_one]

/-- The modulus doubles at the strain 1. The work put in is one quarter. -/
theorem rate_form_applies :
    (∫ y in (0 : ℝ)..1, (1 : ℝ) * y) + (∫ y in (1 : ℝ)..(1 - 1 * 1 / 2), (1 * 1 + 2 * (y - 1)))
      = 1 / 4 := by
  rw [(rate_form (E := 1) (E' := 2) (x := 1) one_pos one_le_two).1]
  norm_num

end CreepBandNotes.Example
