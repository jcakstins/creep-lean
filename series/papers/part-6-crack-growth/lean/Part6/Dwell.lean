module

public import Part6.Growth

/-!
# Crack growth in a dwell, bounded without a creep law

The growth load `Λ = ∫ p^q` needs the creep rate at every instant. These statements bound it by
quantities that do not.

* `W1`: for any history, `Λ ≤ w^q·T^(1−q)`, where `w = ∫ σ dε_c` is the creep work per unit
  volume and `T` the time. The bound is reached when the creep power is steady.
* `W2`, `W3`: in a relaxation dwell with elastic follow-up `Z`, the creep work is
  `Z·(σ₀² − σ(T)²)/(2E)` whatever the creep law. So the growth in one dwell has a bound that needs
  only the start stress, the modulus, the follow-up factor and the dwell time.
* `W4` to `W6` add the transient at the start of the dwell, before the crack-tip field is steady.
* `W7` to `W8a` give the growth load for Norton creep and its greatest value. They are Part I's
  results on dwell damage, read again with other exponents.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace Part6

/-- A creep power with a finite sum over time has a finite growth load, for `0 < q ≤ 1`. -/
theorem intervalIntegrable_rpow_of_le_one {p : ℝ → ℝ} {q T : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hT : 0 < T) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t) (hp : IntervalIntegrable p volume 0 T) :
    IntervalIntegrable (fun t => p t ^ q) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hp ⊢
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hp)
    (hp.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 := hp0 x (Ioc_subset_Icc_self hx)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 q)]
  simp only [Pi.add_apply]
  rcases le_total (p x) 1 with h1 | h1
  · linarith [Real.rpow_le_one hx0 h1 hq0.le]
  · have := (Real.rpow_le_rpow_of_exponent_le h1 hq1).trans_eq (Real.rpow_one (p x))
    linarith

/-- **W1 (growth load and creep work).** For any history of creep power `p ≥ 0` over the time
`T`, and `0 < q ≤ 1`,

    ∫₀ᵀ p^q dt ≤ (∫₀ᵀ p dt)^q · T^(1−q).

`∫ p dt = ∫ σ dε_c` is the creep work per unit volume. No creep law is assumed. -/
theorem growthLoad_le_work {p : ℝ → ℝ} {q T : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hT : 0 < T)
    (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t) (hp : IntervalIntegrable p volume 0 T) :
    growthLoad p q T ≤ (∫ s in (0 : ℝ)..T, p s) ^ q * T ^ (1 - q) := by
  have hpi : IntegrableOn p (Ioc 0 T) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hp
  have hae : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 0 ≤ p x :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hp0 x (Ioc_subset_Icc_self hx)
  have hpq : IntegrableOn (fun x => p x ^ q) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegrable_rpow_of_le_one hq0 hq1 hT hp0 hp)
  have hvol : (volume : Measure ℝ).real (Ioc 0 T) = T := by
    rw [Real.volume_real_Ioc_of_le hT.le, sub_zero]
  have hj := (Real.concaveOn_rpow hq0.le hq1).le_map_set_average (μ := volume) (t := Ioc 0 T)
    (f := p) (Real.continuous_rpow_const hq0.le).continuousOn isClosed_Ici
    (by simp [hT]) (by simp) hae hpi hpq
  rw [setAverage_eq, setAverage_eq, hvol, smul_eq_mul, smul_eq_mul] at hj
  unfold growthLoad
  rw [integral_of_le hT.le, integral_of_le hT.le]
  have hw : 0 ≤ ∫ x in Ioc 0 T, p x := setIntegral_nonneg_of_ae_restrict hae
  rw [Real.mul_rpow (inv_nonneg.mpr hT.le) hw, Real.inv_rpow hT.le] at hj
  have hTq : 0 < T ^ q := Real.rpow_pos_of_pos hT q
  calc ∫ x in Ioc 0 T, p x ^ q = T * (T⁻¹ * ∫ x in Ioc 0 T, p x ^ q) := by
        rw [mul_inv_cancel_left₀ hT.ne']
    _ ≤ T * ((T ^ q)⁻¹ * (∫ x in Ioc 0 T, p x) ^ q) := mul_le_mul_of_nonneg_left hj hT.le
    _ = (∫ x in Ioc 0 T, p x) ^ q * T ^ (1 - q) := by
        rw [Real.rpow_sub hT, Real.rpow_one]
        field_simp

/-- **W2 (creep work of a relaxation dwell).** The stress relaxes from `σ₀` by
`dσ/dt = −(E/Z)·ε̇(t)`, for *any* creep rate `ε̇(t)`: Norton, primary with strain hardening, or
measured. Then the creep work per unit volume is

    ∫₀ᵀ σ·ε̇ dt = Z·(σ₀² − σ(T)²)/(2E). -/
theorem relaxation_work {σ r : ℝ → ℝ} {E Z T : ℝ} (hE : 0 < E) (hZ : 0 < Z) (hT : 0 ≤ T)
    (hσ : ContinuousOn σ (Icc 0 T)) (hr : IntervalIntegrable r volume 0 T)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivWithinAt σ (-(E / Z) * r t) (Ici t) t) :
    ∫ t in (0 : ℝ)..T, σ t * r t = Z * (σ 0 ^ 2 - σ T ^ 2) / (2 * E) := by
  have hint : IntervalIntegrable (fun t => σ t * r t) volume 0 T :=
    hr.continuousOn_mul (by rwa [uIcc_of_le hT])
  have hftc := integral_eq_sub_of_hasDeriv_right_of_le hT (hσ.pow 2)
    (f' := fun t => -(2 * E / Z) * (σ t * r t)) (fun t ht => by
      have h := ((hd t ht).mono Ioi_subset_Ici_self).pow 2
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring) (hint.const_mul _)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [Pi.pow_apply] at hftc
  field_simp at hftc ⊢
  linarith

/-- **W3 (growth load of a dwell, for any creep law).** In a relaxation dwell with follow-up
factor `Z`, starting from `σ₀` and lasting `T`,

    ∫₀ᵀ (σ·ε̇)^q dt ≤ (Z·σ₀²/(2E))^q · T^(1−q),

whatever the creep law. Multiplied by the growth function this bounds the growth in one dwell. -/
theorem dwell_growthLoad_le {σ r : ℝ → ℝ} {E Z T q : ℝ} (hE : 0 < E) (hZ : 0 < Z) (hT : 0 < T)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hσ : ContinuousOn σ (Icc 0 T))
    (hr : IntervalIntegrable r volume 0 T) (hσ0 : ∀ t ∈ Icc 0 T, 0 ≤ σ t)
    (hr0 : ∀ t ∈ Icc 0 T, 0 ≤ r t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivWithinAt σ (-(E / Z) * r t) (Ici t) t) :
    growthLoad (fun t => σ t * r t) q T ≤ (Z * σ 0 ^ 2 / (2 * E)) ^ q * T ^ (1 - q) := by
  have hint : IntervalIntegrable (fun t => σ t * r t) volume 0 T :=
    hr.continuousOn_mul (by rwa [uIcc_of_le hT.le])
  have hp0 : ∀ t ∈ Icc 0 T, 0 ≤ σ t * r t := fun t ht => mul_nonneg (hσ0 t ht) (hr0 t ht)
  refine (growthLoad_le_work hq0 hq1 hT hp0 hint).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT.le _)
  refine Real.rpow_le_rpow (integral_nonneg hT.le hp0) ?_ hq0.le
  rw [relaxation_work hE hZ hT.le hσ hr hd]
  gcongr
  linarith [sq_nonneg (σ T)]

/-- **W4 (the transient adds a fixed amount).** Before the crack-tip field is steady, `C(t)`
exceeds `C*` by a term that falls as `1/t`. A transient `c/t` on top of the creep power `p` adds
at most

    c^q·T^(1−q)/(1−q)

to the growth load, for `0 < q < 1`, although the integral of the transient itself is infinite. -/
theorem growthLoad_add_transient_le {p : ℝ → ℝ} {q T c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hT : 0 < T) (hc : 0 ≤ c) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (hp : IntervalIntegrable p volume 0 T) :
    growthLoad (fun t => p t + c / t) q T
      ≤ growthLoad p q T + c ^ q * T ^ (1 - q) / (1 - q) := by
  have hpq := intervalIntegrable_rpow_of_le_one hq0 hq1.le hT hp0 hp
  have hpow : IntervalIntegrable (fun t : ℝ => c ^ q * t ^ (-q)) volume 0 T :=
    (intervalIntegrable_rpow' (by linarith)).const_mul _
  have hval : ∫ t in (0 : ℝ)..T, c ^ q * t ^ (-q) = c ^ q * T ^ (1 - q) / (1 - q) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show -q + 1 = 1 - q by ring, Real.zero_rpow (by linarith), sub_zero]
    ring
  have hpt : ∀ t ∈ Ioc 0 T, (p t + c / t) ^ q ≤ p t ^ q + c ^ q * t ^ (-q) := by
    intro t ht
    refine (Real.rpow_add_le_add_rpow (hp0 t (Ioc_subset_Icc_self ht)) (div_nonneg hc ht.1.le)
      hq0.le hq1.le).trans_eq ?_
    rw [Real.div_rpow hc ht.1.le, Real.rpow_neg ht.1.le, div_eq_mul_inv]
  have hsum := hpq.add hpow
  have hpi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hp
  have hsi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hsum
  have hint : IntegrableOn (fun t => (p t + c / t) ^ q) (Ioc 0 T) := by
    refine Integrable.mono' hsi ?_ ?_
    · have hm : AEMeasurable (fun t => p t + c / t) (volume.restrict (Ioc 0 T)) :=
        hpi.aestronglyMeasurable.aemeasurable.add (by fun_prop)
      exact (hm.pow_const q).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (add_nonneg (hp0 t (Ioc_subset_Icc_self ht)) (div_nonneg hc ht.1.le)) q)]
      exact hpt t ht
  unfold growthLoad
  rw [← hval, ← integral_add hpq hpow, integral_of_le hT.le, integral_of_le hT.le]
  exact setIntegral_mono_on hint hsi measurableSet_Ioc hpt

/-- **W5 (growth load of a dwell with the transient, for any creep law).** Take the transient
of an elastic start, `C(t) = R·σ·ε̇ + R₀·σ₀²/((n+1)·E·t)`. Here `R` is the driving length in steady
creep and `R₀` the elastic one, so that `R₀·σ₀²/E` is the elastic energy release rate at the start
of the dwell. Then

    ∫₀ᵀ C(t)^q dt ≤ (σ₀²/E)^q · T^(1−q) · [(R·Z/2)^q + R₀^q/((1−q)·(n+1)^q)].

The creep law enters only through its stress exponent `n`, in the second term. -/
theorem dwell_growthLoad_with_transient_le {σ r : ℝ → ℝ} {E Z T q n R R₀ : ℝ} (hE : 0 < E)
    (hZ : 0 < Z) (hT : 0 < T) (hq0 : 0 < q) (hq1 : q < 1) (hn : 0 < n + 1) (hR : 0 ≤ R)
    (hR₀ : 0 ≤ R₀) (hσ : ContinuousOn σ (Icc 0 T)) (hr : IntervalIntegrable r volume 0 T)
    (hσ0 : ∀ t ∈ Icc 0 T, 0 ≤ σ t) (hr0 : ∀ t ∈ Icc 0 T, 0 ≤ r t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivWithinAt σ (-(E / Z) * r t) (Ici t) t) :
    ∫ t in (0 : ℝ)..T, (R * (σ t * r t) + R₀ * σ 0 ^ 2 / ((n + 1) * E) / t) ^ q
      ≤ (σ 0 ^ 2 / E) ^ q * T ^ (1 - q)
        * ((R * Z / 2) ^ q + R₀ ^ q / ((1 - q) * (n + 1) ^ q)) := by
  have hint : IntervalIntegrable (fun t => σ t * r t) volume 0 T :=
    hr.continuousOn_mul (by rwa [uIcc_of_le hT.le])
  have hp0 : ∀ t ∈ Icc 0 T, 0 ≤ σ t * r t := fun t ht => mul_nonneg (hσ0 t ht) (hr0 t ht)
  have hG : 0 ≤ σ 0 ^ 2 / E := by positivity
  have hpow : ∀ t ∈ Icc 0 T, (R * (σ t * r t)) ^ q = R ^ q * (σ t * r t) ^ q := fun t ht =>
    Real.mul_rpow hR (hp0 t ht)
  have h1 := growthLoad_add_transient_le hq0 hq1 hT
    (c := R₀ * σ 0 ^ 2 / ((n + 1) * E)) (by positivity)
    (fun t ht => mul_nonneg hR (hp0 t ht)) (hint.const_mul R)
  have h2 := dwell_growthLoad_le hE hZ hT hq0 hq1.le hσ hr hσ0 hr0 hd
  have h3 : growthLoad (fun t => R * (σ t * r t)) q T
      = R ^ q * growthLoad (fun t => σ t * r t) q T := by
    unfold growthLoad
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    exact hpow t ht
  rw [h3] at h1
  refine (h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hR q))
    _)).trans_eq ?_
  rw [show Z * σ 0 ^ 2 / (2 * E) = σ 0 ^ 2 / E * (Z / 2) by ring,
    show R₀ * σ 0 ^ 2 / ((n + 1) * E) = σ 0 ^ 2 / E * R₀ / (n + 1) by field_simp,
    show R * Z / 2 = R * (Z / 2) by ring, Real.mul_rpow hG (by positivity),
    Real.mul_rpow hR (by positivity), Real.div_rpow (by positivity) hn.le, Real.mul_rpow hG hR₀]
  have : (1 - q) ≠ 0 := by linarith
  have := (Real.rpow_pos_of_pos hn q).ne'
  field_simp

/-- The factor of the usual interpolation, `x^(n+1)/(x^(n+1) − 1)` with `x > 1`, is at most
`1 + 1/((n+1)·(x − 1))`. -/
theorem interpolation_le_sum {x n : ℝ} (hx : 1 < x) (hn : 0 ≤ n) :
    x ^ (n + 1) / (x ^ (n + 1) - 1) ≤ 1 + 1 / ((n + 1) * (x - 1)) := by
  have hb := one_add_mul_self_le_rpow_one_add (s := x - 1) (by linarith) (p := n + 1) (by linarith)
  rw [add_sub_cancel] at hb
  have h0 : 0 < (n + 1) * (x - 1) := mul_pos (by linarith) (by linarith)
  have h1 : 0 < x ^ (n + 1) - 1 := by linarith
  have h2 : x ^ (n + 1) / (x ^ (n + 1) - 1) = 1 + 1 / (x ^ (n + 1) - 1) := by
    field_simp; ring
  rw [h2]
  gcongr
  linarith

/-- **W6 (the usual interpolation is covered).** For a steady stress `σ` and creep rate `r` after an
elastic start, `C(t)` is commonly interpolated between its short-time value `R₀·σ²/((n+1)·E·t)` and
its steady value `R·σ·r` as

    R·σ·r·x^(n+1)/(x^(n+1) − 1)   with   x = 1 + (R/R₀)·(E·r·t/σ).

The sum of the two terms, which `W5` uses, is never below it. If the two driving lengths are equal,
as in the reference stress estimate, `x` is the total strain over the elastic strain. -/
theorem interpolation_le_transient {σ r E R R₀ n t : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hE : 0 < E)
    (hR : 0 < R) (hR₀ : 0 < R₀) (hn : 0 ≤ n) (ht : 0 < t) :
    R * (σ * r) * ((1 + R / R₀ * (E * r * t / σ)) ^ (n + 1)
        / ((1 + R / R₀ * (E * r * t / σ)) ^ (n + 1) - 1))
      ≤ R * (σ * r) + R₀ * σ ^ 2 / ((n + 1) * E) / t := by
  have h0 : 0 < R / R₀ * (E * r * t / σ) := by positivity
  have h := interpolation_le_sum (x := 1 + R / R₀ * (E * r * t / σ)) (by linarith) hn
  rw [add_sub_cancel_left] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp

/-- The growth load of a Norton dwell is Part I's damage of the dwell with the exponents `1 − q`
and `q` and a ductility constant of one. -/
theorem norton_growthLoad_eq_damage {E A n Z σ₀ T q : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) :
    growthLoad (fun t => Part1.nortonRelax E A n Z σ₀ t
        * Part1.norton A n (Part1.nortonRelax E A n Z σ₀ t)) q T
      = Part1.nortonSmdeDamage E A n Z σ₀ T 1 (1 - q) q := by
  have hrate : ∀ s f : ℝ, 0 < s → 0 < f → (s * f) ^ q = f / (1 * f ^ (1 - q) * s ^ (-q)) := by
    intro s f hs hf
    rw [Real.mul_rpow hs.le hf.le, Real.rpow_neg hs.le, Real.rpow_sub hf, Real.rpow_one]
    have h1 := (Real.rpow_pos_of_pos hs q).ne'
    have h2 := (Real.rpow_pos_of_pos hf q).ne'
    field_simp
  unfold Part1.nortonSmdeDamage Part1.dwellDamage growthLoad
  apply integral_congr
  intro t ht
  rw [uIcc_of_le hT.le] at ht
  have hs := Part1.nortonRelax_pos hE hA hn hZ hσ₀ ht.1
  have hf : 0 < Part1.norton A n (Part1.nortonRelax E A n Z σ₀ t) := by
    rw [Part1.norton_of_nonneg hs.le]; exact mul_pos hA (Real.rpow_pos_of_pos hs n)
  exact hrate _ _ hs hf

/-- Part I's reference damage with these exponents is the scale of the growth load. -/
theorem dwellRefDamage_eq_scale {E Z σ₀ T q : ℝ} (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 < σ₀)
    (hT : 0 < T) :
    Part1.dwellRefDamage E Z σ₀ T 1 (1 - q) q = (Z * σ₀ ^ 2 / E) ^ q * T ^ (1 - q) := by
  unfold Part1.dwellRefDamage Part1.smde
  have hy : 0 < Z * σ₀ / E := by positivity
  rw [show Z * σ₀ / (E * T) = Z * σ₀ / E / T by field_simp,
    show Z * σ₀ ^ 2 / E = Z * σ₀ / E * σ₀ by ring, Real.div_rpow hy.le hT.le,
    Real.mul_rpow hy.le hσ₀.le, Real.rpow_neg hσ₀.le, Real.rpow_sub hy, Real.rpow_one]
  have h1 := (Real.rpow_pos_of_pos hσ₀ q).ne'
  have h2 := (Real.rpow_pos_of_pos hy q).ne'
  have h3 := (Real.rpow_pos_of_pos hT (1 - q)).ne'
  field_simp

/-- `W7` for the closed form of the stress. -/
theorem nortonRelax_growthLoad_le_worst {n q : ℝ} (hn : 1 < n) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ xstar ∈ Ioo (0 : ℝ) 1, ∀ E Z σ₀ T A : ℝ, 0 < E → 0 < Z → 0 < σ₀ → 0 < T → 0 < A →
      growthLoad (fun t => Part1.nortonRelax E A n Z σ₀ t
          * Part1.norton A n (Part1.nortonRelax E A n Z σ₀ t)) q T
        ≤ (Z * σ₀ ^ 2 / E) ^ q * T ^ (1 - q) * Part1.masterCurve n (1 - q) q xstar ∧
      (growthLoad (fun t => Part1.nortonRelax E A n Z σ₀ t
          * Part1.norton A n (Part1.nortonRelax E A n Z σ₀ t)) q T
        = (Z * σ₀ ^ 2 / E) ^ q * T ^ (1 - q) * Part1.masterCurve n (1 - q) q xstar ↔
        Part1.nortonRelax E A n Z σ₀ T = xstar * σ₀) := by
  obtain ⟨x, hx, -, -, hworst⟩ := Part1.nortonSmdeDamage_le_worst (n := n) (n₁ := 1 - q) (m₁ := q)
    hn (by linarith) (by linarith) hq0.le
  refine ⟨x, hx, fun E Z σ₀ T A hE hZ hσ₀ hT hA => ?_⟩
  have h := hworst E Z σ₀ T 1 A hE hZ hσ₀ hT one_pos hA
  rwa [← norton_growthLoad_eq_damage hE hA hn hZ hσ₀ hT,
    dwellRefDamage_eq_scale hE hZ hσ₀ hT] at h

/-- `W8` for the closed form of the stress, with the integral over the stress not yet done. -/
theorem nortonRelax_growthLoad_eq {E A n Z σ₀ T q : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) :
    growthLoad (fun t => Part1.nortonRelax E A n Z σ₀ t
        * Part1.norton A n (Part1.nortonRelax E A n Z σ₀ t)) q T
      = (Z * σ₀ ^ 2 / E) ^ q * T ^ (1 - q)
        * (((n - 1) / ((Part1.nortonRelax E A n Z σ₀ T / σ₀) ^ (1 - n) - 1)) ^ (1 - q)
          * ∫ s in (Part1.nortonRelax E A n Z σ₀ T / σ₀)..1, s ^ ((n + 1) * q - n)) := by
  have hsT := Part1.nortonRelax_pos hE hA hn hZ hσ₀ hT.le
  have hle := Part1.nortonRelax_le_start hE hA hn hZ hσ₀ hT.le
  set x := Part1.nortonRelax E A n Z σ₀ T / σ₀ with hx
  have hx0 : 0 < x := div_pos hsT hσ₀
  have hx1 : x ≤ 1 := (div_le_one hσ₀).2 hle
  rw [norton_growthLoad_eq_damage hE hA hn hZ hσ₀ hT,
    Part1.nortonSmdeDamage_eq_masterCurve hE hA hn hZ hσ₀ hT one_pos,
    dwellRefDamage_eq_scale hE hZ hσ₀ hT, ← hx]
  congr 1
  unfold Part1.masterCurve
  have hpow : 0 ≤ (x ^ (1 - n) - 1) / (n - 1) :=
    div_nonneg (sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by linarith)))
      (by linarith)
  rw [show q - n * (1 - q) = (n + 1) * q - n by ring, Real.rpow_neg hpow,
    ← Real.inv_rpow hpow, inv_div]

/-- A dwell with Norton creep has the stress of the closed form (`A1` and `A4` of Part I). -/
theorem norton_dwell_eq {E A n Z σ₀ T : ℝ} {σ : ℝ → ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (h : Part1.IsDwell E (fun _ => Z) (Part1.norton A n) σ₀ T σ) :
    EqOn σ (Part1.nortonRelax E A n Z σ₀) (Icc 0 T) :=
  Part1.dwell_unique hE (fun _ _ => hZ) (Part1.norton_strictMono hA (by linarith)).monotone h
    (Part1.nortonRelax_isDwell hE hA hn hZ hσ₀)

theorem norton_dwell_growthLoad {E A n Z σ₀ T q : ℝ} {σ : ℝ → ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (h : Part1.IsDwell E (fun _ => Z) (Part1.norton A n) σ₀ T σ) :
    growthLoad (fun t => σ t * Part1.norton A n (σ t)) q T
      = growthLoad (fun t => Part1.nortonRelax E A n Z σ₀ t
          * Part1.norton A n (Part1.nortonRelax E A n Z σ₀ t)) q T :=
  integral_congr fun t ht => by
    rw [uIcc_of_le hT.le] at ht
    simp only [norton_dwell_eq hE hA hn hZ hσ₀ h ht]

/-- **W7 (Norton creep: the worst relaxation).** For Norton creep with exponent `n > 1` and
`0 < q < 1` there is one relaxation ratio `x* ∈ (0, 1)`, set by `n` and `q` alone, with

    ∫₀ᵀ (σ·ε̇)^q dt ≤ (Z·σ₀²/E)^q · T^(1−q) · Φ(x*)

for every dwell and every creep coefficient, and equality exactly when the stress has relaxed to
`x*·σ₀` at the end of the dwell. `Φ` is Part I's master curve. The growth in a dwell therefore has
a greatest value over all creep coefficients: creep that is faster than the worst case gives less
growth. -/
theorem norton_growthLoad_le_worst {n q : ℝ} (hn : 1 < n) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ xstar ∈ Ioo (0 : ℝ) 1, ∀ (E Z σ₀ T A : ℝ) (σ : ℝ → ℝ), 0 < E → 0 < Z → 0 < σ₀ → 0 < T →
      0 < A → Part1.IsDwell E (fun _ => Z) (Part1.norton A n) σ₀ T σ →
      growthLoad (fun t => σ t * Part1.norton A n (σ t)) q T
        ≤ (Z * σ₀ ^ 2 / E) ^ q * T ^ (1 - q) * Part1.masterCurve n (1 - q) q xstar ∧
      (growthLoad (fun t => σ t * Part1.norton A n (σ t)) q T
        = (Z * σ₀ ^ 2 / E) ^ q * T ^ (1 - q) * Part1.masterCurve n (1 - q) q xstar ↔
        σ T = xstar * σ₀) := by
  obtain ⟨x, hx, hworst⟩ := nortonRelax_growthLoad_le_worst hn hq0 hq1
  refine ⟨x, hx, fun E Z σ₀ T A σ hE hZ hσ₀ hT hA h => ?_⟩
  rw [norton_dwell_growthLoad hE hA hn hZ hσ₀ hT h,
    norton_dwell_eq hE hA hn hZ hσ₀ h (right_mem_Icc.2 hT.le)]
  exact hworst E Z σ₀ T A hE hZ hσ₀ hT hA

/-- **W7a (every relaxation ratio has its creep coefficient).** For Norton creep with `n > 1` and
any ratio `0 < x < 1` there is a creep coefficient `A > 0` for which the dwell relaxes from `σ₀` to
`x·σ₀`. So the greatest value in `W7` is reached. -/
theorem norton_relaxes_to {n E Z σ₀ T x : ℝ} (hn : 1 < n) (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 < σ₀)
    (hT : 0 < T) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ A > 0, ∃ σ : ℝ → ℝ, Part1.IsDwell E (fun _ => Z) (Part1.norton A n) σ₀ T σ ∧
      σ T = x * σ₀ := by
  have hn1 : 0 < n - 1 := by linarith
  have hu : 0 < x ^ (1 - n) - 1 :=
    sub_pos.2 (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx0 hx1 (by linarith))
  have hs : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
  have hA : 0 < Z * (x ^ (1 - n) - 1) * σ₀ ^ (1 - n) / ((n - 1) * E * T) := by positivity
  refine ⟨_, hA, _, Part1.nortonRelax_isDwell hE hA hn hZ hσ₀, ?_⟩
  unfold Part1.nortonRelax
  rw [show σ₀ ^ (1 - n) + (n - 1) * (E * (Z * (x ^ (1 - n) - 1) * σ₀ ^ (1 - n)
      / ((n - 1) * E * T)) / Z) * T = x ^ (1 - n) * σ₀ ^ (1 - n) by field_simp; ring,
    ← Real.mul_rpow hx0.le hσ₀.le, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by linarith), Real.rpow_one]

/-- **W8 (Norton creep: the growth load at every relaxation).** Let the stress `σ` relax from `σ₀`
to `x·σ₀` in the dwell, by Norton creep with exponent `n > 1`. With `μ = (n + 1)·q − n + 1 ≠ 0`,

    ∫₀ᵀ (σ·ε̇)^q dt = (Z·σ₀²/E)^q · T^(1−q) · ((n − 1)/(x^(1−n) − 1))^(1−q) · (1 − x^μ)/μ.

The creep coefficient enters only through `x`. -/
theorem norton_growthLoad_eq {E A n Z σ₀ T q : ℝ} {σ : ℝ → ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hμ : (n + 1) * q - n + 1 ≠ 0)
    (h : Part1.IsDwell E (fun _ => Z) (Part1.norton A n) σ₀ T σ) :
    growthLoad (fun t => σ t * Part1.norton A n (σ t)) q T
      = (Z * σ₀ ^ 2 / E) ^ q * T ^ (1 - q)
        * (((n - 1) / ((σ T / σ₀) ^ (1 - n) - 1)) ^ (1 - q)
          * ((1 - (σ T / σ₀) ^ ((n + 1) * q - n + 1)) / ((n + 1) * q - n + 1))) := by
  have hsT := Part1.nortonRelax_pos hE hA hn hZ hσ₀ hT.le
  have hle := Part1.nortonRelax_le_start hE hA hn hZ hσ₀ hT.le
  rw [norton_dwell_growthLoad hE hA hn hZ hσ₀ hT h,
    norton_dwell_eq hE hA hn hZ hσ₀ h (right_mem_Icc.2 hT.le),
    nortonRelax_growthLoad_eq hE hA hn hZ hσ₀ hT, integral_rpow (Or.inr ⟨fun h => hμ (by linarith),
      notMem_uIcc_of_lt (div_pos hsT hσ₀) one_pos⟩), Real.one_rpow]

/-- **W8a (the exponent left out in `W8`).** For `μ = (n + 1)·q − n + 1 = 0` the last factor of
`W8` is `−ln x`, with `x` the end stress over the start stress. -/
theorem norton_growthLoad_eq_log {E A n Z σ₀ T q : ℝ} {σ : ℝ → ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hμ : (n + 1) * q - n + 1 = 0)
    (h : Part1.IsDwell E (fun _ => Z) (Part1.norton A n) σ₀ T σ) :
    growthLoad (fun t => σ t * Part1.norton A n (σ t)) q T
      = (Z * σ₀ ^ 2 / E) ^ q * T ^ (1 - q)
        * (((n - 1) / ((σ T / σ₀) ^ (1 - n) - 1)) ^ (1 - q) * -Real.log (σ T / σ₀)) := by
  have hsT := Part1.nortonRelax_pos hE hA hn hZ hσ₀ hT.le
  rw [norton_dwell_growthLoad hE hA hn hZ hσ₀ hT h,
    norton_dwell_eq hE hA hn hZ hσ₀ h (right_mem_Icc.2 hT.le),
    nortonRelax_growthLoad_eq hE hA hn hZ hσ₀ hT, show (n + 1) * q - n = -1 by linarith]
  simp only [Real.rpow_neg_one]
  rw [integral_inv_of_pos (div_pos hsT hσ₀) one_pos, one_div, Real.log_inv]

end Part6
