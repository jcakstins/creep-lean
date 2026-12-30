import Part6

/-!
# Steps that the article on crack growth adds to Part VI

The article draws conclusions from the theorems of Part VI that are not stated there: a deeper
crack at the start is conservative, a lower bound on the growth function from bounds on the driving
length and the ductility, the bound for a dwell of which the final stress is known, the sum over
equal dwells, and the change of the growth rate at the edge of the layer. Further steps concern the
stress state: the equivalent strain rate does not change if the strain rate along the crack front
changes its sign, the driving length of deep equal cracks in uniaxial tension, the creep rate in
plane strain, the dwell of a wall that is strained in two directions, and the coefficient of the
transient for primary creep.
-/

open Set MeasureTheory intervalIntegral

namespace Journal

/-- **A greater initial depth is conservative.** Two cracks grow in one material. The first starts
no deeper than the second and has no more growth load. It is then never the deeper one. -/
theorem depth_mono_start {g p₁ p₂ a₁ a₂ : ℝ → ℝ} {q x₁ x₂ T₁ T₂ l u : ℝ}
    (hg : Part6.IsGrowthProfile g l u) (hx : x₁ ≤ x₂)
    (hp₁0 : ∀ t ∈ Icc 0 T₁, 0 ≤ p₁ t) (hp₂0 : ∀ t ∈ Icc 0 T₂, 0 ≤ p₂ t)
    (hp₁ : IntervalIntegrable (fun s => p₁ s ^ q) volume 0 T₁)
    (hp₂ : IntervalIntegrable (fun s => p₂ s ^ q) volume 0 T₂)
    (h₁ : Part6.IsGrowth g p₁ q x₁ T₁ a₁) (h₂ : Part6.IsGrowth g p₂ q x₂ T₂ a₂)
    (hm₁ : ∀ t ∈ Icc 0 T₁, a₁ t ∈ Icc l u) (hm₂ : ∀ t ∈ Icc 0 T₂, a₂ t ∈ Icc l u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T₁) (ht₂ : t₂ ∈ Icc 0 T₂)
    (hload : Part6.growthLoad p₁ q t₁ ≤ Part6.growthLoad p₂ q t₂) : a₁ t₁ ≤ a₂ t₂ := by
  have h01 : x₁ ∈ Icc l u := h₁.init ▸ hm₁ 0 ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have h02 : x₂ ∈ Icc l u := h₂.init ▸ hm₂ 0 ⟨le_rfl, ht₂.1.trans ht₂.2⟩
  by_contra hlt
  have h1 := Part6.resistance_lt hg h02 (hm₂ t₂ ht₂) (hm₁ t₁ ht₁) (not_le.mp hlt)
  rw [Part6.resistance_eq_growthLoad hg hp₂0 hp₂ h₂ hm₂ ht₂] at h1
  have h2 := Part6.resistance_eq_growthLoad hg hp₁0 hp₁ h₁ hm₁ ht₁
  have hsplit : Part6.resistance g x₁ (a₁ t₁)
      = Part6.resistance g x₁ x₂ + Part6.resistance g x₂ (a₁ t₁) :=
    (integral_add_adjacent_intervals (hg.integrable h01 h02)
      (hg.integrable h02 (hm₁ t₁ ht₁))).symm
  have h0 : 0 ≤ Part6.resistance g x₁ x₂ := integral_nonneg hx fun s hs =>
    (inv_pos.mpr (hg.pos s ⟨h01.1.trans hs.1, hs.2.trans h02.2⟩)).le
  linarith

/-- **Lower bound on the growth function.** Where the driving length is at least `Rmin > 0` and
the ductility is positive and at most `εmax`, the growth function is at least `D·Rmin^q/εmax`,
which is positive. This is the number `m` of the statement on passage (`Part6.depth_passes`). -/
theorem growthFunction_ge {D q Rmin εmax a : ℝ} {R εf : ℝ → ℝ} (hD : 0 < D) (hq : 0 ≤ q)
    (hRmin : 0 < Rmin) (hR : Rmin ≤ R a) (hε : 0 < εf a) (hεmax : εf a ≤ εmax) :
    0 < D * Rmin ^ q / εmax ∧ D * Rmin ^ q / εmax ≤ Part6.growthFunction D q R εf a := by
  have hm : 0 < D * Rmin ^ q := mul_pos hD (Real.rpow_pos_of_pos hRmin q)
  refine ⟨div_pos hm (hε.trans_le hεmax), ?_⟩
  exact div_le_div₀ (hm.le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hRmin.le hR hq) hD.le))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRmin.le hR hq) hD.le) hε hεmax

/-- **Dwell with a known final stress.** The bound on the growth load of a relaxation dwell holds
with `σ₀² − σ(T)²` in place of `σ₀²`, whatever the creep law. -/
theorem dwell_growthLoad_le_of_end {σ r : ℝ → ℝ} {E Z T q : ℝ} (hE : 0 < E) (hZ : 0 < Z)
    (hT : 0 < T) (hq0 : 0 < q) (hq1 : q ≤ 1) (hσ : ContinuousOn σ (Icc 0 T))
    (hr : IntervalIntegrable r volume 0 T) (hσ0 : ∀ t ∈ Icc 0 T, 0 ≤ σ t)
    (hr0 : ∀ t ∈ Icc 0 T, 0 ≤ r t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivWithinAt σ (-(E / Z) * r t) (Ici t) t) :
    Part6.growthLoad (fun t => σ t * r t) q T
      ≤ (Z * (σ 0 ^ 2 - σ T ^ 2) / (2 * E)) ^ q * T ^ (1 - q) := by
  have hint : IntervalIntegrable (fun t => σ t * r t) volume 0 T :=
    hr.continuousOn_mul (by rwa [uIcc_of_le hT.le])
  have hp0 : ∀ t ∈ Icc 0 T, 0 ≤ σ t * r t := fun t ht => mul_nonneg (hσ0 t ht) (hr0 t ht)
  rw [← Part6.relaxation_work hE hZ hT.le hσ hr hd]
  exact Part6.growthLoad_le_work hq0 hq1 hT hp0 hint

/-- **Equal dwells.** `N` dwells that start at the stress `σ₀` and last `T`, each with its own
creep rate, have together at most `N` times the bound of one dwell. -/
theorem dwells_growthLoad_le {N : ℕ} {σ r : Fin N → ℝ → ℝ} {E Z T q σ₀ : ℝ} (hE : 0 < E)
    (hZ : 0 < Z) (hT : 0 < T) (hq0 : 0 < q) (hq1 : q ≤ 1) (hstart : ∀ i, σ i 0 = σ₀)
    (hσ : ∀ i, ContinuousOn (σ i) (Icc 0 T)) (hr : ∀ i, IntervalIntegrable (r i) volume 0 T)
    (hσ0 : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ σ i t) (hr0 : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ r i t)
    (hd : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (σ i) (-(E / Z) * r i t) (Ici t) t) :
    ∑ i, Part6.growthLoad (fun t => σ i t * r i t) q T
      ≤ N * ((Z * σ₀ ^ 2 / (2 * E)) ^ q * T ^ (1 - q)) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Part6.growthLoad (fun t => σ i t * r i t) q T
        ≤ (Z * σ₀ ^ 2 / (2 * E)) ^ q * T ^ (1 - q) := fun i _ => by
    have := Part6.dwell_growthLoad_le hE hZ hT hq0 hq1 (hσ i) (hr i) (hσ0 i) (hr0 i) (hd i)
    rwa [hstart i] at this
  simpa using Finset.sum_le_card_nsmul _ _ _ h

/-- **Growth rate at the edge of the layer.** Just before the edge the driving length is `M·R` and
the ductility that of the layer. Just behind it they are `R` and the ductility of the bulk. At one
creep power of the bulk the growth function falls by the factor `M^q·(εB/εL)`. -/
theorem growth_at_edge {D q M R εL εB : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (hR : 0 < R) (hL : 0 < εL)
    (hB : 0 < εB) (a : ℝ) :
    Part6.growthFunction D q (fun _ => M * R) (fun _ => εL) a
      = M ^ q * (εB / εL) * Part6.growthFunction D q (fun _ => R) (fun _ => εB) a := by
  unfold Part6.growthFunction
  rw [Real.mul_rpow hM hR.le]
  field_simp

/-! ## The stress state

The strain rate `z` along the front of a long crack is uniform. The material is incompressible.
Then the strain rates `x` and `y` in the plane across the front are `-m - z/2` and `m - z/2`, where
`m` is half of their difference, and `g` is the shear rate. -/

/-- Square of the von Mises equivalent strain rate, for an incompressible material. -/
noncomputable def equivalentRateSq (x y z g : ℝ) : ℝ :=
  2 / 3 * (x ^ 2 + y ^ 2 + z ^ 2 + g ^ 2 / 2)

/-- **The sign of the strain rate along the front has no influence.** At the same `m` and `g` the
equivalent strain rate, and with it the energy density of a creep law of the von Mises type, is
the same for `z` and `-z`. Uniaxial tension (`y = 1`, `z = -1/2`) and equibiaxial tension (`y =
1/2`, `z = 1/2`) have one `m` and opposite `z`. -/
theorem equivalentRateSq_neg_along (m z g : ℝ) :
    equivalentRateSq (-m - z / 2) (m - z / 2) z g
      = equivalentRateSq (-m - -z / 2) (m - -z / 2) (-z) g := by
  unfold equivalentRateSq
  ring

/-- The two states of tension that `equivalentRateSq_neg_along` joins: `m = 3/4` in both. -/
theorem uniaxial_and_equibiaxial :
    ((-(3 / 4) - (-(1 / 2)) / 2 : ℝ) = -(1 / 2) ∧ (3 / 4 - (-(1 / 2)) / 2 : ℝ) = 1) ∧
      ((-(3 / 4) - (1 / 2) / 2 : ℝ) = -1 ∧ (3 / 4 - (1 / 2) / 2 : ℝ) = 1 / 2) := by
  norm_num

/-- **Deep equal cracks in uniaxial tension.** A power-law material has the stress `S·r^(1/n)` and
the energy density `n/(n+1)·S·r^(1+1/n)` at the equivalent strain rate `r`. Far from the cracks
this rate is `r`. In the strip between two cracks only the strain rate `r/2` along the front
remains. The energy released for each unit of area, over the creep power `S·r^(1/n)·r`, is the
driving length over the spacing. -/
theorem strip_limit_uniaxial {n S r : ℝ} (hn : 0 < n) (hS : 0 < S) (hr : 0 < r) :
    (n / (n + 1) * (S * r ^ (1 + 1 / n)) - n / (n + 1) * (S * (r / 2) ^ (1 + 1 / n)))
        / (S * r ^ (1 / n) * r)
      = n / (n + 1) * (1 - (1 / 2 : ℝ) ^ (1 + 1 / n)) := by
  have h1 : r ^ (1 + 1 / n) = r ^ (1 / n) * r := by
    rw [add_comm, Real.rpow_add hr, Real.rpow_one]
  have h2 : (r / 2) ^ (1 + 1 / n) = r ^ (1 / n) * r * (1 / 2 : ℝ) ^ (1 + 1 / n) := by
    rw [div_eq_mul_one_div, Real.mul_rpow hr.le (by norm_num), h1]
  have hp : 0 < r ^ (1 / n) := Real.rpow_pos_of_pos hr _
  have hn1 : n + 1 ≠ 0 := by positivity
  rw [h1, h2]
  field_simp

/-- **A crack in a wall that is strained equally in both directions.** The elastic strain across
the crack is `(σ - ν σ)/E₀`, so the modulus of Theorem 3 is `E₀/(1 - ν)`. The driving length is
twice that of a bar. The bound without the transient is then `(2 (1 - ν))^q` times that of a bar.
-/
theorem wall_over_bar {E₀ ν R Z σ₀ T q : ℝ} (hE : 0 < E₀) (hν : ν < 1) (hR : 0 < R) (hZ : 0 < Z)
    (hσ : 0 < σ₀) (hT : 0 < T) :
    (∀ σ : ℝ, (σ - ν * σ) / E₀ = σ / (E₀ / (1 - ν))) ∧
      (2 * R) ^ q * ((Z * σ₀ ^ 2 / (2 * (E₀ / (1 - ν)))) ^ q * T ^ (1 - q))
          / (R ^ q * ((Z * σ₀ ^ 2 / (2 * E₀)) ^ q * T ^ (1 - q)))
        = (2 * (1 - ν)) ^ q := by
  have h1 : 0 < 1 - ν := sub_pos.2 hν
  refine ⟨fun σ => by field_simp, ?_⟩
  have h2 : Z * σ₀ ^ 2 / (2 * (E₀ / (1 - ν))) = Z * σ₀ ^ 2 / (2 * E₀) * (1 - ν) := by field_simp
  have h3 : 0 < Z * σ₀ ^ 2 / (2 * E₀) := by positivity
  rw [h2, Real.mul_rpow h3.le h1.le, Real.mul_rpow two_pos.le hR.le, Real.mul_rpow two_pos.le h1.le]
  have := Real.rpow_pos_of_pos h3 q
  have := Real.rpow_pos_of_pos hR q
  have := Real.rpow_pos_of_pos hT (1 - q)
  field_simp

/-- **Creep rate across a crack in plane strain.** With the stress `σ` across the crack and no
strain rate along its front, the stress along the front is `σ/2` and the von Mises stress `√3/2
σ`. The creep rate `3/2 A σₑ^(n-1) s`, with the deviatoric stress `s = σ/2` across the crack, is
`(√3/2)^(n+1)` times that of a bar at the same stress. -/
theorem plane_strain_rate {A n σ : ℝ} (hσ : 0 < σ) :
    (σ - σ / 2) ^ 2 / 2 + (σ / 2) ^ 2 / 2 + σ ^ 2 / 2 = (√3 / 2 * σ) ^ 2 ∧
      σ - (σ + σ / 2 + 0) / 3 = σ / 2 ∧
      3 / 2 * A * (√3 / 2 * σ) ^ (n - 1) * (σ / 2) = (√3 / 2) ^ (n + 1) * (A * σ ^ n) := by
  have h3 : (√3 / 2 : ℝ) ^ (2 : ℝ) = 3 / 4 := by
    rw [Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : (0 : ℝ) < √3 / 2 := by positivity
  refine ⟨?_, by ring, ?_⟩
  · rw [mul_pow, div_pow √3, Real.sq_sqrt (by norm_num)]
    ring
  · have h1 : (√3 / 2 : ℝ) ^ (n + 1) = (√3 / 2) ^ (n - 1) * (3 / 4) := by
      rw [← h3, ← Real.rpow_add hs]
      ring_nf
    have h2 : σ ^ n = σ ^ (n - 1) * σ := by
      rw [← Real.rpow_add_one hσ.ne']
      ring_nf
    rw [Real.mul_rpow hs.le hσ.le, h1, h2]
    ring

/-- **Coefficient of the transient for primary creep.** Near the tip the creep strain is `e = B
t^p s^m` and the product of stress and strain has the constant value `J` of the elastic start. The
product of stress and creep rate is then `p/(m+1) · J/t`. For secondary creep, `p = 1`, this is
the known `J/((m+1) t)`. -/
theorem transient_coefficient {B J m p t : ℝ} {s e : ℝ → ℝ} (hB : 0 < B) (hJ : 0 < J) (hm : 0 < m)
    (ht : 0 < t) (hs : ∀ x, 0 < x → 0 < s x) (he : ∀ x, 0 < x → e x = B * x ^ p * s x ^ m)
    (hse : ∀ x, 0 < x → s x * e x = J) :
    ∃ r, HasDerivAt e r t ∧ s t * r = p / (m + 1) * (J / t) := by
  have hm1 : m + 1 ≠ 0 := by positivity
  have h1 : ∀ x, 0 < x → e x = B ^ (1 / (m + 1)) * J ^ (m / (m + 1)) * x ^ (p / (m + 1)) := by
    intro x hx
    have hsx := hs x hx
    have hex : 0 < e x := by
      rw [he x hx]
      have := Real.rpow_pos_of_pos hx p
      have := Real.rpow_pos_of_pos hsx m
      positivity
    have h2 : s x = J / e x := by rw [← hse x hx, mul_div_assoc, div_self hex.ne', mul_one]
    have h3 : e x ^ (m + 1) = B * x ^ p * J ^ m := by
      have h4 := he x hx
      rw [h2, Real.div_rpow hJ.le hex.le] at h4
      have h5 := Real.rpow_pos_of_pos hex m
      rw [Real.rpow_add_one hex.ne']
      field_simp at h4
      linarith
    have hxp := Real.rpow_pos_of_pos hx p
    calc e x = (e x ^ (m + 1)) ^ (1 / (m + 1)) := by
          rw [← Real.rpow_mul hex.le, mul_one_div_cancel hm1, Real.rpow_one]
      _ = _ := by
          rw [h3, Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hJ m).le,
            Real.mul_rpow hB.le hxp.le, ← Real.rpow_mul hJ.le, ← Real.rpow_mul hx.le,
            mul_one_div, mul_one_div]
          ring
  refine ⟨p / (m + 1) * (e t / t), ?_, ?_⟩
  · have h2 := (Real.hasDerivAt_rpow_const (x := t) (p := p / (m + 1)) (Or.inl ht.ne')).const_mul
      (B ^ (1 / (m + 1)) * J ^ (m / (m + 1)))
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with x hx using h1 x hx
    · rw [h1 t ht, Real.rpow_sub_one ht.ne']
      ring
  · rw [← hse t ht]
    ring

end Journal
