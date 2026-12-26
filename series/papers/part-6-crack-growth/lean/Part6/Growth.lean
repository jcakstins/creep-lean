module

public import Part1

/-!
# A crack that grows by creep: load on one side, depth on the other

Part VI of the series. The model is one crack of depth `a` in a creeping body.

* Away from the crack the material at the crack's place has the stress `σ` and the creep
  strain rate `ε̇`. Their product `p = σ·ε̇` is the **creep power**.
* The crack-tip parameter is `C* = p·R(a)`. The **driving length** `R(a)` is `(K/σ)²` in the
  reference-stress estimate, or whatever a cracked-body calculation gives.
* The crack grows at the rate `ȧ = D·C*^q/ε_f(a)`. The creep ductility `ε_f` may vary with depth.

So `ȧ = g(a)·p(t)^q` with the **growth function** `g(a) = D·R(a)^q/ε_f(a)` (`G0`). The history of
the load enters only through the **growth load** `Λ(t) = ∫₀ᵗ p^q`, and the depth only through the
**crack resistance** `∫ da/g(a)`. The two are equal at every instant (`G1`).

Consequences: the depth is a function of the growth load alone (`G2`); a crack in the more
resistant material is never deeper (`G3`); whether the depth curves up or down against the
growth load says whether the growth function rises or falls with depth (`G4`, `G5`); a crack
passes any depth at a finite growth load if the growth function stays above a positive number
(`G6`), and stops only if the growth function falls to zero (`G7`). An error in the driving length
changes the growth load of a crack by no more than its power `q` (`G8`).

The ductility is a variable of the model. The growth load of a crack is a weighted sum of the
ductility over the depths it has passed (`G9`), so one mean value stands for any profile (`G9a`).
The ductility may also change with stress, creep rate and time: a lower bound on it gives an upper
bound on the depth (`G10`).

The growth function may have steps, as at the edge of a layer (`IsGrowthProfile`). At a step it has
the value of the material ahead of the crack.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace Part6

/-- **Growth function** `g(a) = D·R(a)^q/ε_f(a)`: the growth rate at depth `a` for a creep power
of one. `R` is the driving length and `εf` the creep ductility at that depth. -/
noncomputable def growthFunction (D q : ℝ) (R εf : ℝ → ℝ) (a : ℝ) : ℝ :=
  D * R a ^ q / εf a

/-- **Growth load** `Λ(t) = ∫₀ᵗ p(s)^q ds` of a history of creep power `p`. -/
noncomputable def growthLoad (p : ℝ → ℝ) (q t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, p s ^ q

/-- **Crack resistance** between the depths `x` and `y`: `∫ da/g(a)`, the growth load that takes
a crack from `x` to `y` (statement `G1`). -/
noncomputable def resistance (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in x..y, (g s)⁻¹

/-- `IsGrowth g p q a₀ T a` : the crack depth `a` starts at `a₀` and grows at the rate
`g(a)·p(t)^q` for `0 < t < T` (right derivative). Nothing is asked at `t = 0` beyond continuity,
because the creep rate may be infinite there in primary creep. -/
structure IsGrowth (g p : ℝ → ℝ) (q a₀ T : ℝ) (a : ℝ → ℝ) : Prop where
  init : a 0 = a₀
  cont : ContinuousOn a (Icc 0 T)
  deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt a (g (a t) * p t ^ q) (Ici t) t

/-- **G0 (the growth law separates).** `D·(σ·ε̇·R)^q/ε_f = g(a)·(σ·ε̇)^q`. -/
theorem growth_law_separates {D q σ r : ℝ} {R εf : ℝ → ℝ} {a : ℝ} (hσ : 0 ≤ σ) (hr : 0 ≤ r)
    (hR : 0 ≤ R a) :
    D * (σ * r * R a) ^ q / εf a = growthFunction D q R εf a * (σ * r) ^ q := by
  unfold growthFunction
  rw [Real.mul_rpow (mul_nonneg hσ hr) hR]
  ring

/-- `G0` for a given creep power. -/
theorem growth_law_separates' {D q p : ℝ} {R εf : ℝ → ℝ} {a : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R a) :
    D * (p * R a) ^ q / εf a = growthFunction D q R εf a * p ^ q := by
  simpa using growth_law_separates (σ := p) (r := 1) hp zero_le_one hR

section
variable {g g₁ g₂ p p₁ p₂ a a₁ a₂ : ℝ → ℝ} {q a₀ T T₁ T₂ l u : ℝ}

/-- `IsGrowthProfile g l u` : between the depths `l` and `u` the growth function `g` is positive and
continuous but for steps. At a step its value is that of the material ahead, so `g` is continuous
from the deeper side everywhere. The resistance between `l` and `u` is finite. -/
structure IsGrowthProfile (g : ℝ → ℝ) (l u : ℝ) : Prop where
  pos : ∀ x ∈ Icc l u, 0 < g x
  ahead : ∀ x ∈ Icc l u, ContinuousWithinAt g (Icc x u) x
  finite : IntervalIntegrable (fun s => (g s)⁻¹) volume l u

/-- A positive and continuous growth function is a growth profile. -/
theorem IsGrowthProfile.of_continuousOn (hlu : l ≤ u) (hg : ContinuousOn g (Icc l u))
    (hpos : ∀ x ∈ Icc l u, 0 < g x) : IsGrowthProfile g l u where
  pos := hpos
  ahead x hx := (hg x hx).mono (Icc_subset_Icc_left hx.1)
  finite := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    exact hg.inv₀ fun s hs => (hpos s hs).ne'

/-- **A layer on another material.** Two continuous growth functions that meet in a step at the
depth `b` form a growth profile. -/
theorem IsGrowthProfile.step {b : ℝ} (hlb : l ≤ b) (hbu : b ≤ u) (hg₁ : ContinuousOn g₁ (Icc l b))
    (hg₂ : ContinuousOn g₂ (Icc b u)) (hpos₁ : ∀ x ∈ Icc l b, 0 < g₁ x)
    (hpos₂ : ∀ x ∈ Icc b u, 0 < g₂ x) :
    IsGrowthProfile (fun x => if x < b then g₁ x else g₂ x) l u where
  pos x hx := by
    by_cases h : x < b
    · simpa [h] using hpos₁ x ⟨hx.1, h.le⟩
    · simpa [h] using hpos₂ x ⟨not_lt.1 h, hx.2⟩
  ahead x hx := by
    by_cases h : x < b
    · have h1 : ContinuousWithinAt g₁ (Icc x u) x :=
        (hg₁ x ⟨hx.1, h.le⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy hyb
          exact ⟨hx.1.trans hy.1, le_of_lt hyb⟩)
      refine h1.congr_of_eventuallyEq ?_ (by simp [h])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy
      simp [mem_Iio.1 hy]
    · have hb : b ≤ x := not_lt.1 h
      refine ((hg₂ x ⟨hb, hx.2⟩).mono (Icc_subset_Icc_left hb)).congr (fun y hy => ?_) (by simp [h])
      simp [not_lt.2 (hb.trans hy.1)]
  finite := by
    have i1 : IntervalIntegrable (fun s => (g₁ s)⁻¹) volume l b :=
      (IsGrowthProfile.of_continuousOn hlb hg₁ hpos₁).finite
    have i2 : IntervalIntegrable (fun s => (g₂ s)⁻¹) volume b u :=
      (IsGrowthProfile.of_continuousOn hbu hg₂ hpos₂).finite
    refine (i1.congr_ae ?_).trans (i2.congr_ae ?_)
    · have : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_of_ae this, ae_restrict_mem measurableSet_uIoc] with x hx hxm
      rw [uIoc_of_le hlb] at hxm
      simp [lt_of_le_of_ne hxm.2 hx]
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hxm
      rw [uIoc_of_le hbu] at hxm
      simp [not_lt.2 hxm.1.le]

theorem IsGrowthProfile.integrable (hg : IsGrowthProfile g l u) {x y : ℝ} (hx : x ∈ Icc l u)
    (hy : y ∈ Icc l u) : IntervalIntegrable (fun s => (g s)⁻¹) volume x y :=
  hg.finite.mono_set (by
    rw [uIcc_of_le (hx.1.trans hx.2)]
    exact uIcc_subset_Icc hx hy)

/-- The resistance rises strictly with the depth reached. -/
theorem resistance_lt (hg : IsGrowthProfile g l u) {x y z : ℝ} (hx : x ∈ Icc l u)
    (hy : y ∈ Icc l u) (hz : z ∈ Icc l u) (hyz : y < z) : resistance g x y < resistance g x z := by
  unfold resistance
  rw [← integral_add_adjacent_intervals (hg.integrable hx hy) (hg.integrable hy hz)]
  have : 0 < ∫ s in y..z, (g s)⁻¹ := by
    apply intervalIntegral_pos_of_pos_on (hg.integrable hy hz) _ hyz
    intro s hs
    exact inv_pos.mpr (hg.pos s ⟨hy.1.trans hs.1.le, hs.2.le.trans hz.2⟩)
  linarith

/-- A crack does not get shallower. -/
theorem depth_mono (hg : IsGrowthProfile g l u) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (h : IsGrowth g p q a₀ T a) (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc l u) :
    MonotoneOn a (Icc 0 T) := by
  intro s hs t ht hst
  refine Part1.comparison_open (u := fun _ => a s) (v := a) (a := s) (b := t) (u' := fun _ => 0)
    (v' := fun τ => g (a τ) * p τ ^ q) continuousOn_const
    (fun _ _ => (hasDerivWithinAt_const _ _ _)) (h.cont.mono (Icc_subset_Icc hs.1 ht.2))
    (fun τ hτ => h.deriv τ ⟨hs.1.trans_lt hτ.1, hτ.2.trans_le ht.2⟩) le_rfl
    (fun τ hτ _ => ?_) t ⟨hst, le_rfl⟩
  have hτ' : τ ∈ Icc 0 T := ⟨hs.1.trans hτ.1.le, hτ.2.le.trans ht.2⟩
  exact mul_nonneg (hg.pos _ (hmem τ hτ')).le (Real.rpow_nonneg (hp0 τ hτ') q)

/-- The resistance passed by a crack that never gets shallower is continuous in time, and grows at
the speed `v` of the crack over the growth function. Nothing is asked about what sets the speed. -/
theorem resistance_rate {v : ℝ → ℝ} (hg : IsGrowthProfile g l u) (h0 : a 0 = a₀)
    (hc : ContinuousOn a (Icc 0 T)) (hv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt a (v t) (Ici t) t)
    (hv0 : ∀ t ∈ Ioo 0 T, 0 ≤ v t) (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc l u) (hT : 0 ≤ T) :
    ContinuousOn (fun s => resistance g a₀ (a s)) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T,
        HasDerivWithinAt (fun s => resistance g a₀ (a s)) ((g (a s))⁻¹ * v s) (Ioi s) s := by
  have h0' : a₀ ∈ Icc l u := h0 ▸ hmem 0 ⟨le_rfl, hT⟩
  have hlu : l ≤ u := h0'.1.trans h0'.2
  have hmono : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → a s ≤ a t := by
    intro s hs t ht hst
    exact Part1.comparison_open (u := fun _ => a s) (v := a) (a := s) (b := t) (u' := fun _ => 0)
      (v' := v) continuousOn_const (fun _ _ => (hasDerivWithinAt_const _ _ _))
      (hc.mono (Icc_subset_Icc hs.1 ht.2))
      (fun τ hτ => hv τ ⟨hs.1.trans_lt hτ.1, hτ.2.trans_le ht.2⟩) le_rfl
      (fun τ hτ _ => hv0 τ ⟨hs.1.trans_lt hτ.1, hτ.2.trans_le ht.2⟩) t ⟨hst, le_rfl⟩
  -- the resistance is continuous in the depth and has the derivative `1/g` on the deeper side
  have hFc : ContinuousOn (fun y => ∫ s in a₀..y, (g s)⁻¹) (Icc l u) := by
    have := continuousOn_primitive_interval' hg.finite (by rwa [uIcc_of_le hlu])
    rwa [uIcc_of_le hlu] at this
  have hF : ∀ y ∈ Icc l u, HasDerivWithinAt (fun y => ∫ s in a₀..y, (g s)⁻¹) (g y)⁻¹
      (Icc y u) y := by
    intro y hy
    have hfact : Fact (y ∈ Icc y u) := ⟨⟨le_rfl, hy.2⟩⟩
    refine integral_hasDerivWithinAt_right (t := Icc y u) (hg.integrable h0' hy) ?_
      ((hg.ahead y hy).inv₀ (hg.pos y hy).ne')
    refine ⟨Icc y u, self_mem_nhdsWithin, ?_⟩
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le hy.2).1
      (hg.integrable hy ⟨hlu, le_rfl⟩)
    exact this.aestronglyMeasurable
  refine ⟨hFc.comp hc hmem, fun s hs => ?_⟩
  have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
  have hmaps : MapsTo a (Icc s T) (Icc (a s) u) := fun τ hτ =>
    have hτ' : τ ∈ Icc 0 T := ⟨hs.1.le.trans hτ.1, hτ.2⟩
    ⟨hmono s hsI τ hτ' hτ.1, (hmem τ hτ').2⟩
  have hd := (hF (a s) (hmem s hsI)).comp s ((hv s hs).mono Icc_subset_Ici_self) hmaps
  exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨le_rfl, hs.2⟩)

/-- **G1 (resistance equals growth load).** At every instant the resistance of the material
between the starting depth and the present depth equals the growth load so far:

    ∫_{a₀}^{a(t)} da/g(a) = ∫₀ᵗ p^q ds.

The left side has the crack and the material, the right side the history of the load. Exact, for
any history of creep power and any number of steps in the material. -/
theorem resistance_eq_growthLoad (hg : IsGrowthProfile g l u) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (hp : IntervalIntegrable (fun s => p s ^ q) volume 0 T) (h : IsGrowth g p q a₀ T a)
    (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc l u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    resistance g a₀ (a t) = growthLoad p q t := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨hcont, hderiv⟩ := resistance_rate hg h.init h.cont h.deriv
    (fun s hs => mul_nonneg (hg.pos _ (hmem s ⟨hs.1.le, hs.2.le⟩)).le
      (Real.rpow_nonneg (hp0 s ⟨hs.1.le, hs.2.le⟩) q)) hmem (ht.1.trans ht.2)
  have hint : IntervalIntegrable (fun s => p s ^ q) volume 0 t :=
    hp.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact hsub)
  have hftc := integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hcont.mono hsub)
    (fun s hs => (hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩).congr_deriv
      (inv_mul_cancel_left₀ (hg.pos _ (hmem s (hsub ⟨hs.1.le, hs.2.le⟩))).ne' _)) hint
  rw [growthLoad, hftc]
  simp [h.init, resistance]

/-- **G2 (the depth depends on the history only through the growth load).** Two cracks of the
same starting depth in the same material, under any two histories: the first is no deeper than
the second exactly when its growth load is no larger. Equal growth loads give equal depths. -/
theorem depth_le_iff_growthLoad_le (hg : IsGrowthProfile g l u)
    (hp₁0 : ∀ t ∈ Icc 0 T₁, 0 ≤ p₁ t) (hp₂0 : ∀ t ∈ Icc 0 T₂, 0 ≤ p₂ t)
    (hp₁ : IntervalIntegrable (fun s => p₁ s ^ q) volume 0 T₁)
    (hp₂ : IntervalIntegrable (fun s => p₂ s ^ q) volume 0 T₂)
    (h₁ : IsGrowth g p₁ q a₀ T₁ a₁) (h₂ : IsGrowth g p₂ q a₀ T₂ a₂)
    (hm₁ : ∀ t ∈ Icc 0 T₁, a₁ t ∈ Icc l u) (hm₂ : ∀ t ∈ Icc 0 T₂, a₂ t ∈ Icc l u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T₁) (ht₂ : t₂ ∈ Icc 0 T₂) :
    a₁ t₁ ≤ a₂ t₂ ↔ growthLoad p₁ q t₁ ≤ growthLoad p₂ q t₂ := by
  have h0 : a₀ ∈ Icc l u := h₁.init ▸ hm₁ 0 ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  rw [← resistance_eq_growthLoad hg hp₁0 hp₁ h₁ hm₁ ht₁,
    ← resistance_eq_growthLoad hg hp₂0 hp₂ h₂ hm₂ ht₂]
  constructor
  · intro hle
    rcases hle.eq_or_lt with he | hlt
    · rw [he]
    · exact (resistance_lt hg h0 (hm₁ t₁ ht₁) (hm₂ t₂ ht₂) hlt).le
  · intro hle
    by_contra hlt
    exact absurd (resistance_lt hg h0 (hm₂ t₂ ht₂) (hm₁ t₁ ht₁) (not_le.mp hlt))
      (not_lt.mpr hle)

theorem growthLoad_nonneg (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ growthLoad p q t :=
  integral_nonneg ht.1 fun s hs => Real.rpow_nonneg (hp0 s ⟨hs.1, hs.2.trans ht.2⟩) q

/-- **G3 (comparison of materials).** If the growth function of one material is nowhere above
that of another, a crack in the first, under no more growth load, is never the deeper one. A
graded material is therefore bracketed by two uniform ones. -/
theorem depth_mono_material (hg₁ : IsGrowthProfile g₁ l u) (hg₂ : IsGrowthProfile g₂ l u)
    (hle : ∀ x ∈ Icc l u, g₁ x ≤ g₂ x)
    (hp₁ : IntervalIntegrable (fun s => p₁ s ^ q) volume 0 T₁)
    (hp₂ : IntervalIntegrable (fun s => p₂ s ^ q) volume 0 T₂)
    (hp₁0 : ∀ t ∈ Icc 0 T₁, 0 ≤ p₁ t) (hp₂0 : ∀ t ∈ Icc 0 T₂, 0 ≤ p₂ t)
    (h₁ : IsGrowth g₁ p₁ q a₀ T₁ a₁) (h₂ : IsGrowth g₂ p₂ q a₀ T₂ a₂)
    (hm₁ : ∀ t ∈ Icc 0 T₁, a₁ t ∈ Icc l u) (hm₂ : ∀ t ∈ Icc 0 T₂, a₂ t ∈ Icc l u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T₁) (ht₂ : t₂ ∈ Icc 0 T₂)
    (hload : growthLoad p₁ q t₁ ≤ growthLoad p₂ q t₂) : a₁ t₁ ≤ a₂ t₂ := by
  have h0 : a₀ ∈ Icc l u := h₁.init ▸ hm₁ 0 ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have hstart : a₀ ≤ a₂ t₂ :=
    h₂.init ▸ depth_mono hg₂ hp₂0 h₂ hm₂ ⟨le_rfl, ht₂.1.trans ht₂.2⟩ ht₂ ht₂.1
  by_contra hlt
  have h1 := resistance_lt hg₁ h0 (hm₂ t₂ ht₂) (hm₁ t₁ ht₁) (not_le.mp hlt)
  rw [resistance_eq_growthLoad hg₁ hp₁0 hp₁ h₁ hm₁ ht₁] at h1
  have h2 : resistance g₂ a₀ (a₂ t₂) ≤ resistance g₁ a₀ (a₂ t₂) := by
    apply integral_mono_on hstart (hg₂.integrable h0 (hm₂ t₂ ht₂))
      (hg₁.integrable h0 (hm₂ t₂ ht₂))
    intro x hx
    have hx' : x ∈ Icc l u := ⟨h0.1.trans hx.1, hx.2.trans (hm₂ t₂ ht₂).2⟩
    exact inv_anti₀ (hg₁.pos x hx') (hle x hx')
  rw [resistance_eq_growthLoad hg₂ hp₂0 hp₂ h₂ hm₂ ht₂] at h2
  linarith

/-- **G8 (an error in the driving length).** Let the driving lengths `R` and `R'` differ by no more
than the factor `c` at any depth: `R'/c ≤ R ≤ c·R'`. Then the growth loads that take a crack from
`x` to `y` differ by no more than the factor `c^q`. The same holds for an error in `C*`, which is in
proportion to the driving length. -/
theorem resistance_within {R R' εf : ℝ → ℝ} {D c x y : ℝ} (hxy : x ≤ y) (hD : 0 < D) (hq : 0 ≤ q)
    (hc : 0 < c) (hg : IsGrowthProfile (growthFunction D q R εf) x y)
    (hg' : IsGrowthProfile (growthFunction D q R' εf) x y) (hε : ∀ s ∈ Icc x y, 0 < εf s)
    (hR : ∀ s ∈ Icc x y, 0 < R s) (hR' : ∀ s ∈ Icc x y, 0 < R' s)
    (hle : ∀ s ∈ Icc x y, R s ≤ c * R' s) (hge : ∀ s ∈ Icc x y, R' s ≤ c * R s) :
    resistance (growthFunction D q R' εf) x y / c ^ q ≤ resistance (growthFunction D q R εf) x y ∧
      resistance (growthFunction D q R εf) x y
        ≤ c ^ q * resistance (growthFunction D q R' εf) x y := by
  have hx : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hy : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  -- one step of the comparison, for two driving lengths of which one is at most `c` times the other
  have key : ∀ S S' : ℝ → ℝ, (∀ s ∈ Icc x y, 0 < S s) → (∀ s ∈ Icc x y, 0 < S' s) →
      (∀ s ∈ Icc x y, S s ≤ c * S' s) → IsGrowthProfile (growthFunction D q S εf) x y →
      IsGrowthProfile (growthFunction D q S' εf) x y →
      resistance (growthFunction D q S' εf) x y
        ≤ c ^ q * resistance (growthFunction D q S εf) x y := by
    intro S S' hS hS' hSS hgS hgS'
    unfold resistance
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hxy (hgS'.integrable hx hy) ((hgS.integrable hx hy).const_mul _)
      fun s hs => ?_
    have h1 : S s ^ q ≤ c ^ q * S' s ^ q := by
      rw [← Real.mul_rpow hc.le (hS' s hs).le]
      exact Real.rpow_le_rpow (hS s hs).le (hSS s hs) hq
    have h2 := Real.rpow_pos_of_pos (hS s hs) q
    have h3 := Real.rpow_pos_of_pos (hS' s hs) q
    have h4 := hε s hs
    unfold growthFunction
    rw [inv_div, inv_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc εf s * (D * S s ^ q) = εf s * D * S s ^ q := by ring
      _ ≤ εf s * D * (c ^ q * S' s ^ q) := by gcongr
      _ = _ := by ring
  refine ⟨?_, key R' R hR' hR hge hg' hg⟩
  rw [div_le_iff₀ hcq, mul_comm]
  exact key R R' hR hR' hle hg hg'

/-- **G9 (the ductility enters the life linearly).** The growth load that takes a crack from the
depth `x` to `y` is the sum of the ductility over the depths passed, each with the weight
`1/R^q` that the geometry gives it:

    ∫ da/g(a) = (1/D)·∫ ε_f/R^q da.

Any profile of ductility is allowed. A ductility that is `c` times higher everywhere needs `c`
times the growth load. -/
theorem resistance_ductility (D q : ℝ) (R εf : ℝ → ℝ) (x y : ℝ) :
    resistance (growthFunction D q R εf) x y = D⁻¹ * ∫ s in x..y, εf s * (R s ^ q)⁻¹ := by
  unfold resistance growthFunction
  rw [← intervalIntegral.integral_const_mul]
  congr 1 with s
  rw [inv_div, div_eq_mul_inv, mul_inv]
  ring

/-- **Mean ductility** between the depths `x` and `y`, with the weight `1/R^q` of `G9`. -/
noncomputable def meanDuctility (q : ℝ) (R εf : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∫ s in x..y, εf s * (R s ^ q)⁻¹) / ∫ s in x..y, (R s ^ q)⁻¹

/-- **G9a (one number stands for the profile).** A profile of ductility needs the same growth load
as uniform material of its mean ductility, which lies between the least and the greatest value of
the profile. Read backwards: a crack found at a known depth after a known growth load gives the
mean ductility of the material that it has passed. -/
theorem resistance_meanDuctility {R εf : ℝ → ℝ} {D lo hi x y : ℝ} (hxy : x < y)
    (hR : ∀ s ∈ Icc x y, 0 < R s) (hw : IntervalIntegrable (fun s => (R s ^ q)⁻¹) volume x y)
    (hε : IntervalIntegrable (fun s => εf s * (R s ^ q)⁻¹) volume x y)
    (hlo : ∀ s ∈ Icc x y, lo ≤ εf s) (hhi : ∀ s ∈ Icc x y, εf s ≤ hi) :
    resistance (growthFunction D q R εf) x y
        = resistance (growthFunction D q R fun _ => meanDuctility q R εf x y) x y ∧
      lo ≤ meanDuctility q R εf x y ∧ meanDuctility q R εf x y ≤ hi := by
  have hpos : ∀ s ∈ Icc x y, 0 < (R s ^ q)⁻¹ := fun s hs =>
    inv_pos.mpr (Real.rpow_pos_of_pos (hR s hs) q)
  have hW : 0 < ∫ s in x..y, (R s ^ q)⁻¹ :=
    intervalIntegral_pos_of_pos_on hw (fun s hs => hpos s ⟨hs.1.le, hs.2.le⟩) hxy
  refine ⟨?_, ?_, ?_⟩
  · rw [resistance_ductility, resistance_ductility, intervalIntegral.integral_const_mul,
      meanDuctility, div_mul_cancel₀ _ hW.ne']
  · rw [meanDuctility, le_div_iff₀ hW, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on hxy.le (hw.const_mul lo) hε
      fun s hs => mul_le_mul_of_nonneg_right (hlo s hs) (hpos s hs).le
  · rw [meanDuctility, div_le_iff₀ hW, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on hxy.le hε (hw.const_mul hi)
      fun s hs => mul_le_mul_of_nonneg_right (hhi s hs) (hpos s hs).le

/-- **G10 (a lower bound on the ductility is safe).** The ductility `ε(t)` that the tip meets may
change with depth, stress, creep rate and time in any way. If it is never below the value `e` that a
fixed profile has at the depth of the tip, the crack is at no time deeper than the crack `b` in
material of that profile. -/
theorem depth_le_of_ductility_ge {R e ε b : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hR : ∀ x ∈ Icc l u, 0 ≤ R x) (he : ∀ x ∈ Icc l u, 0 < e x)
    (hg : IsGrowthProfile (growthFunction D q R e) l u) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (hp : IntervalIntegrable (fun s => p s ^ q) volume 0 T) (h0 : a 0 = a₀)
    (hc : ContinuousOn a (Icc 0 T))
    (ha : ∀ t ∈ Ioo 0 T, HasDerivWithinAt a (D * (p t * R (a t)) ^ q / ε t) (Ici t) t)
    (hε : ∀ t ∈ Ioo 0 T, e (a t) ≤ ε t) (hma : ∀ t ∈ Icc 0 T, a t ∈ Icc l u)
    (hb : IsGrowth (growthFunction D q R e) p q a₀ T b) (hmb : ∀ t ∈ Icc 0 T, b t ∈ Icc l u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : a t ≤ b t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hv0 : ∀ s ∈ Ioo 0 T, 0 ≤ D * (p s * R (a s)) ^ q / ε s := fun s hs => by
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    exact div_nonneg (mul_nonneg hD (Real.rpow_nonneg
      (mul_nonneg (hp0 s hs') (hR _ (hma s hs'))) q)) ((he _ (hma s hs')).le.trans (hε s hs))
  obtain ⟨hcont, hderiv⟩ := resistance_rate hg h0 hc ha hv0 hma hT
  have hint : IntegrableOn (fun s => p s ^ q) (Icc 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact hp.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact hsub)
  have hle := sub_le_integral_of_hasDeriv_right_of_le ht.1 (hcont.mono hsub)
    (fun s hs => hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩) hint (fun s hs => ?_)
  · have h1 : resistance (growthFunction D q R e) a₀ (a 0) = 0 := by simp [h0, resistance]
    rw [h1, sub_zero] at hle
    by_contra hlt
    have h2 := resistance_lt hg (h0 ▸ hma 0 ⟨le_rfl, hT⟩) (hmb t ht) (hma t ht) (not_le.mp hlt)
    rw [resistance_eq_growthLoad hg hp0 hp hb hmb ht] at h2
    exact absurd hle (not_le.mpr h2)
  · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hs' : s ∈ Icc 0 T := ⟨hsT.1.le, hsT.2.le⟩
    have hgpos := hg.pos _ (hma s hs')
    have hpq := Real.rpow_nonneg (hp0 s hs') q
    rw [inv_mul_le_iff₀ hgpos, ← growth_law_separates' (hp0 s hs') (hR _ (hma s hs'))]
    exact div_le_div_of_nonneg_left (mul_nonneg hD (Real.rpow_nonneg
      (mul_nonneg (hp0 s hs') (hR _ (hma s hs'))) q)) (he _ (hma s hs')) (hε s hsT)

/-- **G4 (a growth function that rises with depth gives a depth that curves up).** Take the
depth `b` as a function of the growth load `Λ`, so that `db/dΛ = g(b)`. If `g` does not fall
with depth, `b` is a convex function of `Λ`. A single crack in uniform material is of this kind,
whatever the constants of the growth law. -/
theorem depth_convexOn_growthLoad {b : ℝ → ℝ} {L : ℝ} (hb : ContinuousOn b (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt b (g (b x)) x) (hg0 : ∀ x ∈ Ioo 0 L, 0 ≤ g (b x))
    (hg : MonotoneOn g (b '' Ioo 0 L)) : ConvexOn ℝ (Icc 0 L) b := by
  have hmono : MonotoneOn b (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hb
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).deriv ▸ hg0 x hx
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 L) hb
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    exact hg (mem_image_of_mem b hx) (mem_image_of_mem b hy)
      (hmono (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)

/-- **G5 (a growth function that falls with depth gives a depth that curves down).** The
converse case to `G4`. So cracks that are seen to grow less and less for equal steps of growth
load need a resistance that rises with depth faster than the driving force. -/
theorem depth_concaveOn_growthLoad {b : ℝ → ℝ} {L : ℝ} (hb : ContinuousOn b (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt b (g (b x)) x) (hg0 : ∀ x ∈ Ioo 0 L, 0 ≤ g (b x))
    (hg : AntitoneOn g (b '' Ioo 0 L)) : ConcaveOn ℝ (Icc 0 L) b := by
  have hmono : MonotoneOn b (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hb
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).deriv ▸ hg0 x hx
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 L) hb
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    exact hg (mem_image_of_mem b hx) (mem_image_of_mem b hy)
      (hmono (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)

/-- **G6 (no arrest while the growth function stays positive).** If the growth function is at
least `m > 0` between the starting depth and the depth `b`, the crack is past `b` once the growth
load exceeds `(b − a₀)/m`. A higher ductility at depth slows the crack by a factor; it does not
stop it. -/
theorem depth_passes (hg : IsGrowthProfile g l u)
    (hp : IntervalIntegrable (fun s => p s ^ q) volume 0 T) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (h : IsGrowth g p q a₀ T a) (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc l u) {b m : ℝ} (hm : 0 < m)
    (hgm : ∀ x ∈ Icc a₀ b, m ≤ g x) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hload : (b - a₀) / m < growthLoad p q t) : b < a t := by
  have h0 : a₀ ∈ Icc l u := h.init ▸ hmem 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hstart : a₀ ≤ a t := h.init ▸ depth_mono hg hp0 h hmem ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  by_contra hle
  have hle : a t ≤ b := not_lt.mp hle
  have h1 : resistance g a₀ (a t) ≤ ∫ _ in a₀..a t, m⁻¹ := by
    apply integral_mono_on hstart (hg.integrable h0 (hmem t ht))
      intervalIntegrable_const
    exact fun x hx => inv_anti₀ hm (hgm x ⟨hx.1, hx.2.trans hle⟩)
  rw [resistance_eq_growthLoad hg hp0 hp h hmem ht, intervalIntegral.integral_const,
    smul_eq_mul] at h1
  have h2 : (a t - a₀) * m⁻¹ ≤ (b - a₀) / m := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hm.le)
  linarith

/-- **G7 (what arrest needs).** Suppose the growth function falls to zero at the depth `b`, at
least as fast as a straight line of slope `K`. Then the crack never reaches `b`, whatever the
growth load:

    a(t) ≤ b − (b − a₀)·exp(−K·Λ(t)) < b. -/
theorem depth_arrests {b K : ℝ} (hK : 0 ≤ K) (hab : a₀ < b) (hgK : ∀ x ≤ b, g x ≤ K * (b - x))
    (hp : ContinuousOn (fun s => p s ^ q) (Icc 0 T)) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (h : IsGrowth g p q a₀ T a) :
    ∀ t ∈ Icc 0 T, a t ≤ b - (b - a₀) * Real.exp (-(K * growthLoad p q t)) := by
  set v : ℝ → ℝ := fun t => b - (b - a₀) * Real.exp (-(K * growthLoad p q t)) with hv
  have hvb : ∀ t, v t < b := fun t => by
    have : 0 < (b - a₀) * Real.exp (-(K * growthLoad p q t)) :=
      mul_pos (sub_pos.mpr hab) (Real.exp_pos _)
    simp only [hv]; linarith
  -- as long as the crack is not past `b`, it is not past `v`
  have key : ∀ τ ∈ Icc 0 T, (∀ s ∈ Ioo 0 τ, a s ≤ b) → a τ ≤ v τ := by
    intro τ hτ hbelow
    have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hpτ : ContinuousOn (fun s => p s ^ q) (Icc 0 τ) := hp.mono hsub
    have hint : IntegrableOn (fun s => p s ^ q) (uIcc 0 τ) := by
      rw [uIcc_of_le hτ.1]; exact hpτ.integrableOn_Icc
    have hΛc : ContinuousOn (fun t => growthLoad p q t) (Icc 0 τ) := by
      have := continuousOn_primitive_interval hint
      rwa [uIcc_of_le hτ.1] at this
    have hΛd : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun t => growthLoad p q t) (p s ^ q) s := by
      intro s hs
      have hnhds : Icc 0 τ ∈ nhds s := Icc_mem_nhds hs.1 hs.2
      refine integral_hasDerivAt_right ?_ ?_ (hpτ.continuousAt hnhds)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hs.1.le]
        exact hpτ.mono (Icc_subset_Icc_right hs.2.le)
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hpτ.mono Ioo_subset_Icc_self) s hs
    refine Part1.comparison_open (u := a) (v := v) (a := 0) (b := τ)
      (u' := fun s => g (a s) * p s ^ q)
      (v' := fun s => (b - a₀) * (Real.exp (-(K * growthLoad p q s)) * (K * p s ^ q)))
      (h.cont.mono hsub) (fun s hs => h.deriv s ⟨hs.1, hs.2.trans_le hτ.2⟩) ?_ ?_ ?_ ?_
      τ ⟨hτ.1, le_rfl⟩
    · exact continuousOn_const.sub (continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΛc).neg))
    · intro s hs
      have hexp : HasDerivAt (fun t => -(K * growthLoad p q t)) (-(K * p s ^ q)) s :=
        ((hΛd s hs).const_mul K).neg
      have hd := (hexp.exp.const_mul (b - a₀)).const_sub b
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      ring
    · simp [hv, h.init, growthLoad]
    · intro s hs hlt
      have hpq : 0 ≤ p s ^ q := Real.rpow_nonneg (hp0 s ⟨hs.1.le, hs.2.le.trans hτ.2⟩) q
      have h1 : g (a s) ≤ K * (b - v s) :=
        (hgK _ (hbelow s hs)).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
      calc g (a s) * p s ^ q ≤ K * (b - v s) * p s ^ q := mul_le_mul_of_nonneg_right h1 hpq
        _ = _ := by simp only [hv]; ring
  -- the crack is never past `b`: look at the first time it would be there
  have hle : ∀ t ∈ Icc 0 T, a t ≤ b := by
    intro t ht
    by_contra hgt
    have hgt : b < a t := not_le.mp hgt
    have hcont : ContinuousOn a (Icc 0 t) := h.cont.mono (Icc_subset_Icc_right ht.2)
    set S : Set ℝ := Icc 0 t ∩ a ⁻¹' Ici b with hS
    have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSn : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hgt.le⟩
    have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    have hmem := hSc.csInf_mem hSn hSb
    set τ := sInf S with hτ
    have hbefore : ∀ s ∈ Ioo 0 τ, a s ≤ b := by
      intro s hs
      by_contra hcon
      exact absurd (csInf_le hSb ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, (not_le.mp hcon).le⟩)
        (not_le.mpr hs.2)
    have h1 := key τ ⟨hmem.1.1, hmem.1.2.trans ht.2⟩ hbefore
    have h2 : b ≤ a τ := hmem.2
    linarith [hvb τ]
  exact fun t ht => key t ht fun s hs => hle s ⟨hs.1.le, hs.2.le.trans ht.2⟩

end

end Part6
