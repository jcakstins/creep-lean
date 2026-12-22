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
(`G6`), and stops only if the growth function falls to zero (`G7`).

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

section
variable {g g₁ g₂ p p₁ p₂ a a₁ a₂ : ℝ → ℝ} {q a₀ T T₁ T₂ l u : ℝ}

theorem intervalIntegrable_inv (hg : ContinuousOn g (Icc l u)) (hpos : ∀ x ∈ Icc l u, 0 < g x)
    {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    IntervalIntegrable (fun s => (g s)⁻¹) volume x y := by
  apply ContinuousOn.intervalIntegrable
  have hsub : uIcc x y ⊆ Icc l u := uIcc_subset_Icc hx hy
  exact (hg.mono hsub).inv₀ fun s hs => (hpos s (hsub hs)).ne'

/-- The resistance rises strictly with the depth reached. -/
theorem resistance_lt (hg : ContinuousOn g (Icc l u)) (hpos : ∀ x ∈ Icc l u, 0 < g x)
    {x y z : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (hz : z ∈ Icc l u) (hyz : y < z) :
    resistance g x y < resistance g x z := by
  unfold resistance
  rw [← integral_add_adjacent_intervals (intervalIntegrable_inv hg hpos hx hy)
    (intervalIntegrable_inv hg hpos hy hz)]
  have : 0 < ∫ s in y..z, (g s)⁻¹ := by
    apply intervalIntegral_pos_of_pos_on (intervalIntegrable_inv hg hpos hy hz) _ hyz
    intro s hs
    exact inv_pos.mpr (hpos s ⟨hy.1.trans hs.1.le, hs.2.le.trans hz.2⟩)
  linarith

/-- **G1 (resistance equals growth load).** At every instant the resistance of the material
between the starting depth and the present depth equals the growth load so far:

    ∫_{a₀}^{a(t)} da/g(a) = ∫₀ᵗ p^q ds.

The left side has the crack and the material, the right side the history of the load. Exact, for
any history of creep power. -/
theorem resistance_eq_growthLoad (hg : ContinuousOn g (Icc l u)) (hpos : ∀ x ∈ Icc l u, 0 < g x)
    (hp : IntervalIntegrable (fun s => p s ^ q) volume 0 T) (h : IsGrowth g p q a₀ T a)
    (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc l u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    resistance g a₀ (a t) = growthLoad p q t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hlu : l ≤ u := (hmem 0 h0).1.trans (hmem 0 h0).2
  -- extend `g` beyond `[l, u]` by its end values: continuous and positive everywhere
  set G : ℝ → ℝ := fun x => g (max l (min u x)) with hG
  have hin : ∀ x, max l (min u x) ∈ Icc l u := fun x =>
    ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  have hGc : Continuous G := by
    refine hg.comp_continuous (by fun_prop) hin
  have hGpos : ∀ x, 0 < G x := fun x => hpos _ (hin x)
  have hGeq : ∀ x ∈ Icc l u, G x = g x := by
    intro x hx
    simp only [hG, min_eq_right hx.2, max_eq_right hx.1]
  have hinv : Continuous fun x => (G x)⁻¹ := hGc.inv₀ fun x => (hGpos x).ne'
  -- the resistance as a function of time has the right derivative `p^q`
  have hF : ∀ x, HasDerivAt (fun y => ∫ s in a₀..y, (G s)⁻¹) (G x)⁻¹ x := fun x =>
    integral_hasDerivAt_right (hinv.intervalIntegrable _ _)
      (hinv.stronglyMeasurableAtFilter _ _) hinv.continuousAt
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hcont : ContinuousOn (fun s => ∫ x in a₀..a s, (G x)⁻¹) (Icc 0 t) := by
    have hFc : Continuous fun y => ∫ s in a₀..y, (G s)⁻¹ :=
      continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
    exact hFc.comp_continuousOn (h.cont.mono hsub)
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt (fun s => ∫ x in a₀..a s, (G x)⁻¹) (p s ^ q) (Ioi s) s := by
    intro s hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hd := (hF (a s)).comp_hasDerivWithinAt s (h.deriv s hsT)
    have hval : (G (a s))⁻¹ * (g (a s) * p s ^ q) = p s ^ q := by
      rw [hGeq _ (hmem s ⟨hsT.1.le, hsT.2.le⟩), inv_mul_cancel_left₀]
      exact (hpos _ (hmem s ⟨hsT.1.le, hsT.2.le⟩)).ne'
    rw [hval] at hd
    exact hd.mono Ioi_subset_Ici_self
  have hint : IntervalIntegrable (fun s => p s ^ q) volume 0 t :=
    hp.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact hsub)
  have hftc := integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hderiv hint
  unfold growthLoad resistance
  rw [hftc, h.init, integral_same, sub_zero]
  apply integral_congr
  intro s hs
  have h0' : a₀ ∈ Icc l u := h.init ▸ hmem 0 h0
  simp only [hGeq s (uIcc_subset_Icc h0' (hmem t ht) hs)]

/-- **G2 (the depth depends on the history only through the growth load).** Two cracks of the
same starting depth in the same material, under any two histories: the first is no deeper than
the second exactly when its growth load is no larger. Equal growth loads give equal depths. -/
theorem depth_le_iff_growthLoad_le (hg : ContinuousOn g (Icc l u))
    (hpos : ∀ x ∈ Icc l u, 0 < g x)
    (hp₁ : IntervalIntegrable (fun s => p₁ s ^ q) volume 0 T₁)
    (hp₂ : IntervalIntegrable (fun s => p₂ s ^ q) volume 0 T₂)
    (h₁ : IsGrowth g p₁ q a₀ T₁ a₁) (h₂ : IsGrowth g p₂ q a₀ T₂ a₂)
    (hm₁ : ∀ t ∈ Icc 0 T₁, a₁ t ∈ Icc l u) (hm₂ : ∀ t ∈ Icc 0 T₂, a₂ t ∈ Icc l u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T₁) (ht₂ : t₂ ∈ Icc 0 T₂) :
    a₁ t₁ ≤ a₂ t₂ ↔ growthLoad p₁ q t₁ ≤ growthLoad p₂ q t₂ := by
  have h0 : a₀ ∈ Icc l u := h₁.init ▸ hm₁ 0 ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  rw [← resistance_eq_growthLoad hg hpos hp₁ h₁ hm₁ ht₁,
    ← resistance_eq_growthLoad hg hpos hp₂ h₂ hm₂ ht₂]
  constructor
  · intro hle
    rcases hle.eq_or_lt with he | hlt
    · rw [he]
    · exact (resistance_lt hg hpos h0 (hm₁ t₁ ht₁) (hm₂ t₂ ht₂) hlt).le
  · intro hle
    by_contra hlt
    exact absurd (resistance_lt hg hpos h0 (hm₂ t₂ ht₂) (hm₁ t₁ ht₁) (not_le.mp hlt))
      (not_lt.mpr hle)

theorem growthLoad_nonneg (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ growthLoad p q t :=
  integral_nonneg ht.1 fun s hs => Real.rpow_nonneg (hp0 s ⟨hs.1, hs.2.trans ht.2⟩) q

/-- A crack does not get shallower. -/
theorem start_le_depth (hg : ContinuousOn g (Icc l u)) (hpos : ∀ x ∈ Icc l u, 0 < g x)
    (hp : IntervalIntegrable (fun s => p s ^ q) volume 0 T) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (h : IsGrowth g p q a₀ T a) (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc l u) {t : ℝ}
    (ht : t ∈ Icc 0 T) : a₀ ≤ a t := by
  have h0 : a₀ ∈ Icc l u := h.init ▸ hmem 0 ⟨le_rfl, ht.1.trans ht.2⟩
  by_contra hlt
  have h1 := resistance_lt hg hpos h0 (hmem t ht) h0 (not_le.mp hlt)
  rw [resistance_eq_growthLoad hg hpos hp h hmem ht] at h1
  unfold resistance at h1
  rw [integral_same] at h1
  exact absurd (growthLoad_nonneg hp0 ht) (not_le.mpr h1)

/-- **G3 (comparison of materials).** If the growth function of one material is nowhere above
that of another, a crack in the first, under no more growth load, is never the deeper one. A
graded material is therefore bracketed by two uniform ones. -/
theorem depth_mono_material (hg₁ : ContinuousOn g₁ (Icc l u)) (hg₂ : ContinuousOn g₂ (Icc l u))
    (hpos₁ : ∀ x ∈ Icc l u, 0 < g₁ x) (hle : ∀ x ∈ Icc l u, g₁ x ≤ g₂ x)
    (hp₁ : IntervalIntegrable (fun s => p₁ s ^ q) volume 0 T₁)
    (hp₂ : IntervalIntegrable (fun s => p₂ s ^ q) volume 0 T₂)
    (hp0 : ∀ t ∈ Icc 0 T₂, 0 ≤ p₂ t)
    (h₁ : IsGrowth g₁ p₁ q a₀ T₁ a₁) (h₂ : IsGrowth g₂ p₂ q a₀ T₂ a₂)
    (hm₁ : ∀ t ∈ Icc 0 T₁, a₁ t ∈ Icc l u) (hm₂ : ∀ t ∈ Icc 0 T₂, a₂ t ∈ Icc l u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T₁) (ht₂ : t₂ ∈ Icc 0 T₂)
    (hload : growthLoad p₁ q t₁ ≤ growthLoad p₂ q t₂) : a₁ t₁ ≤ a₂ t₂ := by
  have hpos₂ : ∀ x ∈ Icc l u, 0 < g₂ x := fun x hx => (hpos₁ x hx).trans_le (hle x hx)
  have h0 : a₀ ∈ Icc l u := h₁.init ▸ hm₁ 0 ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have hstart : a₀ ≤ a₂ t₂ := start_le_depth hg₂ hpos₂ hp₂ hp0 h₂ hm₂ ht₂
  by_contra hlt
  have h1 := resistance_lt hg₁ hpos₁ h0 (hm₂ t₂ ht₂) (hm₁ t₁ ht₁) (not_le.mp hlt)
  rw [resistance_eq_growthLoad hg₁ hpos₁ hp₁ h₁ hm₁ ht₁] at h1
  have h2 : resistance g₂ a₀ (a₂ t₂) ≤ resistance g₁ a₀ (a₂ t₂) := by
    apply integral_mono_on hstart (intervalIntegrable_inv hg₂ hpos₂ h0 (hm₂ t₂ ht₂))
      (intervalIntegrable_inv hg₁ hpos₁ h0 (hm₂ t₂ ht₂))
    intro x hx
    have hx' : x ∈ Icc l u := ⟨h0.1.trans hx.1, hx.2.trans (hm₂ t₂ ht₂).2⟩
    exact inv_anti₀ (hpos₁ x hx') (hle x hx')
  rw [resistance_eq_growthLoad hg₂ hpos₂ hp₂ h₂ hm₂ ht₂] at h2
  linarith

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
theorem depth_passes (hg : ContinuousOn g (Icc l u)) (hpos : ∀ x ∈ Icc l u, 0 < g x)
    (hp : IntervalIntegrable (fun s => p s ^ q) volume 0 T) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (h : IsGrowth g p q a₀ T a) (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc l u) {b m : ℝ} (hm : 0 < m)
    (hgm : ∀ x ∈ Icc a₀ b, m ≤ g x) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hload : (b - a₀) / m < growthLoad p q t) : b < a t := by
  have h0 : a₀ ∈ Icc l u := h.init ▸ hmem 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hstart : a₀ ≤ a t := start_le_depth hg hpos hp hp0 h hmem ht
  by_contra hle
  have hle : a t ≤ b := not_lt.mp hle
  have h1 : resistance g a₀ (a t) ≤ ∫ _ in a₀..a t, m⁻¹ := by
    apply integral_mono_on hstart (intervalIntegrable_inv hg hpos h0 (hmem t ht))
      intervalIntegrable_const
    exact fun x hx => inv_anti₀ hm (hgm x ⟨hx.1, hx.2.trans hle⟩)
  rw [resistance_eq_growthLoad hg hpos hp h hmem ht, intervalIntegral.integral_const,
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
