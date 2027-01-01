module

public import CrackLife.CreepPower
public import CrackLife.Growth

/-!
# A bar with cracks in one cross-section

A bar of any cross-section under a constant load, with cracks of any number and shape in one
cross-section. The uncracked area alone then bounds the creep power, and with Theorem 2 also the
time in which the cracks can grow.

* `bar`, `IsAxial`: the bar and its motions.
* `strips`, `creepPower_bar_le`: Theorem 3a, the upper bound by a stress that is uniform over the
  uncracked area.
* `uniform_axial`, `le_creepPower_uniform`, `le_creepPower_bar`: Theorem 3b, the lower bound by a
  uniform stretching.
* `creepPower_bundle`: Theorem 3c, a bundle of wires, for which the upper bound is the creep power.
* `barPower`: the upper bound as a function of the uncracked area.
* `life_of_estimates`, `bar_life`: Theorem 4, the least time of growth.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLife

/-! ## The bar and its motions -/

section Bar
variable {Y : Type*} [MeasurableSpace Y] (F : Measure Y) [IsFiniteMeasure F] (H P : ℝ)

/-- A bar of any cross-section `Y`, with the area measure `F`, from `-H` to `H`. -/
abbrev bar : Measure (Y × ℝ) := F.prod (volume.restrict (Ioc (-H) H))

/-- A motion of the bar with the cracks `Z` in its mid section, under the load `P` at ends that stay
plane and parallel: `u` is the axial velocity, smooth along each line that does not meet a crack,
and the ends part at the rate `δ`. -/
def IsAxial (Z : Set Y) (m : Motion (Y × ℝ) Tensor) : Prop :=
  ∃ (u : Y × ℝ → ℝ) (δ : ℝ), m.load = P * δ ∧
    Integrable (fun x => m.rate x (2, 2)) (bar F H) ∧
    ∀ y ∉ Z, u (y, H) - u (y, -H) = δ ∧
      (∀ z ∈ Icc (-H) H,
        HasDerivWithinAt (fun z => u (y, z)) (m.rate (y, z) (2, 2)) (Icc (-H) H) z) ∧
      IntervalIntegrable (fun z => m.rate (y, z) (2, 2)) volume (-H) H

/-- The stress of a bar in which only the lines that meet no crack carry load. -/
def strips (Z : Set Y) (x : Y × ℝ) : Tensor := by
  classical exact if x.1 ∈ Z then 0 else tension (P / F.real Zᶜ)

omit [IsFiniteMeasure F] in
/-- `strips` as an indicator function of the lines outside `Z`. -/
theorem strips_eq (Z : Set Y) :
    strips F P Z = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => tension (P / F.real Zᶜ) := by
  funext x
  by_cases h : x.1 ∈ Z <;> simp [strips, h]

variable {F H P}

omit [IsFiniteMeasure F] in
/-- More cracks allow more motions. -/
theorem IsAxial.mono {Z Z' : Set Y} (h : Z ⊆ Z') {m : Motion (Y × ℝ) Tensor}
    (hm : IsAxial F H P Z m) : IsAxial F H P Z' m := by
  obtain ⟨u, δ, h1, h2, h3⟩ := hm
  exact ⟨u, δ, h1, h2, fun y hy => h3 y fun hc => hy (h hc)⟩

omit [IsFiniteMeasure F] in
/-- The volume of the lines through a part `S` of the cross-section. -/
theorem bar_real (hH : 0 ≤ H) (S : Set Y) :
    (bar F H).real (S ×ˢ univ) = 2 * H * F.real S := by
  rw [measureReal_prod_prod, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le
    (by linarith)]
  ring

/-- The stress `strips` is in equilibrium with the load, for every motion of the cracked bar. -/
theorem strips_balances (hH : 0 < H) {Z : Set Y} (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ)
    {K : Set (Motion (Y × ℝ) Tensor)} (hK : ∀ m ∈ K, IsAxial F H P Z m) :
    Balances (bar F H) K (strips F P Z) := by
  intro m hm
  obtain ⟨u, δ, hl, hi, hu⟩ := hK m hm
  set c := P / F.real Zᶜ with hc
  have e : (fun x : Y × ℝ => inner ℝ (strips F P Z x) (m.rate x))
      = (Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun x => c * m.rate x (2, 2)) := by
    funext x
    by_cases h : x.1 ∈ Z <;> simp [strips, h, indicator, inner_tension, hc]
  have hind : Integrable ((Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun x => c * m.rate x (2, 2)))
      (bar F H) := (hi.const_mul c).indicator (hZ.compl.prod MeasurableSet.univ)
  refine ⟨e ▸ hind, ?_⟩
  rw [e, integral_prod _ hind, hl]
  -- along each uncracked line the strain rate adds up to the rate at which the ends part
  have inn : ∀ y, ∫ z in Ioc (-H) H, (Zᶜ ×ˢ (univ : Set ℝ)).indicator
      (fun x => c * m.rate x (2, 2)) (y, z) = Zᶜ.indicator (fun _ => c * δ) y := by
    intro y
    by_cases h : y ∈ Z
    · simp [indicator, h]
    · obtain ⟨h1, h2, h3⟩ := hu y h
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -H ≤ H)
        (f := fun z => u (y, z)) (f' := fun z => m.rate (y, z) (2, 2))
        (fun z hz => (h2 z hz).continuousWithinAt)
        (fun z hz => (h2 z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)) h3
      rw [intervalIntegral.integral_of_le (by linarith), h1] at this
      simp [indicator, h, integral_const_mul, this]
  simp_rw [inn]
  rw [integral_indicator hZ.compl, setIntegral_const, smul_eq_mul, hc]
  field_simp

/-- The creep power of a stress `σ₀` on all lines outside `Z`, with no stress on the others. -/
theorem uniform_power (A : ℝ) {n : ℝ} (hn : 0 ≤ n) (hH : 0 ≤ H) {Z : Set Y} (hZ : MeasurableSet Z)
    (σ₀ : Tensor) {σ : Y × ℝ → Tensor}
    (hσ : σ = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => σ₀) :
    Integrable (fun x => norton A n (σ x)) (bar F H) ∧
      ∫ x, norton A n (σ x) ∂bar F H = 2 * H * F.real Zᶜ * norton A n σ₀ := by
  have hS : MeasurableSet (Zᶜ ×ˢ (univ : Set ℝ)) := hZ.compl.prod MeasurableSet.univ
  have e : (fun x => norton A n (σ x))
      = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => norton A n σ₀ := by
    rw [hσ]
    exact (indicator_comp_of_zero (norton_zero A hn)).symm
  rw [e, integral_indicator hS, setIntegral_const, bar_real hH, smul_eq_mul]
  exact ⟨(integrable_const _).indicator hS, rfl⟩

/-! ## Estimates of the creep power -/

/-- **Theorem 3a.** Whatever the number, the shapes and the places of the cracks in the section, the
creep power is at most that of a stress that is uniform over the uncracked area. -/
theorem creepPower_bar_le {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hK : ∀ m ∈ K, IsAxial F H P Z m) :
    creepPower (bar F H) (norton A n) K
      ≤ 2 * H * F.real Zᶜ * (A * (P / F.real Zᶜ) ^ (n + 1) / (n + 1)) := by
  obtain ⟨i, v⟩ := uniform_power (F := F) A hn hH.le hZ (tension (P / F.real Zᶜ)) (strips_eq F P Z)
  refine (creepPower_le (norton_nonneg hA hn) (strips_balances hH hZ hF hK) i).trans_eq ?_
  rw [v, norton, mises_tension (by positivity)]

/-- The motion in which the lines outside `Z` are stretched uniformly, with the axial rate `e`, and
the others stay at rest. It is a motion of the bar with the cracks `Z`. -/
theorem uniform_axial {Z : Set Y} (hZ : MeasurableSet Z) {e₀ : Tensor} {e : ℝ}
    (he : e₀ (2, 2) = e) :
    IsAxial F H P Z ⟨(Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => e₀, P * (2 * H * e)⟩ := by
  have hr : ∀ y ∉ Z, ∀ z, ((Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun _ => e₀) (y, z)) (2, 2) = e :=
    fun y hy z => by simp [hy, he]
  refine ⟨fun x => e * x.2, 2 * H * e, rfl, ?_, fun y hy => ⟨by ring, fun z _ => ?_, ?_⟩⟩
  · have : (fun x => ((Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun _ => e₀) x) (2, 2))
        = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => e := by
      funext x
      by_cases h : x.1 ∈ Z <;> simp [h, he]
    simp only [this]
    exact (integrable_const e).indicator (hZ.compl.prod MeasurableSet.univ)
  · simp only [hr y hy]
    simpa using ((hasDerivAt_id z).const_mul e).hasDerivWithinAt
  · simp only [hr y hy]
    exact intervalIntegrable_const

/-- The uniform stretching of the whole bar is a motion of the bar with any cracks. -/
theorem intact_axial (Z : Set Y) {e₀ : Tensor} {e : ℝ} (he : e₀ (2, 2) = e) :
    IsAxial F H P Z ⟨fun _ => e₀, P * (2 * H * e)⟩ := by
  have h := (uniform_axial (F := F) (H := H) (P := P) MeasurableSet.empty he).mono
    (empty_subset Z)
  rwa [compl_empty, univ_prod_univ, indicator_univ] at h

/-- A uniform stretching of the lines outside `Z` gives a lower bound. `c` is the dissipation per
volume of the stretched lines, and the lines at rest dissipate nothing. -/
theorem le_creepPower_uniform {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n) (hH : 0 ≤ H) {Z : Set Y}
    (hZ : MeasurableSet Z) {K : Set (Motion (Y × ℝ) Tensor)} {e₀ : Tensor} {L c : ℝ}
    (young : ∀ s, inner ℝ s e₀ ≤ norton A n s + c)
    (hm : ⟨(Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => e₀, L⟩ ∈ K)
    (hne : (powers (bar F H) (norton A n) K).Nonempty) :
    L - 2 * H * F.real Zᶜ * c ≤ creepPower (bar F H) (norton A n) K := by
  have hS : MeasurableSet (Zᶜ ×ˢ (univ : Set ℝ)) := hZ.compl.prod MeasurableSet.univ
  refine le_csInf hne ?_
  rintro _ ⟨σ, hb, hi, rfl⟩
  obtain ⟨h1, h2⟩ := hb _ hm
  have hc : Integrable ((Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => c) (bar F H) :=
    (integrable_const c).indicator hS
  have h := integral_mono h1 (hi.add hc) fun x => by
    by_cases h : x.1 ∈ Z
    · simpa [h] using norton_nonneg hA hn (σ x)
    · simpa [h] using young (σ x)
  simp only [Pi.add_apply] at h
  rw [h2, integral_add hi hc, integral_indicator hS, setIntegral_const, bar_real hH,
    smul_eq_mul] at h
  linarith

/-- The power of the load less the dissipation, for a uniform stretching that goes with the stress
`P / a` on the area `a`. `c` is 1 for free contraction and `√3/2` for hindered contraction. -/
theorem load_sub_dissipation {A n a c : ℝ} (hn : 0 < n) (hP : 0 ≤ P) (ha : 0 < a) (hc : 0 ≤ c) :
    P * (2 * H * (c * (A * (c * (P / a)) ^ n)))
        - 2 * H * a * (n / (n + 1) * (A * (c * (P / a)) ^ (n + 1)))
      = 2 * H * a * (c ^ (n + 1) * A * (P / a) ^ (n + 1) / (n + 1)) := by
  have hs : 0 ≤ P / a := by positivity
  have hP' : P = P / a * a := by field_simp
  rw [mul_right_comm (c ^ (n + 1)), ← Real.mul_rpow hc hs,
    Real.rpow_add_one' (mul_nonneg hc hs) (by positivity)]
  nth_rw 1 [hP']
  generalize P / a = s
  field_simp
  ring

/-- **Theorem 3b.** The creep power is at least that of the bar without cracks, if the bar can
stretch uniformly. -/
theorem le_creepPower_bar {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P)
    (hF : 0 < F.real univ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hm : (⟨fun _ => stretch (A * (P / F.real univ) ^ n),
      P * (2 * H * (A * (P / F.real univ) ^ n))⟩ : Motion (Y × ℝ) Tensor) ∈ K)
    (hne : (powers (bar F H) (norton A n) K).Nonempty) :
    2 * H * F.real univ * (A * (P / F.real univ) ^ (n + 1) / (n + 1))
      ≤ creepPower (bar F H) (norton A n) K := by
  have h := le_creepPower_uniform hA.le hn.le hH.le MeasurableSet.empty
    (norton_young hA hn (s₀ := P / F.real univ) (by positivity)) (by simpa using hm) hne
  have e := load_sub_dissipation (H := H) (A := A) hn hP hF zero_le_one
  simp only [one_mul, Real.one_rpow] at e
  rwa [compl_empty, e] at h

end Bar

/-! ## The upper bound as a function of the uncracked area -/

section Bar
variable {Y : Type*} [MeasurableSpace Y] {F : Measure Y} [IsFiniteMeasure F] {H P A n : ℝ}

/-- The bound of Theorem 3a as a function of the uncracked area `a`. It is 0 at `a = 0`, where no
stress carries the load. -/
def barPower (H P A n a : ℝ) : ℝ := 2 * H * a * (A * (P / a) ^ (n + 1) / (n + 1))

/-- A factor on the constant `A` of the creep law is a factor on the bound. -/
theorem barPower_scale (r a : ℝ) : barPower H P (r * A) n a = r * barPower H P A n a := by
  unfold barPower
  ring

/-- The bound falls as the uncracked area rises. -/
theorem barPower_anti (hA : 0 ≤ A) (hn : 0 ≤ n) (hH : 0 ≤ H) (hP : 0 ≤ P) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : barPower H P A n b ≤ barPower H P A n a := by
  have hb := ha.trans_le hab
  have e : ∀ c, 0 < c → barPower H P A n c = 2 * H * A / (n + 1) * (P * (P / c) ^ n) := by
    intro c hc
    rw [barPower, Real.rpow_add_one' (by positivity) (by positivity)]
    field_simp
  rw [e a ha, e b hb]
  gcongr

/-- The stress `strips` is one of the fields over which the creep power is the least value. -/
theorem powers_bar_nonempty (hH : 0 < H) (hn : 0 ≤ n) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hK : ∀ m ∈ K, IsAxial F H P Z m) : (powers (bar F H) (norton A n) K).Nonempty :=
  ⟨_, strips F P Z, strips_balances hH hZ hF hK,
    (uniform_power A hn hH.le hZ _ (strips_eq F P Z)).1, rfl⟩

/-- **Theorem 3c.** For a bundle of wires that are free to contract, of which the cracks cut some,
the bound of Theorem 3a is the creep power itself. All axial motions are admitted. -/
theorem creepPower_bundle (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) :
    creepPower (bar F H) (norton A n) {m | IsAxial F H P Z m} = barPower H P A n (F.real Zᶜ) := by
  refine le_antisymm (creepPower_bar_le hA.le hn.le hH hP hZ hF fun m h => h) ?_
  have h := le_creepPower_uniform hA.le hn.le hH.le hZ
    (norton_young hA hn (s₀ := P / F.real Zᶜ) (by positivity))
    (K := {m | IsAxial F H P Z m}) (uniform_axial hZ (stretch_axial _))
    (powers_bar_nonempty hH hn.le hZ hF fun m h => h)
  have e := load_sub_dissipation (H := H) (A := A) hn hP hF zero_le_one
  simp only [one_mul, Real.one_rpow] at e
  rwa [e] at h

/-! ## The least time of growth -/

/-- Theorem 2 for a bar whose creep power is estimated with the constant `A₀` at the start and with
`A₁` later. -/
theorem life_of_estimates {X : Type*} [MeasurableSpace X] {D q S T a₀ A₀ A₁ : ℝ}
    (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 ≤ A₁) (hn : 0 ≤ n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (low : 0 < F.real (Z 0)ᶜ → barPower H P A₀ n (F.real univ) ≤ g.Ω 0)
    (high : ∀ t ∈ Icc 0 T, 0 < F.real (Z t)ᶜ → g.Ω t ≤ barPower H P A₁ n (F.real (Z t)ᶜ))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0)
      = barPower H P A₁ n (F.real univ - a₀ - α 1) - barPower H P A₀ n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P A₁ n (F.real univ - a₀ - α (i + 2))
        - barPower H P A₁ n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have left : ∀ t ∈ Icc 0 T, F.real univ - a₀ - g.area t ≤ F.real (Z t)ᶜ := by
    intro t ht
    rw [measureReal_compl (hZ t ht)]
    linarith [harea t ht]
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine g.life hD hq hS hT k α
    (fun i => if i = 0 then barPower H P A₀ n (F.real univ)
      else barPower H P A₁ n (F.real univ - a₀ - α i)) p α0 αm reached ?_ ?_ hp pm ?_
  · have := left 0 z0
    rw [g.area_zero] at this
    have := room 0 (Nat.zero_le k)
    rw [α0] at this
    simpa using low (by linarith)
  · intro i hi t ht hat
    have hr := room (i + 1) hi
    have hl := left t ht
    rw [hat] at hl
    simpa using (high t ht (hr.trans_le hl)).trans (barPower_anti hA hn hH.le hP hr hl)
  · intro i hi
    rcases i with _ | i
    · simpa using first hi
    · simpa using slope i hi

/-- **Theorem 4.** A bar of section `F univ` under the constant load `P`, with any number of cracks
of any shape in one cross-section. Their area is at most `a₀` at the start, and all of its increase
is growth of the fronts. If the cracks grow by `α k` in the time `T`, then
`T ≥ Σ (α (i+1) - α i) / (D S (p i)^q)`, where the `p i` follow from the load, the size of the bar
and the creep law alone. -/
theorem bar_life {X : Type*} [MeasurableSpace X] {D q S T a₀ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 < A) (hn : 0 < n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (K : ℝ → Set (Motion (Y × ℝ) Tensor))
    (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (hK : ∀ t ∈ Icc 0 T, ∀ m ∈ K t, IsAxial F H P (Z t) m)
    (hstretch : (⟨fun _ => stretch (A * (P / F.real univ) ^ n),
      P * (2 * H * (A * (P / F.real univ) ^ n))⟩ : Motion (Y × ℝ) Tensor) ∈ K 0)
    (hΩ : ∀ t ∈ Icc 0 T, g.Ω t = creepPower (bar F H) (norton A n) (K t))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0)
      = barPower H P A n (F.real univ - a₀ - α 1) - barPower H P A n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P A n (F.real univ - a₀ - α (i + 2))
        - barPower H P A n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine life_of_estimates g hD hq hS hT hA.le hn.le hH hP Z hZ (fun h => ?_) (fun t ht h => ?_)
    harea k α p α0 αm reached room hp pm first slope
  · rw [hΩ 0 z0]
    exact le_creepPower_bar hA hn hH hP (h.trans_le (measureReal_mono (subset_univ _))) hstretch
      (powers_bar_nonempty hH hn.le (hZ 0 z0) h (hK 0 z0))
  · rw [hΩ t ht]
    exact creepPower_bar_le hA.le hn.le hH hP (hZ t ht) h (hK t ht)

end Bar

end CrackLife
