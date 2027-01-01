module

public import CrackLife.Bar

/-!
# A bar whose lateral contraction is hindered in one direction

The second axis is the one along which no strain is possible. The bar is free to contract along the
first axis.

* `wallFactor`: the factor `(√3/2)^(n+1)` on the creep power.
* `squeeze`, `walled`: the stretching without strain along the second axis, and its stress.
* `le_creepPower_walled`, `creepPower_walled_le`, `creepPower_walled_bundle`: the estimates of the
  creep power.
* `walled_life`, `partly_walled_life`, `walled_life_free`: Theorem 4 with these estimates.
* `wall_gain`: the effect of the factor on the least time.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLife

/-! ## The factor and the fields -/

section Hindered
variable {Y : Type*} [MeasurableSpace Y] {F : Measure Y} [IsFiniteMeasure F] {H P A n : ℝ}

/-- The factor of hindered contraction on the constant `A` of the creep law. -/
def wallFactor (n : ℝ) : ℝ := (√3 / 2) ^ (n + 1)

theorem wallFactor_pos (n : ℝ) : 0 < wallFactor n := Real.rpow_pos_of_pos (by positivity) _

/-- The factor of hindered contraction is at most 1. -/
theorem wallFactor_le_one (hn : 0 ≤ n) : wallFactor n ≤ 1 := by
  have h : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  exact Real.rpow_le_one (by positivity) (by linarith) (by linarith)

/-- For `n = 3` the factor is 9/16. -/
theorem wallFactor_three : wallFactor 3 = 9 / 16 := by
  rw [wallFactor, show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
    show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Uniform stretching at the rate `e` without strain along the second axis. -/
def squeeze (e : ℝ) : Tensor :=
  WithLp.toLp 2 fun i => if i = (2, 2) then e else if i = (0, 0) then -e else 0

theorem squeeze_axial (e : ℝ) : squeeze e (2, 2) = e := by simp [squeeze]

theorem squeeze_wall (e : ℝ) : squeeze e (1, 1) = 0 := by simp [squeeze]

/-- Tension `s` along the third axis with the stress `s/2` along the second one. -/
def walled (s : ℝ) : Tensor :=
  WithLp.toLp 2 fun i => if i = (2, 2) then s else if i = (1, 1) then s / 2 else 0

theorem mises_walled {s : ℝ} (hs : 0 ≤ s) : mises (walled s) = √3 / 2 * s := by
  have h : ‖dev (walled s)‖ = √(1 / 2 * s ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, dev, walled, trace]
    ring
  rw [mises, h, ← Real.sqrt_mul (by norm_num),
    show 3 / 2 * (1 / 2 * s ^ 2) = 3 * (s / 2) ^ 2 by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by positivity)]
  ring

/-- The creep power per volume under the stress `walled s`: that of the tension `s` with the factor
of hindered contraction. -/
theorem norton_walled {s : ℝ} (hs : 0 ≤ s) :
    norton A n (walled s) = wallFactor n * A * s ^ (n + 1) / (n + 1) := by
  rw [norton, mises_walled hs, Real.mul_rpow (by positivity) hs, wallFactor]
  ring

/-- No stress does more power in the motion `squeeze e` than `2/√3 e` times its equivalent
stress. -/
theorem inner_squeeze_le (s : Tensor) {e : ℝ} (he : 0 ≤ e) :
    inner ℝ s (squeeze e) ≤ mises s * (2 / √3 * e) := by
  have h2 : ‖squeeze e‖ = √2 * e := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq he, ← Real.sqrt_mul (by norm_num)]
    congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, squeeze, Real.sqrt_sq he]
    ring
  have h3 : √(3 / 2) * (2 / √3) = √2 := by
    have : √3 ≠ 0 := by positivity
    have : √2 ≠ 0 := by positivity
    rw [Real.sqrt_div (by norm_num)]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [inner_dev s _ (by simp [trace, squeeze])]
  calc inner ℝ (dev s) (squeeze e) ≤ ‖dev s‖ * ‖squeeze e‖ := real_inner_le_norm _ _
    _ = ‖dev s‖ * (√(3 / 2) * (2 / √3) * e) := by rw [h2, h3]
    _ = mises s * (2 / √3 * e) := by
        rw [mises]
        ring

/-- Young's inequality for the motion `squeeze`. -/
theorem squeeze_young {b : ℝ} (hA : 0 < A) (hn : 0 < n) (hb : 0 ≤ b) (s : Tensor) :
    inner ℝ s (squeeze (√3 / 2 * (A * b ^ n)))
      ≤ norton A n s + n / (n + 1) * (A * b ^ (n + 1)) := by
  have h := mul_le_mul_of_nonneg_left (young_two hn (mises_nonneg s) hb) hA.le
  calc inner ℝ s (squeeze (√3 / 2 * (A * b ^ n)))
      ≤ mises s * (2 / √3 * (√3 / 2 * (A * b ^ n))) := inner_squeeze_le s (by positivity)
    _ = A * (mises s * b ^ n) := by field_simp
    _ ≤ _ := h
    _ = _ := by
        unfold norton
        ring

/-! ## Estimates of the creep power -/

/-- The stretching rate of the lines that meet no crack, if the lines share the load equally and
their contraction is hindered. -/
def wallRate (F : Measure Y) (P A n : ℝ) (Z : Set Y) : ℝ :=
  √3 / 2 * (A * (√3 / 2 * (P / F.real Zᶜ)) ^ n)

/-- Motion in which only the lines that meet no crack are stretched. -/
def wallMotion (F : Measure Y) (H P A n : ℝ) (Z : Set Y) : Motion (Y × ℝ) Tensor :=
  ⟨(Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => squeeze (wallRate F P A n Z),
    P * (2 * H * wallRate F P A n Z)⟩

/-- **Hindered contraction, lower estimate.** If the lines outside `Z` can be stretched uniformly
without strain along the second axis while the others stay at rest, the creep power is at least the
estimate for the area outside `Z`. For `Z = ∅` this is the uniform stretching of the whole bar. -/
theorem le_creepPower_walled (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hm : wallMotion F H P A n Z ∈ K) (hne : (powers (bar F H) (norton A n) K).Nonempty) :
    barPower H P (wallFactor n * A) n (F.real Zᶜ) ≤ creepPower (bar F H) (norton A n) K := by
  have h := le_creepPower_uniform hA.le hn.le hH.le hZ
    (squeeze_young hA hn (b := √3 / 2 * (P / F.real Zᶜ)) (by positivity)) hm hne
  rwa [wallRate, load_sub_dissipation hn hP hF (by positivity)] at h

/-- The lower estimate for the uniform stretching of the whole bar. -/
theorem le_creepPower_intact (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P)
    (hF : 0 < F.real univ) {K : Set (Motion (Y × ℝ) Tensor)} (hm : wallMotion F H P A n ∅ ∈ K)
    (hne : (powers (bar F H) (norton A n) K).Nonempty) :
    barPower H P (wallFactor n * A) n (F.real univ) ≤ creepPower (bar F H) (norton A n) K := by
  have h := le_creepPower_walled hA hn hH hP MeasurableSet.empty (by rwa [compl_empty]) hm hne
  rwa [compl_empty] at h

/-- The stress field `strips` with half of the axial stress along the second axis. -/
def wallStrips (F : Measure Y) (P : ℝ) (Z : Set Y) (x : Y × ℝ) : Tensor := by
  classical exact if x.1 ∈ Z then 0 else walled (P / F.real Zᶜ)

/-- **Hindered contraction, upper estimate.** With any cracks the creep power is at most
`(√3/2)^(n+1)` times the estimate of Theorem 3a. -/
theorem creepPower_walled_le (hA : 0 ≤ A) (hn : 0 ≤ n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hK : ∀ m ∈ K, IsAxial F H P Z m ∧ ∀ x, m.rate x (1, 1) = 0) :
    creepPower (bar F H) (norton A n) K ≤ barPower H P (wallFactor n * A) n (F.real Zᶜ) ∧
      (powers (bar F H) (norton A n) K).Nonempty := by
  -- the stress along the second axis does no work, so this field is in equilibrium as `strips` is
  have b : Balances (bar F H) K (wallStrips F P Z) := by
    intro m hm
    have e : (fun x => inner ℝ (wallStrips F P Z x) (m.rate x))
        = fun x => inner ℝ (strips F P Z x) (m.rate x) := by
      funext x
      by_cases h : x.1 ∈ Z
      · simp [wallStrips, strips, h]
      · simp [wallStrips, strips, h, tension, PiLp.inner_apply, walled, Fintype.sum_prod_type,
          Fin.sum_univ_three, (hK m hm).2 x]
    rw [e]
    exact strips_balances hH hZ hF (fun m hm => (hK m hm).1) m hm
  have e : wallStrips F P Z
      = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => walled (P / F.real Zᶜ) := by
    funext x
    by_cases h : x.1 ∈ Z <;> simp [wallStrips, h]
  obtain ⟨i, v⟩ := uniform_power (F := F) A hn hH.le hZ _ e
  refine ⟨(creepPower_le (norton_nonneg hA hn) b i).trans_eq ?_, _, _, b, i, rfl⟩
  rw [v, norton_walled (by positivity), barPower]

/-- For a bundle of wires whose contraction is hindered, and of which the cracks cut some, both
estimates are the creep power itself. -/
theorem creepPower_walled_bundle (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) :
    creepPower (bar F H) (norton A n) {m | IsAxial F H P Z m ∧ ∀ x, m.rate x (1, 1) = 0}
      = barPower H P (wallFactor n * A) n (F.real Zᶜ) := by
  obtain ⟨up, ne⟩ := creepPower_walled_le
    (K := {m | IsAxial F H P Z m ∧ ∀ x, m.rate x (1, 1) = 0}) hA.le hn.le hH hP hZ hF fun m h => h
  refine le_antisymm up (le_creepPower_walled hA hn hH hP hZ hF
    ⟨uniform_axial hZ (squeeze_axial _), fun x => ?_⟩ ne)
  by_cases h : x.1 ∈ Z <;> simp [wallMotion, h, squeeze_wall]

/-! ## The least time of growth -/

/-- **Theorem 4 with hindered contraction.** No motion has a strain along the second axis, and the
uniform stretching without this strain is possible. Then Theorem 4 holds if the constant `A` of the
creep law is multiplied by `(√3/2)^(n+1)` in all estimates. -/
theorem walled_life {X : Type*} [MeasurableSpace X] {D q S T a₀ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 < A) (hn : 0 < n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (K : ℝ → Set (Motion (Y × ℝ) Tensor))
    (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (hK : ∀ t ∈ Icc 0 T, ∀ m ∈ K t, IsAxial F H P (Z t) m ∧ ∀ x, m.rate x (1, 1) = 0)
    (hstretch : wallMotion F H P A n ∅ ∈ K 0)
    (hΩ : ∀ t ∈ Icc 0 T, g.Ω t = creepPower (bar F H) (norton A n) (K t))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0)
      = barPower H P (wallFactor n * A) n (F.real univ - a₀ - α 1)
        - barPower H P (wallFactor n * A) n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P (wallFactor n * A) n (F.real univ - a₀ - α (i + 2))
        - barPower H P (wallFactor n * A) n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine life_of_estimates g hD hq hS hT (mul_pos (wallFactor_pos n) hA).le hn.le hH hP Z hZ
    (fun h => ?_) (fun t ht h => ?_) harea k α p α0 αm reached room hp pm first slope
  · rw [hΩ 0 z0]
    exact le_creepPower_intact hA hn hH hP (h.trans_le (measureReal_mono (subset_univ _))) hstretch
      (creepPower_walled_le hA.le hn.le hH hP (hZ 0 z0) h (hK 0 z0)).2
  · rw [hΩ t ht]
    exact (creepPower_walled_le hA.le hn.le hH hP (hZ t ht) h (hK t ht)).1

/-- **Theorem 4 with contraction that is hindered in part.** Motions may have a strain along the
second axis. The uniform stretching without this strain is possible. Then Theorem 4 holds if the
estimate at the start is multiplied by `(√3/2)^(n+1)`. -/
theorem partly_walled_life {X : Type*} [MeasurableSpace X] {D q S T a₀ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 < A) (hn : 0 < n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (K : ℝ → Set (Motion (Y × ℝ) Tensor))
    (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (hK : ∀ t ∈ Icc 0 T, ∀ m ∈ K t, IsAxial F H P (Z t) m)
    (hstretch : wallMotion F H P A n ∅ ∈ K 0)
    (hΩ : ∀ t ∈ Icc 0 T, g.Ω t = creepPower (bar F H) (norton A n) (K t))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0)
      = barPower H P A n (F.real univ - a₀ - α 1) - barPower H P (wallFactor n * A) n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P A n (F.real univ - a₀ - α (i + 2))
        - barPower H P A n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine life_of_estimates g hD hq hS hT hA.le hn.le hH hP Z hZ (fun h => ?_) (fun t ht h => ?_)
    harea k α p α0 αm reached room hp pm first slope
  · rw [hΩ 0 z0]
    exact le_creepPower_intact hA hn hH hP (h.trans_le (measureReal_mono (subset_univ _))) hstretch
      (powers_bar_nonempty hH hn.le (hZ 0 z0) h (hK 0 z0))
  · rw [hΩ t ht]
    exact creepPower_bar_le hA.le hn.le hH hP (hZ t ht) h (hK t ht)

/-- **Gain of the least time.** The factor `c = (√3/2)^(n+1)` on all estimates multiplies the sum by
`c^(-q)`. -/
theorem wall_gain {q : ℝ} (k : ℕ) (δ p : ℕ → ℝ) (hp : ∀ i < k, 0 ≤ p i) :
    ∑ i ∈ Finset.range k, δ i * (wallFactor n * p i) ^ (-q)
      = wallFactor n ^ (-q) * ∑ i ∈ Finset.range k, δ i * p i ^ (-q) :=
  sum_scale (wallFactor_pos n) k δ p hp

/-- **Theorem 4 with the estimates for free contraction is on the safe side if no motion has a
strain along the second axis.** The conditions are those of `walled_life`, and the estimates are
those of Theorem 4 without the factor. The factor `c ≤ 1` is missing in all slopes, which only makes
the sum shorter. -/
theorem walled_life_free {X : Type*} [MeasurableSpace X] {D q S T a₀ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 < A) (hn : 0 < n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (K : ℝ → Set (Motion (Y × ℝ) Tensor))
    (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (hK : ∀ t ∈ Icc 0 T, ∀ m ∈ K t, IsAxial F H P (Z t) m ∧ ∀ x, m.rate x (1, 1) = 0)
    (hstretch : wallMotion F H P A n ∅ ∈ K 0)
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
  have c := wallFactor_pos n
  have h := walled_life g hD hq hS hT hA hn hH hP Z K hZ hK hstretch hΩ harea k α
    (fun i => wallFactor n * p i) α0 αm reached room (fun i hi => mul_pos c (hp i hi))
    (fun i hi => mul_le_mul_of_nonneg_left (pm i hi) c.le)
    (fun h => by rw [barPower_scale, barPower_scale, ← mul_sub, ← first h, mul_assoc])
    (fun i hi => by rw [barPower_scale, barPower_scale, ← mul_sub, ← slope i hi, mul_assoc])
  rw [wall_gain k (fun i => α (i + 1) - α i) p fun i hi => (hp i hi).le] at h
  refine le_trans (le_mul_of_one_le_left (Finset.sum_nonneg fun i hi => ?_) ?_) h
  · have := αm (Nat.lt_succ_self i)
    have := hp i (Finset.mem_range.1 hi)
    exact mul_nonneg (by linarith) (by positivity)
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos c (wallFactor_le_one hn.le) (by linarith)

end Hindered

end CrackLife
