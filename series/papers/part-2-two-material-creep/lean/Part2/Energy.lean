module

public import Part2.Approach
public import Part2.Bars

/-!
# Many bars, continued: the elastic energy, and two bars as a case

The energy theorem of Boyle and Spence says that the elastic energy of the difference between the
stresses and the steady state never rises. For bars in parallel it is proved here (`U1`), with
what the paper takes from it: a bound on the stress of one slice (`U2` to `U2b`), the energy
difference after elastic loading (`U3`) and the comparison of its two bounds with those of Part M
(`U4`, `U5`). `M5` and `M6` tie the two-bar statements to those for many bars.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

open Part1

namespace Part2

section

variable {E₁ E₂ φ₁ φ₂ P m T : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}

/-- **M5 (two bars are a case of many).** A two-bar structure is a structure of many bars with two
members, whose mismatch strains are `0` and `m`. -/
theorem IsTwoBar.isBars (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    IsBars ![E₁, E₂] ![φ₁, φ₂] ![f₁, f₂] P ![0, m] T (fun t => σ₁ t / E₁ + c₁ t) ![σ₁, σ₂]
      ![c₁, c₂] :=
  { equil := fun t ht => by simpa [Fin.sum_univ_two] using h.equil t ht
    compat := by
      simp only [Fin.forall_fin_two]
      exact ⟨fun t _ => by simp, fun t ht => by simpa using (h.compat t ht).symm⟩
    init := by simpa [Fin.forall_fin_two] using ⟨h.init₁, h.init₂⟩
    cont := by simpa [Fin.forall_fin_two] using ⟨h.cont₁, h.cont₂⟩
    creep := by
      simp only [Fin.forall_fin_two]
      exact ⟨fun t ht => by simpa using h.creep₁ t ht,
        fun t ht => by simpa using h.creep₂ t ht⟩ }

/-- **M6 (for two bars the spread is the allowance).** Let bar 2 start at `s₀` and have the
steady-state stress `s ≤ s₀`, with the partner's stresses from equilibrium. Then the start
over-strains of the two bars have opposite signs, `q₁ ≤ 0 ≤ q₂`, and
`q₂ − q₁ = Z·(s₀ − s)/E₂`, the allowance of `S2a`. -/
theorem twoBar_spread_eq_allowance {s₀ s : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁)
    (hφ₂ : 0 < φ₂) (hs : s ≤ s₀) :
    (partnerStress φ₁ φ₂ P s₀ - partnerStress φ₁ φ₂ P s) / E₁ ≤ 0 ∧ 0 ≤ (s₀ - s) / E₂ ∧
      (s₀ - s) / E₂ - (partnerStress φ₁ φ₂ P s₀ - partnerStress φ₁ φ₂ P s) / E₁ =
        followUp E₁ E₂ φ₁ φ₂ / E₂ * (s₀ - s) := by
  refine ⟨div_nonpos_of_nonpos_of_nonneg ?_ hE₁.le,
    div_nonneg (sub_nonneg.mpr hs) hE₂.le, ?_⟩
  · unfold partnerStress
    rw [← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hφ₁.le
  · unfold partnerStress followUp
    field_simp
    ring

end

section

variable {ι : Type*} [Fintype ι] {E φ s m : ι → ℝ} {f : ι → ℝ → ℝ} {P T r : ℝ}
  {ε : ℝ → ℝ} {σ c : ι → ℝ → ℝ}

/-- **Elastic energy of the stress difference** from the state `s`, per unit volume:
`Σ φᵢ·(σᵢ − sᵢ)²/(2·Eᵢ)`. -/
noncomputable def differenceEnergy (E φ s : ι → ℝ) (σ : ι → ℝ) : ℝ :=
  ∑ i, φ i * (σ i - s i) ^ 2 / (2 * E i)

/-- **U1 (the energy of the difference never rises).** For bars in parallel under a fixed load,
with creep laws that are non-decreasing in stress and a steady state `s`, the elastic energy of
the difference between the stresses and the steady state is non-increasing in time. This is
Result 1 of Boyle and Spence for this structure. -/
theorem bars_energy_antitone [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (h : IsBars E φ f P m T ε σ c) :
    AntitoneOn (fun t => differenceEnergy E φ s fun i => σ i t) (Icc 0 T) := by
  set K := ∑ i, φ i * E i with hK
  have hKpos : 0 < K :=
    Finset.sum_pos (fun i _ => mul_pos (hφ i) (hE i)) Finset.univ_nonempty
  have hσ : ∀ i, ∀ t ∈ Icc 0 T, σ i t = E i * (ε t - c i t - m i) := by
    intro i t ht
    have := h.compat i t ht
    have := (hE i).ne'
    rw [← h.compat i t ht]
    field_simp
    ring
  -- the load fixes the total strain, which therefore has a right derivative
  have hε : ∀ t ∈ Icc 0 T, ε t = (P + ∑ i, φ i * E i * (c i t + m i)) / K := by
    intro t ht
    rw [eq_div_iff hKpos.ne', ← h.equil t ht, hK, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ i t ht]
    ring
  set e' : ℝ → ℝ := fun t => (∑ i, φ i * E i * f i (σ i t)) / K with he'
  have hsub : ∀ t ∈ Ico 0 T, Icc 0 T ∈ 𝓝[Ici t] t := fun t ht =>
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  have hεd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ε (e' t) (Ici t) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun u => (P + ∑ i, φ i * E i * (c i u + m i)) / K) (e' t)
        (Ici t) t := by
      refine HasDerivWithinAt.div_const (HasDerivWithinAt.const_add P ?_) K
      exact HasDerivWithinAt.fun_sum fun i _ =>
        ((h.creep i t ht).add_const (m i)).const_mul (φ i * E i)
    refine h1.congr_of_eventuallyEq ?_ (hε t (Ico_subset_Icc_self ht))
    filter_upwards [hsub t ht] with u hu using hε u hu
  have hσd : ∀ i, ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (σ i) (E i * (e' t - f i (σ i t))) (Ici t) t := by
    intro i t ht
    have h1 := (((hεd t ht).sub (h.creep i t ht)).sub_const (m i)).const_mul (E i)
    refine h1.congr_of_eventuallyEq ?_ (hσ i t (Ico_subset_Icc_self ht))
    filter_upwards [hsub t ht] with u hu using hσ i u hu
  have hεc : ContinuousOn ε (Icc 0 T) := by
    refine ContinuousOn.congr ?_ hε
    exact (continuousOn_const.add (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul ((h.cont i).add continuousOn_const))).div_const K
  have hσc : ∀ i, ContinuousOn (σ i) (Icc 0 T) := fun i =>
    (continuousOn_const.mul ((hεc.sub (h.cont i)).sub continuousOn_const)).congr (hσ i)
  have hVc : ContinuousOn (fun t => differenceEnergy E φ s fun i => σ i t) (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_const.mul (((hσc i).sub continuousOn_const).pow 2)).div_const _
  have hVd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => differenceEnergy E φ s fun i => σ i t)
      (∑ i, φ i * (σ i t - s i) * (e' t - f i (σ i t))) (Ici t) t := by
    intro t ht
    refine HasDerivWithinAt.fun_sum fun i _ => ?_
    have h1 := ((((hσd i t ht).sub_const (s i)).pow 2).const_mul (φ i)).div_const (2 * E i)
    refine h1.congr_deriv ?_
    have := (hE i).ne'
    field_simp
    ring
  have hneg : ∀ t ∈ Ico 0 T, ∑ i, φ i * (σ i t - s i) * (e' t - f i (σ i t)) ≤ 0 := by
    intro t ht
    -- both sets of stresses carry the same load
    have h0 : ∑ i, φ i * (σ i t - s i) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, h.equil t (Ico_subset_Icc_self ht), hs, sub_self]
    have h1 : ∑ i, φ i * (σ i t - s i) * (e' t - f i (σ i t)) =
        (e' t - r) * ∑ i, φ i * (σ i t - s i) -
          ∑ i, φ i * ((σ i t - s i) * (f i (σ i t) - f i (s i))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hr i]
      ring
    rw [h1, h0, mul_zero, zero_sub, neg_nonpos]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hφ i).le ?_
    rcases le_total (s i) (σ i t) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hf i hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hf i hle))
  intro x hx y hy hxy
  exact comparison (a := x) (b := y)
    (v := fun _ => differenceEnergy E φ s fun i => σ i x) (v' := fun _ => 0)
    (hVc.mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => hVd t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩) continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) le_rfl
    (fun t ht _ => hneg t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩) y ⟨hxy, le_rfl⟩

/-- The start value of the energy of the difference, in the start over-strains:
`Σ φᵢ·Eᵢ·qᵢ²/2`. -/
theorem differenceEnergy_start (hE : ∀ i, 0 < E i) :
    (differenceEnergy E φ s fun i => σ i 0) = ∑ i, φ i * E i * overStrain E s σ i ^ 2 / 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hE i).ne'
  unfold overStrain
  field_simp

/-- **U2 (what the energy says about one bar).** Under the conditions of `U1` the stress of bar
`i` stays within `√(2·Eᵢ·U₀/φᵢ)` of its steady-state stress, with the start energy
`U₀ = Σ φⱼ·Eⱼ·qⱼ²/2`. For a given `U₀` the bound grows as `φᵢ^(−1/2)` when the share of the bar
tends to zero, as for one slice of a layer that is cut ever finer. `U2a` gives it for a layer of one
bar, where `U₀` tends to zero with the share if the over-strain of the layer stays bounded. -/
theorem bars_stress_le_energy [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (h : IsBars E φ f P m T ε σ c) :
    ∀ i, ∀ t ∈ Icc 0 T, |σ i t - s i| ≤
      √(2 * E i * (∑ j, φ j * E j * overStrain E s σ j ^ 2 / 2) / φ i) := by
  intro i t ht
  have h1 := bars_energy_antitone hE hφ hf hs hr h ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only at h1
  rw [differenceEnergy_start hE] at h1
  have h2 : φ i * (σ i t - s i) ^ 2 / (2 * E i) ≤ differenceEnergy E φ s fun i => σ i t :=
    Finset.single_le_sum (f := fun i => φ i * (σ i t - s i) ^ 2 / (2 * E i))
      (fun j _ => div_nonneg (mul_nonneg (hφ j).le (sq_nonneg _))
        (mul_pos two_pos (hE j)).le) (Finset.mem_univ i)
  have h3 := h2.trans h1
  apply Real.abs_le_sqrt
  rw [div_le_iff₀ (mul_pos two_pos (hE i))] at h3
  rw [le_div_iff₀ (hφ i)]
  linarith

/-- **U3 (energy difference after elastic loading).** Let all bars start at one elastic strain
`e`, and let the start and the steady state carry the same load. Then the elastic energy of the
steady state exceeds that of the start by `Σ φᵢ·Eᵢ·qᵢ²/2`. -/
theorem elastic_energy_difference {e : ℝ} (hE : ∀ i, 0 < E i) (h0 : ∀ i, σ i 0 = E i * e)
    (hload : ∑ i, φ i * σ i 0 = ∑ i, φ i * s i) :
    (∑ i, φ i * s i ^ 2 / (2 * E i)) - ∑ i, φ i * σ i 0 ^ 2 / (2 * E i) =
      ∑ i, φ i * E i * overStrain E s σ i ^ 2 / 2 := by
  have hz : ∑ i, φ i * (σ i 0 - s i) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hload, sub_self]
  have hz' : ∑ i, e * (φ i * (σ i 0 - s i)) = 0 := by rw [← Finset.mul_sum, hz, mul_zero]
  have key : ∀ i, φ i * s i ^ 2 / (2 * E i) - φ i * σ i 0 ^ 2 / (2 * E i) =
      φ i * E i * overStrain E s σ i ^ 2 / 2 - e * (φ i * (σ i 0 - s i)) := by
    intro i
    have := (hE i).ne'
    unfold overStrain
    rw [h0 i]
    field_simp
    ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [key]
  rw [Finset.sum_sub_distrib, hz', sub_zero]

end

/-- **U2a (the bound of `U2` for a layer of one bar).** For two bars whose start and steady-state
stresses carry one load, `φ₁E₁q₁ + φ₂E₂q₂ = 0`, the bound of `U2` for bar 2 is `√Z·E₂·|q₂|`: its
stress difference at the start times the square root of the follow-up factor. -/
theorem energy_bound_twoBar {E₁ E₂ φ₁ φ₂ q₁ q₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hq : φ₁ * E₁ * q₁ + φ₂ * E₂ * q₂ = 0) :
    √(2 * E₂ * (φ₁ * E₁ * q₁ ^ 2 / 2 + φ₂ * E₂ * q₂ ^ 2 / 2) / φ₂) =
      √(followUp E₁ E₂ φ₁ φ₂) * (E₂ * |q₂|) := by
  have hq₁ : q₁ = -(φ₂ * E₂ / (φ₁ * E₁)) * q₂ := by
    field_simp
    linarith
  have h1 : 2 * E₂ * (φ₁ * E₁ * q₁ ^ 2 / 2 + φ₂ * E₂ * q₂ ^ 2 / 2) / φ₂ =
      followUp E₁ E₂ φ₁ φ₂ * (E₂ * q₂) ^ 2 := by
    rw [hq₁]
    unfold followUp
    field_simp
    ring
  rw [h1, Real.sqrt_mul (followUp_pos hE₁ hE₂ hφ₁ hφ₂).le, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos hE₂]

/-- **U2b (both terms of the energy, for a layer of one bar).** For two bars under a fixed load with
creep laws that are non-decreasing in stress and a steady state `s₁`, `s₂`, the energy of `U1` keeps
the stress of bar 2 within its start difference `|σ₂(0) − s₂| = E₂·|q₂|` of the steady state. `U2a`
keeps one of the two terms and is wider by the factor `√Z`. -/
theorem energy_bound_twoBar_start {E₁ E₂ φ₁ φ₂ P m T s₁ s₂ r : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hf₁ : Monotone f₁)
    (hf₂ : Monotone f₂) (hs : φ₁ * s₁ + φ₂ * s₂ = P) (hr₁ : f₁ s₁ = r) (hr₂ : f₂ s₂ = r)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    ∀ t ∈ Icc 0 T, |σ₂ t - s₂| ≤ |σ₂ 0 - s₂| := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 := bars_energy_antitone (s := ![s₁, s₂]) (r := r) (by simp [Fin.forall_fin_two, hE₁, hE₂])
    (by simp [Fin.forall_fin_two, hφ₁, hφ₂]) (by simp [Fin.forall_fin_two, hf₁, hf₂])
    (by simpa [Fin.sum_univ_two] using hs) (by simp [Fin.forall_fin_two, hr₁, hr₂]) h.isBars h0 ht
    ht.1
  -- the shared load gives the stress of bar 1, so the energy is one square
  have key : ∀ u ∈ Icc 0 T, φ₁ * (σ₁ u - s₁) ^ 2 / (2 * E₁) + φ₂ * (σ₂ u - s₂) ^ 2 / (2 * E₂) =
      φ₂ * followUp E₁ E₂ φ₁ φ₂ / (2 * E₂) * (σ₂ u - s₂) ^ 2 := by
    intro u hu
    have h2 : σ₁ u - s₁ = -(φ₂ / φ₁) * (σ₂ u - s₂) := by
      have := h.equil u hu
      field_simp
      linarith
    rw [h2]
    unfold followUp
    field_simp
    ring
  simp only [differenceEnergy, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [key t ht, key 0 h0] at h1
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  exact sq_le_sq.mp (le_of_mul_le_mul_left h1 (by positivity))

/-- **U4 (which bound is tighter: the layer sheds).** Two bars after elastic loading: start
stress of the layer `s₀ = E₂·P/(φ₁E₁ + φ₂E₂)`, steady-state stress `s < s₀`, over-strains `q₂ > 0`
and `q₁` with `φ₁E₁q₁ + φ₂E₂q₂ = 0`, and `S = (φ₁E₁q₁² + φ₂E₂q₂²)/(2P)`. Then the bound `−q₁` of
Part M is below the energy bound `(n + 2)·S` exactly when the layer sheds more than `2/(n + 2)` of
its start stress. -/
theorem spread_lt_energy_iff {E₁ E₂ φ₁ φ₂ P n q₁ q₂ s₀ s : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hP : 0 < P) (hn : 0 < n)
    (hs₀ : s₀ = E₂ * P / (φ₁ * E₁ + φ₂ * E₂)) (hs : s < s₀) (hq₂ : q₂ = (s₀ - s) / E₂)
    (hq : φ₁ * E₁ * q₁ + φ₂ * E₂ * q₂ = 0) :
    -q₁ < (n + 2) * ((φ₁ * E₁ * q₁ ^ 2 + φ₂ * E₂ * q₂ ^ 2) / (2 * P)) ↔
      2 / (n + 2) * s₀ < s₀ - s := by
  have hD : 0 < φ₁ * E₁ + φ₂ * E₂ := by positivity
  have hq₂pos : 0 < q₂ := hq₂ ▸ div_pos (sub_pos.mpr hs) hE₂
  have hq₁ : q₁ = -(φ₂ * E₂ / (φ₁ * E₁)) * q₂ := by
    field_simp
    linarith
  have hd : s₀ - s = E₂ * q₂ := by
    rw [hq₂]
    field_simp
  have h1 : (n + 2) * ((φ₁ * E₁ * q₁ ^ 2 + φ₂ * E₂ * q₂ ^ 2) / (2 * P)) - -q₁ =
      φ₂ * E₂ * q₂ / (φ₁ * E₁ * (2 * P)) *
        ((n + 2) * (φ₁ * E₁ + φ₂ * E₂) * q₂ - 2 * P) := by
    rw [hq₁]
    field_simp
    ring
  have h2 : s₀ - s - 2 / (n + 2) * s₀ = E₂ / ((n + 2) * (φ₁ * E₁ + φ₂ * E₂)) *
      ((n + 2) * (φ₁ * E₁ + φ₂ * E₂) * q₂ - 2 * P) := by
    rw [hd, hs₀]
    field_simp
  rw [← sub_pos, h1, ← sub_pos (b := 2 / (n + 2) * s₀), h2,
    mul_pos_iff_of_pos_left (by positivity), mul_pos_iff_of_pos_left (by positivity)]

/-- **U5 (which bound is tighter: the layer gains).** As `U4`, with the layer below its
steady-state stress, `q₂ < 0`. The energy bound `(n + 2)·S` is
`(n + 2)·φ₂·Z·(s − s₀)/(2P)` times the bound `−q₂` of Part M. For given stresses the factor tends
to zero with the share `φ₂` of the layer, and the energy bound is then the tighter one. -/
theorem energy_over_spread {E₁ E₂ φ₁ φ₂ P n q₁ q₂ s₀ s : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hφ₁ : 0 < φ₁) (hP : 0 < P) (hq₂ : q₂ = (s₀ - s) / E₂)
    (hq : φ₁ * E₁ * q₁ + φ₂ * E₂ * q₂ = 0) :
    (n + 2) * ((φ₁ * E₁ * q₁ ^ 2 + φ₂ * E₂ * q₂ ^ 2) / (2 * P)) =
      (n + 2) * φ₂ * followUp E₁ E₂ φ₁ φ₂ * (s - s₀) / (2 * P) * -q₂ := by
  have hq₁ : q₁ = -(φ₂ * E₂ / (φ₁ * E₁)) * q₂ := by
    field_simp
    linarith
  rw [hq₁, hq₂]
  unfold followUp
  field_simp
  ring

/-- **U5a (the factor of `U5` for a thin layer).** With the shares `1 − x` and `x`, the start
after elastic loading and the steady state of strength ratio `ρ`, the factor of `U5` tends to
zero as `x` does. -/
theorem energy_over_spread_thin {E₁ E₂ P n ρ : ℝ} (hE₁ : 0 < E₁) :
    Tendsto (fun x => (n + 2) * x * followUp E₁ E₂ (1 - x) x *
      (ρ * P / (1 - x + x * ρ) - E₂ * P / ((1 - x) * E₁ + x * E₂)) / (2 * P)) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun x => (n + 2) * x * followUp E₁ E₂ (1 - x) x *
      (ρ * P / (1 - x + x * ρ) - E₂ * P / ((1 - x) * E₁ + x * E₂)) / (2 * P)) 0 := by
    unfold followUp
    refine ContinuousAt.div_const ?_ _
    refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) (ContinuousAt.add continuousAt_const
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hE₁.ne'])))) ?_
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)).sub
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hE₁.ne']))
  simpa using hc.tendsto

end Part2
