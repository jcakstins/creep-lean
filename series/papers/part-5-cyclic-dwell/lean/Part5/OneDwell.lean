module

public import Part5.CyclicDwell

/-!
# One dwell: where the follow-up comes from, and the slice against the bulk

* The follow-up relation of `IsFollowUpBars` follows from a section in series with an elastic
  structure whose ends are held (`F0`). For a homogeneous section it is the dwell of Part I
  with the constant follow-up factor `Zs` (`F0a`).
* The factor `Zᵢ` of a slice as a ratio of rates, with its bounds (`F6a`).
* The criterion of `H1a` as a ratio of start stresses to the power `n` (`H1b`).
* Up to the crossover time of `H4` the slice has less creep strain than the bulk (`H4b`). A slice
  that starts with more elastic strain than the bulk has more in a dwell that is long enough
  (`H4c`).
* For Norton's law and any moduli, one slice has at least the creep strain of another in every
  dwell exactly when it starts with at least its creep rate and at least its elastic strain
  (`H5`, `H5a`). For a slice `m` times as stiff as the bulk both are conditions on the ratio of the
  start stresses (`H5b`).

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

open Part1 Part2

namespace Part5

/-- **F0 (elastic follow-up from a structure in series).** A section of length `L`, cross-section
`a` and mean modulus `Ē` is in series with an elastic structure of compliance `C` (extension per
unit force), and the ends of the two together are held. The force is `a·S(t)` with `S` the mean
stress, so the total extension `L·ε + C·a·S` does not change. Then

    ε(t) − ε(0) = (Z − 1)·(S(0) − S(t))/Ē   with   Z = 1 + C·a·Ē/L.

`Z ≥ 1`, and `Z = 1`, a strain-controlled dwell, exactly when the structure is rigid. -/
theorem followUp_of_series {L a Ebar C T : ℝ} {ε S : ℝ → ℝ} (hL : 0 < L) (ha : 0 < a)
    (hE : 0 < Ebar) (hC : 0 ≤ C)
    (hheld : ∀ t ∈ Icc 0 T, L * ε t + C * (a * S t) = L * ε 0 + C * (a * S 0)) :
    (∀ t ∈ Icc 0 T, ε t - ε 0 = (1 + C * a * Ebar / L - 1) * (S 0 - S t) / Ebar) ∧
      1 ≤ 1 + C * a * Ebar / L ∧ (1 + C * a * Ebar / L = 1 ↔ C = 0) := by
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have h : ε t - ε 0 = C * a * (S 0 - S t) / L := by
      rw [eq_div_iff hL.ne']
      linarith [hheld t ht]
    rw [h]
    field_simp
    ring
  · have : 0 ≤ C * a * Ebar / L := by positivity
    linarith
  · constructor
    · intro h
      have h1 : C * a * Ebar / L = 0 := by linarith
      have h2 : C * (a * Ebar / L) = 0 := by rw [← h1]; ring
      exact (mul_eq_zero.mp h2).resolve_right (by positivity)
    · rintro rfl
      simp

/-- **F0a (a homogeneous section).** Let `σ` be a dwell of the single-point model of Part I with
the constant follow-up factor `Zs`, the modulus `E` and the creep law `f`. Then slices that all
have this modulus, this law and this stress, with the creep strain `Zs·(σ₀ − σ)/E`, are a dwell in
the sense of `IsFollowUpBars` with the same `Zs`, whatever their areas. -/
theorem homogeneous_isFollowUpBars {ι : Type*} [Fintype ι] [Nonempty ι] {E Zs σ₀ T : ℝ}
    {φ : ι → ℝ} {f σ : ℝ → ℝ} (hE : 0 < E) (hφ : ∀ i, 0 < φ i) (hZ : 0 < Zs)
    (hd : IsDwell E (fun _ => Zs) f σ₀ T σ) :
    IsFollowUpBars (fun _ : ι => E) φ (fun _ => f) Zs (fun _ => 0) T
      (fun t => σ t / E + Zs * (σ₀ - σ t) / E) (fun _ => σ) (fun _ t => Zs * (σ₀ - σ t) / E) := by
  have hsum : 0 < ∑ i, φ i := Finset.sum_pos (fun i _ => hφ i) Finset.univ_nonempty
  refine ⟨fun t _ => ?_, fun _ t _ => add_zero _, fun _ => ?_, fun _ => ?_, fun _ t ht => ?_⟩
  · simp only [← Finset.sum_mul, hd.init]
    field_simp
    ring
  · simp [hd.init]
  · exact (continuousOn_const.mul (continuousOn_const.sub hd.cont)).div_const E
  · refine ((((hd.deriv t ht).const_sub σ₀).const_mul Zs).div_const E).congr_deriv ?_
    field_simp

/-- The follow-up factor of a slice with the creep rate `r` in a section with the mean creep rate
`a` and the structural factor `Zs`: the factor with which a single point of the same modulus and
creep rate would relax at the same stress rate. -/
noncomputable def sliceFactor (Zs a r : ℝ) : ℝ := r / (r - (1 - 1 / Zs) * a)

/-- **F6a (the follow-up factor of a slice).** Let the slice creep at the rate `r > 0` and the
section at the mean rate `a`. Unless the stress of the slice stands still, the rate of `F6` is
`−Eᵢ·r/Zᵢ` with `Zᵢ = r/(r − (1 − 1/Zs)·a)`. If `r ≥ a`, then `1 ≤ Zᵢ ≤ Zs`. If `r ≤ a` and the
stress falls, then `Zᵢ ≥ Zs`. With `Zs = 1`, `Zᵢ = 1`. -/
theorem sliceFactor_spec {Ei Zs a r : ℝ} (hZ : 1 ≤ Zs) (ha : 0 ≤ a) (hr : 0 < r) :
    (r ≠ (1 - 1 / Zs) * a → Ei * ((1 - 1 / Zs) * a - r) = -(Ei * r / sliceFactor Zs a r)) ∧
      (a ≤ r → 1 ≤ sliceFactor Zs a r ∧ sliceFactor Zs a r ≤ Zs) ∧
      (r ≤ a → (1 - 1 / Zs) * a < r → Zs ≤ sliceFactor Zs a r) ∧
      sliceFactor 1 a r = 1 := by
  have hZ0 : 0 < Zs := by linarith
  have hw0 : 0 ≤ 1 - 1 / Zs := by
    rw [sub_nonneg, div_le_one hZ0]
    exact hZ
  have hw1 : 1 - 1 / Zs < 1 := by
    have : 0 < 1 / Zs := by positivity
    linarith
  have hinv : (1 - (1 - 1 / Zs)) * Zs = 1 := by
    field_simp
    ring
  refine ⟨fun hne => ?_, fun hra => ?_, fun hra hfall => ?_, ?_⟩
  · have hd : r - (1 - 1 / Zs) * a ≠ 0 := sub_ne_zero.mpr hne
    rw [sliceFactor]
    field_simp
    ring
  · have h1 : (1 - 1 / Zs) * a ≤ (1 - 1 / Zs) * r := mul_le_mul_of_nonneg_left hra hw0
    have hd : 0 < r - (1 - 1 / Zs) * a := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [sliceFactor, le_div_iff₀ hd]
      have := mul_nonneg hw0 ha
      linarith
    · rw [sliceFactor, div_le_iff₀ hd]
      have h2 : Zs * ((1 - 1 / Zs) * a) ≤ Zs * ((1 - 1 / Zs) * r) :=
        mul_le_mul_of_nonneg_left h1 hZ0.le
      have h3 : Zs * ((1 - 1 / Zs) * r) = Zs * r - r := by field_simp
      linarith
  · have h1 : (1 - 1 / Zs) * r ≤ (1 - 1 / Zs) * a := mul_le_mul_of_nonneg_left hra hw0
    rw [sliceFactor, le_div_iff₀ (by linarith)]
    have h2 : Zs * ((1 - 1 / Zs) * r) ≤ Zs * ((1 - 1 / Zs) * a) :=
      mul_le_mul_of_nonneg_left h1 hZ0.le
    have h3 : Zs * ((1 - 1 / Zs) * r) = Zs * r - r := by field_simp
    linarith
  · rw [sliceFactor]
    simp [hr.ne']

/-- **H1b (the criterion as a ratio of start stresses).** For positive start stresses the condition
`k^(1/n)·σ0B ≤ σ0L` of `H1a` is `(σ0L/σ0B)ⁿ ≥ k`. -/
theorem criterion_iff {n k σ0L σ0B : ℝ} (hn : 0 < n) (hk : 0 < k) (hσB : 0 < σ0B)
    (hσL : 0 < σ0L) : k ≤ (σ0L / σ0B) ^ n ↔ k ^ (1 / n) * σ0B ≤ σ0L := by
  rw [← le_div_iff₀ hσB, one_div]
  exact (Real.rpow_inv_le_iff_of_pos hk.le (div_pos hσL hσB).le hn).symm

/-- The closed form of Norton relaxation has the ordinary derivative `−E·A·σⁿ`. -/
theorem nortonRelax_hasDerivAt {E A n σ₀ t : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hσ₀ : 0 < σ₀) (ht : 0 < t) :
    HasDerivAt (nortonRelax E A n 1 σ₀) (-(E * norton A n (nortonRelax E A n 1 σ₀ t))) t := by
  have hu : 0 < σ₀ ^ (1 - n) + (n - 1) * (E * A / 1) * t := by
    have h1 : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
    have h2 : 0 ≤ (n - 1) * (E * A / 1) * t := by
      have : 0 < n - 1 := by linarith
      positivity
    linarith
  have hn1 : 1 - n ≠ 0 := by linarith
  have h1 := (((hasDerivAt_id t).const_mul ((n - 1) * (E * A / 1))).const_add
    (σ₀ ^ (1 - n))).rpow_const (p := 1 / (1 - n)) (Or.inl hu.ne')
  refine h1.congr_deriv ?_
  unfold nortonRelax
  rw [norton_of_nonneg (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le,
    show 1 / (1 - n) * n = 1 / (1 - n) - 1 by field_simp; ring]
  simp only [id]
  field_simp
  ring

/-- **H4b (the slice is still behind at the crossover time).** Under the conditions of `H4`, at
every time `t > 0` up to `t_r` the creep strain of the slice is below that of the bulk. When the
creep rates cross, the creep strains have not: the slice overtakes later or not within the dwell. -/
theorem nortonSlice_strain_behind {E A n m k σ0L σ0B t : ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 1 < n) (hm : 0 < m) (hk : 0 < k) (hmk : m < k ^ (1 / n)) (hσB : 0 < σ0B)
    (hσL : 0 < σ0L) (ht : 0 < t)
    (htr : t ≤ (k ^ ((n - 1) / n) * σ0L ^ (1 - n) - σ0B ^ (1 - n)) /
      ((n - 1) * E * A * (1 - m * k ^ (-1 / n)))) :
    (σ0L - nortonRelax (m * E) (A / k) n 1 σ0L t) / (m * E) <
      (σ0B - nortonRelax E A n 1 σ0B t) / E := by
  have hAk : 0 < A / k := div_pos hA hk
  have hmE : 0 < m * E := mul_pos hm hE
  set g : ℝ → ℝ := fun x => (σ0B - nortonRelax E A n 1 σ0B x) / E -
    (σ0L - nortonRelax (m * E) (A / k) n 1 σ0L x) / (m * E) with hg
  have dB := nortonRelax_isDwell (T := t) hE hA hn one_pos hσB
  have dL := nortonRelax_isDwell (T := t) hmE hAk hn one_pos hσL
  have hcont : ContinuousOn g (Icc 0 t) :=
    ((continuousOn_const.sub dB.cont).div_const E).sub
      ((continuousOn_const.sub dL.cont).div_const (m * E))
  have hmono : StrictMonoOn g (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    have h1 := (((nortonRelax_hasDerivAt hE hA hn hσB hx.1).const_sub σ0B).div_const E).sub
      (((nortonRelax_hasDerivAt hmE hAk hn hσL hx.1).const_sub σ0L).div_const (m * E))
    have h2 : deriv g x = norton A n (nortonRelax E A n 1 σ0B x) -
        norton (A / k) n (nortonRelax (m * E) (A / k) n 1 σ0L x) := by
      refine (h1.congr_deriv ?_).deriv
      field_simp
    rw [h2, sub_pos, ← not_le, nortonSlice_rate_crossover hE hA hn hm hk hmk hσB hσL hx.1.le,
      not_le]
    exact hx.2.trans_le htr
  have h0 : g 0 = 0 := by
    simp only [hg]
    rw [dB.init, dL.init]
    simp
  have := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  rw [h0] at this
  exact sub_pos.mp this

/-- Norton relaxation at fixed strain takes the stress to zero. -/
theorem nortonRelax_tendsto_zero {E A n σ₀ : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) :
    Tendsto (nortonRelax E A n 1 σ₀) atTop (𝓝 0) := by
  have hc : 0 < (n - 1) * (E * A / 1) := by
    have : 0 < n - 1 := by linarith
    positivity
  have hp : 0 < 1 / (n - 1) := one_div_pos.mpr (by linarith)
  have h1 : Tendsto (fun t : ℝ => σ₀ ^ (1 - n) + (n - 1) * (E * A / 1) * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hc)
  refine ((tendsto_rpow_neg_atTop hp).comp h1).congr fun t => ?_
  have hexp : -(1 / (n - 1)) = 1 / (1 - n) := by
    rw [← neg_sub n 1, div_neg]
  simp only [Function.comp, nortonRelax, hexp]

/-- **H4c (a slice that starts with more elastic strain gets ahead in a long dwell).** Two slices
follow Norton's law with exponent `n > 1`, each with its own modulus and coefficient. If slice `L`
starts its dwell with more elastic strain than slice `B`, its creep strain exceeds that of `B` in
every dwell that is long enough. With `H4b`: for a slice `m < k^(1/n)` times as stiff as the bulk
and a start between `m` and `k^(1/n)` times the bulk's, which of the two has more creep strain
depends on the length of the dwell. -/
theorem nortonSlice_eventually_ahead {EL EB AL AB n σ0L σ0B : ℝ} (hEL : 0 < EL) (hEB : 0 < EB)
    (hAL : 0 < AL) (hAB : 0 < AB) (hn : 1 < n) (hstart : σ0B / EB < σ0L / EL) :
    ∀ᶠ t in atTop, (σ0B - nortonRelax EB AB n 1 σ0B t) / EB <
      (σ0L - nortonRelax EL AL n 1 σ0L t) / EL := by
  have hB := ((nortonRelax_tendsto_zero (σ₀ := σ0B) hEB hAB hn).const_sub σ0B).div_const EB
  have hL := ((nortonRelax_tendsto_zero (σ₀ := σ0L) hEL hAL hn).const_sub σ0L).div_const EL
  refine hB.eventually_lt hL ?_
  rwa [sub_zero, sub_zero]

/-- **H4d (the crossover for every solution).** With Norton's law a dwell has one stress history
(statement `A1` of Part I), so `H4`, `H4b` and `H4c` hold for the slice and the bulk themselves.
Let both relax for the time `T` at fixed strain from positive stresses, with `n > 1` and the slice
`m < k^(1/n)` times as stiff as the bulk. The creep rate of the slice is at least that of the bulk
exactly from `t_r` on, and up to `t_r` its creep strain is below the bulk's. -/
theorem slice_crossover {E A n m k σ0L σ0B T : ℝ} {σL σB : ℝ → ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 1 < n) (hm : 0 < m) (hk : 0 < k) (hmk : m < k ^ (1 / n)) (hσB : 0 < σ0B)
    (hσL : 0 < σ0L) (hL : IsDwell (m * E) (fun _ => 1) (norton (A / k) n) σ0L T σL)
    (hB : IsDwell E (fun _ => 1) (norton A n) σ0B T σB) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (norton A n (σB t) ≤ norton (A / k) n (σL t) ↔
      (k ^ ((n - 1) / n) * σ0L ^ (1 - n) - σ0B ^ (1 - n)) /
        ((n - 1) * E * A * (1 - m * k ^ (-1 / n))) ≤ t) ∧
      (0 < t → t ≤ (k ^ ((n - 1) / n) * σ0L ^ (1 - n) - σ0B ^ (1 - n)) /
        ((n - 1) * E * A * (1 - m * k ^ (-1 / n))) →
          (σ0L - σL t) / (m * E) < (σ0B - σB t) / E) := by
  have hAk : 0 < A / k := div_pos hA hk
  have hmE : 0 < m * E := mul_pos hm hE
  have hn0 : 0 < n := by linarith
  have eB : σB t = nortonRelax E A n 1 σ0B t :=
    dwell_unique hE (fun _ _ => one_pos) (norton_properties hA.le hn0).1 hB
      (nortonRelax_isDwell hE hA hn one_pos hσB) ht
  have eL : σL t = nortonRelax (m * E) (A / k) n 1 σ0L t :=
    dwell_unique hmE (fun _ _ => one_pos) (norton_properties hAk.le hn0).1 hL
      (nortonRelax_isDwell hmE hAk hn one_pos hσL) ht
  rw [eB, eL]
  exact ⟨nortonSlice_rate_crossover hE hA hn hm hk hmk hσB hσL ht.1,
    fun h0 htr => nortonSlice_strain_behind hE hA hn hm hk hmk hσB hσL h0 htr⟩

/-- **H4e (every dwell that is long enough).** Under the conditions of `H4c`, if slice `L` starts
with more elastic strain than slice `B`, there is a length `T₀` such that in every dwell of a length
`T ≥ T₀` slice `L` ends with more creep strain than slice `B`. -/
theorem slice_ahead_in_long_dwell {EL EB AL AB n σ0L σ0B : ℝ} (hEL : 0 < EL) (hEB : 0 < EB)
    (hAL : 0 < AL) (hAB : 0 < AB) (hn : 1 < n) (hσL : 0 < σ0L) (hσB : 0 < σ0B)
    (hstart : σ0B / EB < σ0L / EL) :
    ∃ T₀, ∀ T ≥ T₀, ∀ σL σB : ℝ → ℝ, IsDwell EL (fun _ => 1) (norton AL n) σ0L T σL →
      IsDwell EB (fun _ => 1) (norton AB n) σ0B T σB →
        (σ0B - σB T) / EB < (σ0L - σL T) / EL := by
  have hn0 : 0 < n := by linarith
  obtain ⟨T₁, h⟩ :=
    eventually_atTop.1 (nortonSlice_eventually_ahead hEL hEB hAL hAB hn hstart)
  refine ⟨max T₁ 0, fun T hT σL σB hL hB => ?_⟩
  have iT : T ∈ Icc 0 T := ⟨(le_max_right _ _).trans hT, le_rfl⟩
  rw [dwell_unique hEB (fun _ _ => one_pos) (norton_properties hAB.le hn0).1 hB
      (nortonRelax_isDwell hEB hAB hn one_pos hσB) iT,
    dwell_unique hEL (fun _ _ => one_pos) (norton_properties hAL.le hn0).1 hL
      (nortonRelax_isDwell hEL hAL hn one_pos hσL) iT]
  exact h T ((le_max_left _ _).trans hT)

/-! ### The complete criterion for Norton's law, for any moduli -/

/-- A Norton dwell in elastic strain: with `x = σ/E` it is the dwell of unit modulus and the
coefficient `A·Eⁿ`. -/
theorem nortonDwell_elasticStrain {E A n σ₀ T : ℝ} {σ : ℝ → ℝ} (hE : 0 < E)
    (h : IsDwell E (fun _ => 1) (norton A n) σ₀ T σ) :
    IsDwell 1 (fun _ => 1) (norton (A * E ^ n) n) (σ₀ / E) T (fun t => σ t / E) := by
  refine ⟨by rw [h.init], h.cont.div_const E, fun t ht => ?_⟩
  have hval : norton (A * E ^ n) n (σ t / E) = norton A n (σ t) := by
    unfold norton
    rcases le_or_gt 0 (σ t) with h0 | h0
    · rw [ite_eq_left (div_nonneg h0 hE.le), ite_eq_left h0, Real.div_rpow h0 hE.le]
      field_simp
    · rw [ite_eq_right (not_le.2 (div_neg_of_neg_of_pos h0 hE)), ite_eq_right (not_le.2 h0),
        ← neg_div, Real.div_rpow (by linarith) hE.le]
      field_simp
  refine ((h.deriv t ht).div_const E).congr_deriv ?_
  rw [hval]
  field_simp

/-- **H5 (more creep rate and more elastic strain at the start: more creep strain in every
dwell).** Two slices follow Norton's law with one exponent `n > 0`, each with its own modulus and
coefficient, and start strain-controlled dwells in tension or at zero stress. If slice `B` starts
with at most the creep rate and at most the elastic strain of slice `L`, its creep strain is at most
that of slice `L` at every instant. -/
theorem nortonSlices_creep_le {EL EB AL AB n σ0L σ0B T : ℝ} {σL σB : ℝ → ℝ} (hEL : 0 < EL)
    (hEB : 0 < EB) (hAL : 0 < AL) (hAB : 0 < AB) (hn : 0 < n) (hσL : 0 ≤ σ0L) (hσB : 0 ≤ σ0B)
    (hstrain : σ0B / EB ≤ σ0L / EL) (hrate : norton AB n σ0B ≤ norton AL n σ0L)
    (hL : IsDwell EL (fun _ => 1) (norton AL n) σ0L T σL)
    (hB : IsDwell EB (fun _ => 1) (norton AB n) σ0B T σB) :
    ∀ t ∈ Icc 0 T, (σ0B - σB t) / EB ≤ (σ0L - σL t) / EL := by
  intro t ht
  have dL := nortonDwell_elasticStrain hEL hL
  have dB := nortonDwell_elasticStrain hEB hB
  have cL : 0 < AL * EL ^ n := mul_pos hAL (Real.rpow_pos_of_pos hEL _)
  have cB : 0 < AB * EB ^ n := mul_pos hAB (Real.rpow_pos_of_pos hEB _)
  have pL := norton_properties cL.le hn
  have pB := norton_properties cB.le hn
  have xL : 0 ≤ σ0L / EL := div_nonneg hσL hEL.le
  have xB : 0 ≤ σ0B / EB := div_nonneg hσB hEB.le
  rw [sub_div, sub_div]
  rcases le_total (AB * EB ^ n) (AL * EL ^ n) with h | h
  · -- in elastic strain slice `B` creeps no faster at the same strain and starts no higher
    have := hardSlice_creep_le one_pos le_rfl pB.1 pL.1 pL.2.2 (fun s hs => by
      rw [norton_of_nonneg hs, norton_of_nonneg hs]
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs _)) xL hstrain dB dL t ht
    simpa using this
  · -- slice `L` creeps `k ≥ 1` times more slowly and starts at least `k^(1/n)` times higher
    set k := AB * EB ^ n / (AL * EL ^ n) with hk
    have hk1 : 1 ≤ k := (one_le_div cL).2 h
    have hk0 : 0 < k := by linarith
    have hAk : AB * EB ^ n / k = AL * EL ^ n := by
      rw [hk]
      field_simp
    have hstart : k ^ (1 / n) * (σ0B / EB) ≤ σ0L / EL := by
      have h1 : k * (σ0B / EB) ^ n ≤ (σ0L / EL) ^ n := by
        rw [norton_of_nonneg hσB, norton_of_nonneg hσL] at hrate
        rw [hk, Real.div_rpow hσB hEB.le, Real.div_rpow hσL hEL.le, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right hrate
          (by positivity : 0 ≤ EB ^ n * EL ^ n)
        nlinarith
      have h2 : (k ^ (1 / n)) ^ n = k := by
        rw [← Real.rpow_mul hk0.le, one_div, inv_mul_cancel₀ hn.ne', Real.rpow_one]
      rw [← h2, ← Real.mul_rpow (Real.rpow_nonneg hk0.le _) xB] at h1
      exact (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg hk0.le _) xB) xL hn).1 h1
    have := (nortonSlice_creep_ge one_pos one_pos
      (by rw [mul_one]; exact Real.one_le_rpow hk1 (by positivity)) cB hn hk0 xB hstart
      (by rw [hAk]; exact dL) dB t ht).2
    simpa using this

/-- In a dwell that is short enough the slice with the higher creep rate at the start has more creep
strain. -/
theorem slice_ahead_in_short_dwell {EL EB T σ0L σ0B : ℝ} {fL fB σL σB : ℝ → ℝ} (hEL : 0 < EL)
    (hEB : 0 < EB) (hT : 0 < T) (hrate : fB σ0B < fL σ0L)
    (hL : IsDwell EL (fun _ => 1) fL σ0L T σL) (hB : IsDwell EB (fun _ => 1) fB σ0B T σB) :
    ∃ t ∈ Ioc 0 T, (σ0B - σB t) / EB < (σ0L - σL t) / EL := by
  set g : ℝ → ℝ := fun t => (σ0L - σL t) / EL - (σ0B - σB t) / EB with hg
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hd : HasDerivWithinAt g (fL σ0L - fB σ0B) (Ioi 0) 0 := by
    have h1 := (((hL.deriv 0 h0).const_sub σ0L).div_const EL).sub
      (((hB.deriv 0 h0).const_sub σ0B).div_const EB)
    refine (h1.congr_deriv ?_).mono Ioi_subset_Ici_self
    rw [hL.init, hB.init]
    field_simp
  have hg0 : g 0 = 0 := by
    simp only [hg, hL.init, hB.init, sub_self, zero_div]
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd
  have hpos := hs.eventually (lt_mem_nhds (sub_pos.2 hrate))
  obtain ⟨t, h1, h2⟩ := (hpos.and (Ioc_mem_nhdsGT hT)).exists
  refine ⟨t, h2, ?_⟩
  rw [slope_def_field, hg0, sub_zero, sub_zero] at h1
  exact sub_pos.1 ((div_pos_iff_of_pos_right h2.1).1 h1)

/-- **H5a (the criterion is complete).** Two slices follow Norton's law with one exponent `n > 1`,
each with its own modulus and coefficient, and start strain-controlled dwells from positive
stresses. Slice `B` has at most the creep strain of slice `L` in the dwells of every length exactly
when it starts with at most the elastic strain and at most the creep rate of slice `L`. The creep
rate decides the short dwells and the elastic strain the long ones. -/
theorem nortonSlices_creep_le_iff {EL EB AL AB n σ0L σ0B : ℝ} (hEL : 0 < EL) (hEB : 0 < EB)
    (hAL : 0 < AL) (hAB : 0 < AB) (hn : 1 < n) (hσL : 0 < σ0L) (hσB : 0 < σ0B) :
    (∀ T, 0 ≤ T → ∀ σL σB : ℝ → ℝ, IsDwell EL (fun _ => 1) (norton AL n) σ0L T σL →
        IsDwell EB (fun _ => 1) (norton AB n) σ0B T σB →
          (σ0B - σB T) / EB ≤ (σ0L - σL T) / EL) ↔
      σ0B / EB ≤ σ0L / EL ∧ norton AB n σ0B ≤ norton AL n σ0L := by
  have hn0 : 0 < n := by linarith
  have dL : ∀ T, IsDwell EL (fun _ => 1) (norton AL n) σ0L T (nortonRelax EL AL n 1 σ0L) :=
    fun T => nortonRelax_isDwell hEL hAL hn one_pos hσL
  have dB : ∀ T, IsDwell EB (fun _ => 1) (norton AB n) σ0B T (nortonRelax EB AB n 1 σ0B) :=
    fun T => nortonRelax_isDwell hEB hAB hn one_pos hσB
  refine ⟨fun h => ⟨?_, ?_⟩, fun h T hT σL σB hL hB =>
    nortonSlices_creep_le hEL hEB hAL hAB hn0 hσL.le hσB.le h.1 h.2 hL hB T ⟨hT, le_rfl⟩⟩
  · by_contra hlt
    obtain ⟨T₀, hT₀⟩ :=
      slice_ahead_in_long_dwell hEB hEL hAB hAL hn hσB hσL (not_le.1 hlt)
    exact absurd (h (max T₀ 0) (le_max_right _ _) _ _ (dL _) (dB _))
      (not_le.2 (hT₀ _ (le_max_left _ _) _ _ (dB _) (dL _)))
  · by_contra hlt
    obtain ⟨t, ht, h1⟩ :=
      slice_ahead_in_short_dwell hEB hEL one_pos (not_le.1 hlt) (dB 1) (dL 1)
    exact absurd (h t ht.1.le _ _ (dL t) (dB t)) (not_le.2 h1)

/-- **H5b (the criterion as ratios of start stresses).** Let the slice be `m` times as stiff as the
bulk and creep `k` times more slowly at the same stress. It starts with at least the elastic strain
and at least the creep rate of the bulk exactly when its start stress is at least `max(m, k^(1/n))`
times the bulk's, and with at most both exactly when it is at most `min(m, k^(1/n))` times the
bulk's. -/
theorem start_criterion_iff {E A n m k σ0L σ0B : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 0 < n)
    (hm : 0 < m) (hk : 0 < k) (hσL : 0 ≤ σ0L) (hσB : 0 ≤ σ0B) :
    (σ0B / E ≤ σ0L / (m * E) ∧ norton A n σ0B ≤ norton (A / k) n σ0L ↔
        max m (k ^ (1 / n)) * σ0B ≤ σ0L) ∧
      (σ0L / (m * E) ≤ σ0B / E ∧ norton (A / k) n σ0L ≤ norton A n σ0B ↔
        σ0L ≤ min m (k ^ (1 / n)) * σ0B) := by
  have hq : 0 < k ^ (1 / n) := Real.rpow_pos_of_pos hk _
  have hqn : (k ^ (1 / n)) ^ n = k := by
    rw [← Real.rpow_mul hk.le, one_div, inv_mul_cancel₀ hn.ne', Real.rpow_one]
  have hval : norton A n σ0B = A / k * (k ^ (1 / n) * σ0B) ^ n := by
    rw [norton_of_nonneg hσB, Real.mul_rpow hq.le hσB, hqn]
    field_simp
  have hx : σ0L / (m * E) = σ0L / m / E := by rw [div_div]
  rw [hval, norton_of_nonneg hσL, mul_le_mul_iff_right₀ (div_pos hA hk),
    mul_le_mul_iff_right₀ (div_pos hA hk),
    Real.rpow_le_rpow_iff (mul_nonneg hq.le hσB) hσL hn,
    Real.rpow_le_rpow_iff hσL (mul_nonneg hq.le hσB) hn, hx, div_le_div_iff_of_pos_right hE,
    div_le_div_iff_of_pos_right hE, le_div_iff₀ hm, div_le_iff₀ hm, max_mul_of_nonneg _ _ hσB,
    min_mul_of_nonneg _ _ hσB, max_le_iff, le_min_iff, mul_comm σ0B m]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Part5
