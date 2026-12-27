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
  that starts higher than the bulk has more in a dwell that is long enough (`H4c`).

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
theorem nortonSlice_strain_behind {E A n k σ0L σ0B t : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hk : 1 < k) (hσB : 0 < σ0B) (hσL : 0 < σ0L) (ht : 0 < t)
    (htr : t ≤ (k ^ ((n - 1) / n) * σ0L ^ (1 - n) - σ0B ^ (1 - n)) /
      ((n - 1) * E * A * (1 - k ^ (-1 / n)))) :
    (σ0L - nortonRelax E (A / k) n 1 σ0L t) / E < (σ0B - nortonRelax E A n 1 σ0B t) / E := by
  have hAk : 0 < A / k := div_pos hA (by linarith)
  set g : ℝ → ℝ := fun x =>
    (σ0B - nortonRelax E A n 1 σ0B x) / E - (σ0L - nortonRelax E (A / k) n 1 σ0L x) / E with hg
  have dB := nortonRelax_isDwell (T := t) hE hA hn one_pos hσB
  have dL := nortonRelax_isDwell (T := t) hE hAk hn one_pos hσL
  have hcont : ContinuousOn g (Icc 0 t) :=
    ((continuousOn_const.sub dB.cont).div_const E).sub
      ((continuousOn_const.sub dL.cont).div_const E)
  have hmono : StrictMonoOn g (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    have h1 := (((nortonRelax_hasDerivAt hE hA hn hσB hx.1).const_sub σ0B).div_const E).sub
      (((nortonRelax_hasDerivAt hE hAk hn hσL hx.1).const_sub σ0L).div_const E)
    have h2 : deriv g x = norton A n (nortonRelax E A n 1 σ0B x) -
        norton (A / k) n (nortonRelax E (A / k) n 1 σ0L x) := by
      refine (h1.congr_deriv ?_).deriv
      field_simp
    rw [h2, sub_pos, ← not_le, nortonSlice_rate_crossover hE hA hn hk hσB hσL hx.1.le, not_le]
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

/-- **H4c (a slice that starts higher gets ahead in a long dwell).** Under the conditions of `H4`,
if the slice starts its dwell above the bulk, its creep strain exceeds that of the bulk in every
dwell that is long enough. With `H4b`: for a start between one and `k^(1/n)` times the bulk's,
which of the two has more creep strain depends on the length of the dwell. -/
theorem nortonSlice_eventually_ahead {E A n k σ0L σ0B : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hk : 0 < k) (hstart : σ0B < σ0L) :
    ∀ᶠ t in atTop, (σ0B - nortonRelax E A n 1 σ0B t) / E <
      (σ0L - nortonRelax E (A / k) n 1 σ0L t) / E := by
  have hB := ((nortonRelax_tendsto_zero (σ₀ := σ0B) hE hA hn).const_sub σ0B).div_const E
  have hL :=
    ((nortonRelax_tendsto_zero (σ₀ := σ0L) hE (div_pos hA hk) hn).const_sub σ0L).div_const E
  refine hB.eventually_lt hL ?_
  rw [sub_zero, sub_zero]
  exact div_lt_div_of_pos_right hstart hE

/-- **H4d (the crossover for every solution).** With Norton's law a dwell has one stress history
(statement `A1` of Part I), so `H4`, `H4b` and `H4c` hold for the slice and the bulk themselves. Let
both relax for the time `T` at fixed strain with one modulus, `n > 1` and `k > 1`, from positive
stresses. The creep rate of the slice is at least that of the bulk exactly from `t_r` on, and up to
`t_r` its creep strain is below the bulk's. -/
theorem slice_crossover {E A n k σ0L σ0B T : ℝ} {σL σB : ℝ → ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 1 < n) (hk : 1 < k) (hσB : 0 < σ0B) (hσL : 0 < σ0L)
    (hL : IsDwell E (fun _ => 1) (norton (A / k) n) σ0L T σL)
    (hB : IsDwell E (fun _ => 1) (norton A n) σ0B T σB) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (norton A n (σB t) ≤ norton (A / k) n (σL t) ↔
      (k ^ ((n - 1) / n) * σ0L ^ (1 - n) - σ0B ^ (1 - n)) /
        ((n - 1) * E * A * (1 - k ^ (-1 / n))) ≤ t) ∧
      (0 < t → t ≤ (k ^ ((n - 1) / n) * σ0L ^ (1 - n) - σ0B ^ (1 - n)) /
        ((n - 1) * E * A * (1 - k ^ (-1 / n))) → (σ0L - σL t) / E < (σ0B - σB t) / E) := by
  have hAk : 0 < A / k := div_pos hA (by linarith)
  have hn0 : 0 < n := by linarith
  have eB : σB t = nortonRelax E A n 1 σ0B t :=
    dwell_unique hE (fun _ _ => one_pos) (norton_properties hA.le hn0).1 hB
      (nortonRelax_isDwell hE hA hn one_pos hσB) ht
  have eL : σL t = nortonRelax E (A / k) n 1 σ0L t :=
    dwell_unique hE (fun _ _ => one_pos) (norton_properties hAk.le hn0).1 hL
      (nortonRelax_isDwell hE hAk hn one_pos hσL) ht
  rw [eB, eL]
  exact ⟨nortonSlice_rate_crossover hE hA hn hk hσB hσL ht.1,
    fun h0 htr => nortonSlice_strain_behind hE hA hn hk hσB hσL h0 htr⟩

/-- **H4e (every dwell that is long enough).** Under the conditions of `H4d`, if the slice starts
above the bulk, there is a length `T₀` such that in every dwell of a length `T ≥ T₀` the slice ends
with more creep strain than the bulk. -/
theorem slice_ahead_in_long_dwell {E A n k σ0L σ0B : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hk : 0 < k) (hσB : 0 < σ0B) (hstart : σ0B < σ0L) :
    ∃ T₀, ∀ T ≥ T₀, ∀ σL σB : ℝ → ℝ, IsDwell E (fun _ => 1) (norton (A / k) n) σ0L T σL →
      IsDwell E (fun _ => 1) (norton A n) σ0B T σB → (σ0B - σB T) / E < (σ0L - σL T) / E := by
  have hAk : 0 < A / k := div_pos hA hk
  have hn0 : 0 < n := by linarith
  obtain ⟨T₁, h⟩ := eventually_atTop.1 (nortonSlice_eventually_ahead hE hA hn hk hstart)
  refine ⟨max T₁ 0, fun T hT σL σB hL hB => ?_⟩
  have iT : T ∈ Icc 0 T := ⟨(le_max_right _ _).trans hT, le_rfl⟩
  rw [dwell_unique hE (fun _ _ => one_pos) (norton_properties hA.le hn0).1 hB
      (nortonRelax_isDwell hE hA hn one_pos hσB) iT,
    dwell_unique hE (fun _ _ => one_pos) (norton_properties hAk.le hn0).1 hL
      (nortonRelax_isDwell hE hAk hn one_pos (hσB.trans hstart)) iT]
  exact h T ((le_max_left _ _).trans hT)

end Part5
