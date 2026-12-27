module

public import Part3.Damage

/-!
# A layer that hardens under load, and a layer carburised before loading

A bulk and a layer of one modulus `E` share one strain and carry the mean stress `P`. They are
loaded while alike. The creep law of the layer then changes with time: at every instant its creep
rate at a given stress lies between that of the bulk and that of the layer in its final state. No
rate or order of the hardening is assumed.

* The stress of the layer stays between `P` and its final steady-state stress (`S1`).
* Its creep strain is therefore below the strain that the specimen has gained, by an amount that
  has a closed bound (`S2`).
* A layer that is hard before loading and starts above its steady-state stress is the opposite
  case: its creep strain exceeds the gain of the specimen, by an amount that rises to its start
  over-strain (`S3`).
* At one strain of the specimen, the layer that was hard before loading has therefore crept more
  than the layer that hardened under the load, by at most the elastic strain of the stress by
  which it started above the mean stress (`S4`).

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

open Part1 Part2

namespace Part3

/-- `IsHardeningLayer E φ fB fL P T ε σB σL cB cL` : a bulk of share `1 − φ` and a layer of share
`φ`, both of modulus `E`, that are loaded together to the mean stress `P` and creep under it. The
law `fL t` of the layer depends on the time `t`; `ε` is the total strain. There is no mismatch
strain, because the two are alike when they are loaded. -/
structure IsHardeningLayer (E φ : ℝ) (fB : ℝ → ℝ) (fL : ℝ → ℝ → ℝ) (P T : ℝ)
    (ε σB σL cB cL : ℝ → ℝ) : Prop where
  equil : ∀ t ∈ Icc 0 T, (1 - φ) * σB t + φ * σL t = P
  compatB : ∀ t ∈ Icc 0 T, σB t / E + cB t = ε t
  compatL : ∀ t ∈ Icc 0 T, σL t / E + cL t = ε t
  initB : cB 0 = 0
  initL : cL 0 = 0
  contB : ContinuousOn cB (Icc 0 T)
  contL : ContinuousOn cL (Icc 0 T)
  creepB : ∀ t ∈ Ico 0 T, HasDerivWithinAt cB (fB (σB t)) (Ici t) t
  creepL : ∀ t ∈ Ico 0 T, HasDerivWithinAt cL (fL t (σL t)) (Ici t) t

section

variable {E φ P T s : ℝ} {fB fEnd : ℝ → ℝ} {fL : ℝ → ℝ → ℝ} {ε σB σL cB cL : ℝ → ℝ}

/-- Both start at the mean stress. -/
theorem IsHardeningLayer.start (hE : 0 < E) (hT : 0 ≤ T)
    (h : IsHardeningLayer E φ fB fL P T ε σB σL cB cL) : σL 0 = P ∧ σB 0 = P := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have e1 := h.equil 0 h0
  have e2 := (h.compatB 0 h0).trans (h.compatL 0 h0).symm
  rw [h.initB, h.initL, add_zero, add_zero, div_left_inj₀ hE.ne'] at e2
  rw [e2] at e1
  constructor <;> linarith

/-- The stress of the layer from the two creep strains. -/
theorem IsHardeningLayer.stress_eq (hE : 0 < E)
    (h : IsHardeningLayer E φ fB fL P T ε σB σL cB cL) :
    ∀ t ∈ Icc 0 T, σL t = P - (1 - φ) * E * (cL t - cB t) := by
  intro t ht
  have e1 := h.equil t ht
  have e2 := (h.compatB t ht).trans (h.compatL t ht).symm
  have e3 : σB t = σL t + E * (cL t - cB t) := by
    field_simp at e2
    linarith
  rw [e3] at e1
  linarith

/-- **S1 (the stress of a layer that hardens under load).** Let the bulk creep by `fB` and the
finished layer by `fEnd`, both non-decreasing in stress, and let `s ≥ P` be the steady-state
stress of the finished layer: there the bulk, at `(P − φ·s)/(1 − φ)`, creeps at the same rate.
Let the creep rate of the layer at every tension and every instant lie between that of the
finished layer and that of the bulk, and let compression not lengthen the layer, nor tension shorten
the bulk. Then the stress of the layer stays between `P ≥ 0` and `s`, whatever the course of the
hardening. -/
theorem hardening_layer_stress (hE : 0 < E) (hφ : 0 < φ) (hφ' : φ < 1) (hfB : Monotone fB)
    (hfEnd : Monotone fEnd) (hs : fEnd s = fB ((P - φ * s) / (1 - φ))) (hP : 0 ≤ P)
    (hPs : P ≤ s) (hfB₀ : 0 ≤ fB 0)
    (hlaw : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ x → fEnd x ≤ fL t x ∧ fL t x ≤ fB x)
    (hlaw₀ : ∀ t ∈ Ico 0 T, ∀ x < 0, fL t x ≤ 0)
    (h : IsHardeningLayer E φ fB fL P T ε σB σL cB cL) :
    ∀ t ∈ Icc 0 T, P ≤ σL t ∧ σL t ≤ s := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hφ1 : 0 < 1 - φ := by linarith
  have hk : 0 < (1 - φ) * E := mul_pos hφ1 hE
  have hc : ContinuousOn σL (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_const.mul (h.contL.sub h.contB))).congr
      (h.stress_eq hE)
  have hd : ∀ u ∈ Ico 0 T,
      HasDerivWithinAt σL (-((1 - φ) * E) * (fL u (σL u) - fB (σB u))) (Ici u) u := by
    intro u hu
    have h1 := ((((h.creepL u hu).sub (h.creepB u hu)).const_mul ((1 - φ) * E)).const_sub P)
    refine (h1.congr_of_eventuallyEq ?_ (h.stress_eq hE u (Ico_subset_Icc_self hu))).congr_deriv
      (by ring)
    filter_upwards [mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1)] with v hv
    exact h.stress_eq hE v hv
  have hbulk : ∀ u ∈ Icc 0 T, σB u = (P - φ * σL u) / (1 - φ) := fun u hu => by
    rw [eq_div_iff hφ1.ne', ← h.equil u hu]
    ring
  constructor
  · -- below `P` the layer creeps no faster than the bulk
    refine comparison (u := fun _ => P) (u' := fun _ => 0) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) hc hd ((h.start hE hT).1.ge) ?_ t ht
    intro u hu hlt
    have h1 : σL u ≤ σB u := by
      rw [hbulk u (Ico_subset_Icc_self hu), le_div_iff₀ hφ1]
      nlinarith
    have h2 : fL u (σL u) ≤ fB (σB u) := by
      rcases lt_or_ge (σL u) 0 with h0 | h0
      · refine (hlaw₀ u hu _ h0).trans (hfB₀.trans (hfB ?_))
        rw [hbulk u (Ico_subset_Icc_self hu)]
        exact div_nonneg (by nlinarith) hφ1.le
      · exact (hlaw u hu _ h0).2.trans (hfB h1)
    have := mul_nonneg hk.le (sub_nonneg.mpr h2)
    linarith
  · -- above `s` it creeps no slower
    refine comparison (v := fun _ => s) (v' := fun _ => 0) hc hd continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) ((h.start hE hT).1.le.trans hPs) ?_ t ht
    intro u hu hlt
    have h1 : σB u ≤ (P - φ * s) / (1 - φ) := by
      rw [hbulk u (Ico_subset_Icc_self hu)]
      exact div_le_div_of_nonneg_right (by nlinarith) hφ1.le
    have h2 : fB (σB u) ≤ fL u (σL u) :=
      (hfB h1).trans (hs ▸ (hfEnd hlt.le).trans
        (hlaw u hu _ ((hP.trans hPs).trans hlt.le)).1)
    have := mul_nonneg hk.le (sub_nonneg.mpr h2)
    linarith

/-- A Norton law of a greater creep strength creeps no faster in tension. -/
theorem norton_strength_le {A n r₁ r₂ x : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n) (hr₁ : 0 < r₁)
    (hr : r₁ ≤ r₂) (hx : 0 ≤ x) : norton (A * r₂ ^ (-n)) n x ≤ norton (A * r₁ ^ (-n)) n x := by
  rw [norton_of_nonneg hx, norton_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr₁ hr (neg_nonpos.2 hn)) hA) (Real.rpow_nonneg hx _)

/-- **S2 (the lag of a layer that hardens under load).** Let the bulk creep by Norton's law with
exponent `n` and let the layer harden, on any course, to `ρ ≥ 1` times its creep strength: at the
instant `t` its strength is `r t` times that of the bulk, and `r t` lies between 1 and `ρ`. Then the
creep strain of the layer is below the strain gained by the specimen, by the elastic strain of the
stress that the layer gains, and

    0 ≤ ε(t) − ε(0) − c_L(t) = (σ_L(t) − P)/E ≤ P·(ρ − 1)·(1 − φ)/(E·(1 + φ·(ρ − 1))). -/
theorem hardening_layer_lag {A n ρ : ℝ} (hE : 0 < E) (hφ : 0 < φ) (hφ' : φ < 1) (hA : 0 < A)
    (hn : 0 < n) (hρ : 1 ≤ ρ) (hP : 0 ≤ P) {r : ℝ → ℝ} (hr : ∀ t ∈ Ico 0 T, r t ∈ Icc 1 ρ)
    (h : IsHardeningLayer E φ (norton A n) (fun t => norton (A * r t ^ (-n)) n) P T ε σB σL cB cL) :
    ∀ t ∈ Icc 0 T, 0 ≤ ε t - ε 0 - cL t ∧ ε t - ε 0 - cL t = (σL t - P) / E ∧
      ε t - ε 0 - cL t ≤ P * (ρ - 1) * (1 - φ) / (E * (1 + φ * (ρ - 1))) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hφ1 : 0 < 1 - φ := by linarith
  have hD : 0 < 1 + φ * (ρ - 1) := by nlinarith
  have hAρ : 0 < A * ρ ^ (-n) := mul_pos hA (Real.rpow_pos_of_pos hρ0 _)
  set s := ρ * P / (1 + φ * (ρ - 1)) with hsdef
  have hpart : (P - φ * s) / (1 - φ) = P / (1 + φ * (ρ - 1)) := by
    rw [hsdef]
    field_simp
    ring
  have hq : 0 ≤ P / (1 + φ * (ρ - 1)) := div_nonneg hP hD.le
  have hsteady : norton (A * ρ ^ (-n)) n s = norton A n ((P - φ * s) / (1 - φ)) := by
    have hs' : s = ρ * (P / (1 + φ * (ρ - 1))) := by
      rw [hsdef]
      ring
    rw [hpart, hs', norton_of_nonneg (mul_nonneg hρ0.le hq), norton_of_nonneg hq,
      Real.mul_rpow hρ0.le hq, Real.rpow_neg hρ0.le]
    have := (Real.rpow_pos_of_pos hρ0 n).ne'
    field_simp
  have hPs : P ≤ s := by
    rw [hsdef, le_div_iff₀ hD]
    have := mul_nonneg hP (mul_nonneg hφ1.le (sub_nonneg.mpr hρ))
    nlinarith
  obtain ⟨h1, h2⟩ := hardening_layer_stress hE hφ hφ' (norton_properties hA.le hn).1
    (norton_properties hAρ.le hn).1 hsteady hP hPs (norton_properties hA.le hn).2.2.ge
    (fun t ht x hx => ⟨norton_strength_le hA.le hn.le (one_pos.trans_le (hr t ht).1) (hr t ht).2 hx,
      by simpa using norton_strength_le hA.le hn.le one_pos (hr t ht).1 hx⟩)
    (fun t ht x hx => by
      have h1 : 0 < A * r t ^ (-n) :=
        mul_pos hA (Real.rpow_pos_of_pos (one_pos.trans_le (hr t ht).1) _)
      have h2 := norton_properties h1.le hn
      exact (h2.1 hx.le).trans h2.2.2.le) h t ht
  have hlag : ε t - ε 0 - cL t = (σL t - P) / E := by
    rw [← h.compatL t ht, ← h.compatL 0 ⟨le_rfl, hT⟩, h.initL, (h.start hE hT).1]
    ring
  refine ⟨hlag ▸ div_nonneg (sub_nonneg.mpr h1) hE.le, hlag, ?_⟩
  rw [hlag]
  calc (σL t - P) / E ≤ (s - P) / E := div_le_div_of_nonneg_right (by linarith) hE.le
    _ = P * (ρ - 1) * (1 - φ) / (E * (1 + φ * (ρ - 1))) := by
      rw [hsdef]
      field_simp
      ring

/-- **S3 (a layer that is hard before loading).** Two bars, bar 2 the layer, which starts at or
above its steady-state stress `s`. Then its creep strain exceeds the strain gained by the
specimen, `ε(t) − ε(0)` with `ε = σ₁/E₁ + c₁`, by the elastic strain of the stress it has shed.
This excess never falls, is at most the start over-strain `(σ₂(0) − s)/E₂`, and tends to it if
the dwell never ends and the law of the layer is strictly increasing. -/
theorem precarburised_layer_excess {E₁ E₂ φ₁ φ₂ m : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hf₁ : Monotone f₁)
    (hf₂ : Monotone f₂) (hss : redistLaw φ₁ φ₂ f₁ f₂ P s = 0)
    (hstart : s ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : ∀ T, IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    let excess := fun t => c₂ t - ((σ₁ t / E₁ + c₁ t) - (σ₁ 0 / E₁ + c₁ 0))
    (∀ t, 0 ≤ t → excess t = (σ₂ 0 - σ₂ t) / E₂ ∧ 0 ≤ excess t ∧ excess t ≤ (σ₂ 0 - s) / E₂) ∧
      MonotoneOn excess (Ici 0) ∧
      (StrictMono f₂ → Tendsto excess atTop (𝓝 ((σ₂ 0 - s) / E₂))) := by
  intro excess
  have heq : ∀ t, 0 ≤ t → excess t = (σ₂ 0 - σ₂ t) / E₂ := by
    intro t ht
    have e1 := (h t).compat t ⟨ht, le_rfl⟩
    have e0 := (h t).compat 0 ⟨le_rfl, ht⟩
    rw [(h t).init₂] at e0
    simp only [excess]
    rw [e1, e0]
    ring
  have hb := fun T (hT : 0 ≤ T) =>
    twoBar_bounds hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ hss hstart (h T)
  have h0 : σ₂ 0 = startStress E₁ E₂ φ₁ φ₂ P m :=
    (twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ le_rfl (h 0)).init
  refine ⟨fun t ht => ⟨heq t ht, ?_, ?_⟩, ?_, fun hf => ?_⟩
  · rw [heq t ht, h0]
    exact div_nonneg (sub_nonneg.mpr ((hb t ht).1 t ⟨ht, le_rfl⟩).2) hE₂.le
  · rw [heq t ht]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left ((hb t ht).1 t ⟨ht, le_rfl⟩).1 _) hE₂.le
  · intro x hx y hy hxy
    rw [heq x hx, heq y hy]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left ((hb y hy).2.1 ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy) _) hE₂.le
  · have hlim := twoBar_tendsto hE₁ hE₂ hφ₁ hφ₂ hf₁ hf hss hstart h
    refine ((hlim.const_sub (σ₂ 0)).div_const E₂).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (heq t ht).symm

/-- **S4 (a layer that was hard before loading against one that hardened under the load).** One bulk
and one finished layer with the modulus `E`, twice under the mean stress `P ≥ 0`: in the first bar
the layer is hard before loading and starts at or above its steady-state stress `s`, in the second
it hardens under the load as in `S1`. At any two instants at which the two bars have gained the same
strain, the layer of the first has crept more than that of the second, by no more than the elastic
strain of the stress by which it started above `P`:

    0 ≤ c₂(t₁) − c_L(t₂) ≤ (σ₂(0) − P)/E. -/
theorem precarburised_layer_creeps_more {m T₁ T₂ t₁ t₂ : ℝ} {σ₁ σ₂ c₁ c₂ : ℝ → ℝ} (hE : 0 < E)
    (hφ : 0 < φ) (hφ' : φ < 1) (hfB : Monotone fB) (hfEnd : Monotone fEnd)
    (hs : fEnd s = fB ((P - φ * s) / (1 - φ))) (hP : 0 ≤ P) (hPs : P ≤ s) (hfB₀ : 0 ≤ fB 0)
    (hlaw : ∀ t ∈ Ico 0 T₂, ∀ x, 0 ≤ x → fEnd x ≤ fL t x ∧ fL t x ≤ fB x)
    (hlaw₀ : ∀ t ∈ Ico 0 T₂, ∀ x < 0, fL t x ≤ 0)
    (hstart : s ≤ startStress E E (1 - φ) φ P m)
    (h₁ : IsTwoBar E E (1 - φ) φ fB fEnd P m T₁ σ₁ σ₂ c₁ c₂)
    (h₂ : IsHardeningLayer E φ fB fL P T₂ ε σB σL cB cL) (ht₁ : t₁ ∈ Icc 0 T₁)
    (ht₂ : t₂ ∈ Icc 0 T₂)
    (hgain : (σ₁ t₁ / E + c₁ t₁) - (σ₁ 0 / E + c₁ 0) = ε t₂ - ε 0) :
    0 ≤ c₂ t₁ - cL t₂ ∧ c₂ t₁ - cL t₂ ≤ (σ₂ 0 - P) / E := by
  have hφ1 : 0 < 1 - φ := by linarith
  have hT₁ : 0 ≤ T₁ := ht₁.1.trans ht₁.2
  have h0 : σ₂ 0 = startStress E E (1 - φ) φ P m :=
    (twoBar_isDwell hE hE hφ1 hφ hT₁ h₁).init
  have hss : redistLaw (1 - φ) φ fB fEnd P s = 0 := by
    rw [redistLaw, partnerStress, hs, sub_self]
  obtain ⟨a1, a2⟩ := (twoBar_bounds hE hE hφ1 hφ hT₁ hfB hfEnd hss hstart h₁).1 t₁ ht₁
  obtain ⟨b1, b2⟩ := hardening_layer_stress hE hφ hφ' hfB hfEnd hs hP hPs hfB₀ hlaw hlaw₀ h₂ t₂ ht₂
  have h0' : (0 : ℝ) ∈ Icc 0 T₂ := ⟨le_rfl, ht₂.1.trans ht₂.2⟩
  have e1 := h₁.compat t₁ ht₁
  have e0 := h₁.compat 0 ⟨le_rfl, hT₁⟩
  have g1 := h₂.compatL t₂ ht₂
  have g0 := h₂.compatL 0 h0'
  rw [h₁.init₂] at e0
  rw [h₂.initL, (h₂.start hE h0'.2).1] at g0
  have key : c₂ t₁ - cL t₂ = ((σ₂ 0 - σ₂ t₁) + (σL t₂ - P)) / E := by
    rw [e1, e0, ← g1, ← g0] at hgain
    rw [add_div, sub_div, sub_div]
    linarith
  rw [key]
  exact ⟨div_nonneg (by linarith) hE.le, div_le_div_of_nonneg_right (by linarith) hE.le⟩

end

end Part3
