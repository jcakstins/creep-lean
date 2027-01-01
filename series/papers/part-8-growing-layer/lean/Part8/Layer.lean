module

public import Part1
public import Part8.Instant

/-!
# The creep strain of a layer that forms under load

Part III treats a layer of one modulus that hardens under a steady tension (`S1`, `S2` there). Here
the modulus of the layer grows too, on any course, the layer may yield, and the layer may grow
inwards. In every case the layer carries at least the mean stress and creeps no more than the
section stretches.

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part8

/-- **A section in tension with a layer that changes under load.** The metal has the share `1 - φ`
of the area and the layer the share `φ`. Both have the strain `ε` of the section and together carry
the mean stress `P`. `κB t` and `κL t` are one over the moduli at the time `t`, `rB` and `rL` the
rates of the strain that is not elastic, creep and plastic strain together, `v` the stress rate of
the layer and `e` the strain rate of the section. New stiffness forms free of stress, so the elastic
strain rate is `κL t * v t`. If the layer forms after the load, both are the same metal when it is
applied, and `σL 0 = P`. -/
structure IsLayered (φ P T : ℝ) (κB κL : ℝ → ℝ) (ε e σB σL v rB rL : ℝ → ℝ) : Prop where
  share : φ ∈ Ioo 0 1
  posB : ∀ t, 0 < κB t
  posL : ∀ t, 0 < κL t
  equil : ∀ t ∈ Icc 0 T, (1 - φ) * σB t + φ * σL t = P
  contε : ContinuousOn ε (Icc 0 T)
  contσ : ContinuousOn σL (Icc 0 T)
  rateε : ∀ t ∈ Ico 0 T, HasDerivWithinAt ε (e t) (Ici t) t
  rateσ : ∀ t ∈ Ico 0 T, HasDerivWithinAt σL (v t) (Ici t) t
  layer : ∀ t ∈ Ico 0 T, κL t * v t + rL t = e t
  metal : ∀ t ∈ Ico 0 T, κB t * (-φ * v t / (1 - φ)) + rB t = e t

variable {φ P T s : ℝ} {κB κL ε e σB σL v rB rL : ℝ → ℝ} {fB : ℝ → ℝ}

theorem IsLayered.compliance_pos (h : IsLayered φ P T κB κL ε e σB σL v rB rL) (t : ℝ) :
    0 < κL t + κB t * φ / (1 - φ) :=
  add_pos (h.posL t) (div_pos (mul_pos (h.posB t) h.share.1) (by linarith [h.share.2]))

/-- The layer gains stress when the metal strains faster. -/
theorem IsLayered.gain (h : IsLayered φ P T κB κL ε e σB σL v rB rL) :
    ∀ t ∈ Ico 0 T, v t * (κL t + κB t * φ / (1 - φ)) = rB t - rL t := fun t ht => by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  have h1 := (h.layer t ht).trans (h.metal t ht).symm
  field_simp at h1 ⊢
  linarith

/-- **W10 (the stress of a layer that forms under load).** The rate of the metal, `fB`, does not
fall with stress. Below the mean stress `P` the layer strains no faster than the metal does at `P`.
Above the stress `s` it strains no slower than the metal does beside a layer at `s`: `s` is the
steady stress of the finished layer (`steady_stress`), or its yield stress if that is lower. Then
the stress of the layer stays between `P` and `s`, whatever the course of its modulus, of its yield
stress and of its creep rate. -/
theorem IsLayered.stress (h : IsLayered φ P T κB κL ε e σB σL v rB rL) (h₀ : σL 0 = P)
    (hfB : Monotone fB)
    (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t)) (hPs : P ≤ s)
    (hslow : ∀ t ∈ Ico 0 T, σL t < P → rL t ≤ fB P)
    (hfast : ∀ t ∈ Ico 0 T, s < σL t → fB ((P - φ * s) / (1 - φ)) ≤ rL t) :
    ∀ t ∈ Icc 0 T, σL t ∈ Icc P s := by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  have hv := h.gain
  have hpos := h.compliance_pos
  have hσB : ∀ t ∈ Icc 0 T, σB t = (P - φ * σL t) / (1 - φ) := fun t ht => by
    rw [eq_div_iff hφ.ne', ← h.equil t ht]
    ring
  intro t ht
  constructor
  · refine Part1.comparison (u := fun _ => P) (u' := fun _ => 0) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) h.contσ h.rateσ h₀.ge (fun z hz hlt => ?_) t ht
    refine nonneg_of_mul_nonneg_left ?_ (hpos z)
    rw [hv z hz, hB z hz, sub_nonneg]
    refine (hslow z hz hlt).trans (hfB ?_)
    rw [hσB z (Ico_subset_Icc_self hz), le_div_iff₀ hφ]
    nlinarith [h.share.1]
  · refine Part1.comparison (v := fun _ => s) (v' := fun _ => 0) h.contσ h.rateσ continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) (h₀.le.trans hPs) (fun z hz hlt => ?_) t ht
    refine nonpos_of_mul_nonpos_left ?_ (hpos z)
    rw [hv z hz, hB z hz, sub_nonpos]
    refine (hfB ?_).trans (hfast z hz hlt)
    rw [hσB z (Ico_subset_Icc_self hz)]
    exact div_le_div_of_nonneg_right (by nlinarith [h.share.1]) hφ.le

/-- The steady stress `s` of a layer whose law `fL` does not fall with stress: there it creeps as
fast as the metal beside it. Below `s` it creeps no faster than the metal, as `W15` asks, and above
`s` no slower than the metal beside a layer at `s`, as `W10` asks. -/
theorem steady_stress {fL : ℝ → ℝ} (hφ : φ ∈ Ioo 0 1) (hfB : Monotone fB) (hfL : Monotone fL)
    (hs : fL s = fB ((P - φ * s) / (1 - φ))) :
    (∀ x ≤ s, fL x ≤ fB ((P - φ * x) / (1 - φ))) ∧
      ∀ x, s < x → fB ((P - φ * s) / (1 - φ)) ≤ fL x := by
  refine ⟨fun x hx => (hfL hx).trans (hs.le.trans (hfB ?_)), fun x hx => hs ▸ hfL hx.le⟩
  exact div_le_div_of_nonneg_right (by nlinarith [hφ.1]) (by linarith [hφ.2])

/-- **W11 (a layer that forms under load never leads the section).** The stress of the layer is
between `P` and `s`, as in `W10`, and its modulus grows on any course, jumps included. `C` is the
strain of the layer that is not elastic. It lags the strain that the section has gained since it was
loaded, by at least the elastic strain `κL t * (σL t - P)` and at most
`κL 0 * (s - P) - κL t * (s - σL t)`, which is no more than `κL 0 * (s - P)`. -/
theorem IsLayered.lag {C : ℝ → ℝ} (h : IsLayered φ P T κB κL ε e σB σL v rB rL) (h₀ : σL 0 = P)
    (hσ : ∀ t ∈ Icc 0 T, σL t ∈ Icc P s) (hκ : Antitone κL) (hC : ContinuousOn C (Icc 0 T))
    (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, ε t - ε 0 - (C t - C 0) ∈
      Icc (κL t * (σL t - P)) (κL 0 * (s - P) - κL t * (s - σL t)) := by
  intro x hx
  have hsub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
  have hsub' : Ioo 0 x ⊆ Ico 0 T := fun t ht => ⟨ht.1.le, ht.2.trans_le hx.2⟩
  have hint : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 x) := integrableOn_zero
  have hy : ContinuousOn (fun z => ε z - C z) (Icc 0 x) := (h.contε.sub hC).mono hsub
  have hy' : ∀ t ∈ Ioo 0 x, HasDerivWithinAt (fun z => ε z - C z) (κL t * v t) (Ioi t) t :=
    fun t ht => ((h.rateε t (hsub' ht)).sub (hC' t (hsub' ht))).mono Ioi_subset_Ici_self
      |>.congr_deriv (by linarith [h.layer t (hsub' ht)])
  have hσ' : ∀ t ∈ Ioo 0 x, HasDerivWithinAt σL (v t) (Ioi t) t :=
    fun t ht => (h.rateσ t (hsub' ht)).mono Ioi_subset_Ici_self
  have hσc := h.contσ.mono hsub
  constructor
  · have h1 := sub_le_integral_of_companion (f := fun t => κL t * (σL t - P) - (ε t - C t))
      (G := fun t z => κL t * (σL z - P) - (ε z - C z)) (d := fun _ => 0) hx.1 (fun _ _ => rfl)
      (fun t ht => (((hσc t ht).sub_const P).const_mul _).sub (hy t ht))
      (fun t _ z hz htz => sub_le_sub_right (mul_le_mul_of_nonneg_right (hκ htz)
        (sub_nonneg.2 (hσ z (hsub hz)).1)) _)
      (fun t _ z hz hzt => sub_le_sub_right (mul_le_mul_of_nonneg_right (hκ hzt)
        (sub_nonneg.2 (hσ z (hsub hz)).1)) _)
      (fun t ht => ((((hσ' t ht).sub_const P).const_mul (κL t)).sub (hy' t ht)).congr_deriv
        (sub_self _)) hint fun _ _ => le_rfl
    simp only [h₀, sub_self, mul_zero, intervalIntegral.integral_zero] at h1
    linarith
  · have h1 := sub_le_integral_of_companion (f := fun t => κL t * (s - σL t) + (ε t - C t))
      (G := fun t z => κL t * (s - σL z) + (ε z - C z)) (d := fun _ => 0) hx.1 (fun _ _ => rfl)
      (fun t ht => (((hσc t ht).const_sub s).const_mul _).add (hy t ht))
      (fun t _ z hz htz => add_le_add_left (mul_le_mul_of_nonneg_right (hκ htz)
        (sub_nonneg.2 (hσ z (hsub hz)).2)) _)
      (fun t _ z hz hzt => add_le_add_left (mul_le_mul_of_nonneg_right (hκ hzt)
        (sub_nonneg.2 (hσ z (hsub hz)).2)) _)
      (fun t ht => ((((hσ' t ht).const_sub s).const_mul (κL t)).add (hy' t ht)).congr_deriv
        (by ring)) hint fun _ _ => le_rfl
    simp only [h₀, intervalIntegral.integral_zero] at h1
    linarith

/-- **W12 (a layer that forms under load never creeps more than the plain metal would).** The same
section without a layer creeps at the rate `fB P` all the time. The creep strain of the layer is
never more than that, nor is the strain that the section gains. -/
theorem IsLayered.creep_le_plain {C : ℝ → ℝ} (h : IsLayered φ P T κB κL ε e σB σL v rB rL)
    (h₀ : σL 0 = P)
    (hfB : Monotone fB) (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t))
    (hσ : ∀ t ∈ Icc 0 T, σL t ∈ Icc P s) (hκB : Antitone κB) (hκ : Antitone κL)
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, C t - C 0 ≤ ε t - ε 0 ∧ ε t - ε 0 ≤ t * fB P := by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  have hσB : ∀ t ∈ Icc 0 T, σB t = (P - φ * σL t) / (1 - φ) := fun t ht => by
    rw [eq_div_iff hφ.ne', ← h.equil t ht]
    ring
  have hle : ∀ t ∈ Icc 0 T, σB t ≤ P := fun t ht => by
    rw [hσB t ht, div_le_iff₀ hφ]
    nlinarith [h.share.1, (hσ t ht).1]
  intro x hx
  have hsub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
  have hsub' : Ioo 0 x ⊆ Ico 0 T := fun t ht => ⟨ht.1.le, ht.2.trans_le hx.2⟩
  constructor
  · have h1 := (h.lag h₀ hσ hκ hC hC' x hx).1
    linarith [mul_nonneg (h.posL x).le (sub_nonneg.2 (hσ x hx).1)]
  · have hc : ContinuousOn σB (Icc 0 x) :=
      ((continuousOn_const.sub (continuousOn_const.mul (h.contσ.mono hsub))).div_const _).congr
        fun t ht => hσB t (hsub ht)
    have hd : ∀ t ∈ Ioo 0 x, HasDerivWithinAt σB (-φ * v t / (1 - φ)) (Ioi t) t := fun t ht => by
      have h1 := (((h.rateσ t (hsub' ht)).const_mul φ).const_sub P).div_const (1 - φ)
      refine ((h1.congr_deriv (by ring)).mono Ioi_subset_Ici_self).congr_of_eventuallyEq ?_
        (hσB t (Ico_subset_Icc_self (hsub' ht)))
      filter_upwards [Ioo_mem_nhdsGT ht.2] with z hz
      exact hσB z (hsub ⟨ht.1.le.trans hz.1.le, hz.2.le⟩)
    have h1 := sub_le_integral_of_companion (f := fun t => ε t + κB t * (P - σB t))
      (G := fun t z => ε z + κB t * (P - σB z)) (d := rB) (φ := fun _ => fB P) hx.1 (fun _ _ => rfl)
      (fun t ht => (h.contε.mono hsub t ht).add (((hc t ht).const_sub P).const_mul _))
      (fun t _ z hz htz => add_le_add_right (mul_le_mul_of_nonneg_right (hκB htz)
        (sub_nonneg.2 (hle z (hsub hz)))) _)
      (fun t _ z hz hzt => add_le_add_right (mul_le_mul_of_nonneg_right (hκB hzt)
        (sub_nonneg.2 (hle z (hsub hz)))) _)
      (fun t ht => (((h.rateε t (hsub' ht)).mono Ioi_subset_Ici_self).add
        (((hd t ht).const_sub P).const_mul (κB t))).congr_deriv
          (by linarith [h.metal t (hsub' ht)]))
      (integrableOn_const (by simp)) fun t ht => by
        rw [hB t (hsub' ht)]
        exact hfB (hle t (Ico_subset_Icc_self (hsub' ht)))
    have h0 : σB 0 = P := by
      rw [hσB 0 (hsub (left_mem_Icc.2 hx.1)), h₀]
      field_simp
    simp only [h0, sub_self, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at h1
    linarith [mul_nonneg (h.posB x).le (sub_nonneg.2 (hle x hx))]

/-- **W13 (the damage of a layer that forms under load).** The creep rate `q` of the layer is at
most the rate `rL`, as plastic strain in tension only adds to it. The damage `D` rises at most at
the rate `q/δ`. That is so if `q` is not negative and the ductility of the layer, which may change
with time, stays at least `δ`. Then the creep damage of the layer is at most the strain
that the section has gained, over `δ`, and at most the creep strain of the same section without a
layer, over `δ`. So the usual assessment, that of the plain metal with the least ductility of the
layer, is safe for a layer that forms under load. -/
theorem IsLayered.damage {C q D : ℝ → ℝ} {δ : ℝ} (h : IsLayered φ P T κB κL ε e σB σL v rB rL)
    (h₀ : σL 0 = P)
    (hT : 0 ≤ T) (hfB : Monotone fB) (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t))
    (hσ : ∀ t ∈ Icc 0 T, σL t ∈ Icc P s) (hκB : Antitone κB) (hκ : Antitone κL)
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hq : ∀ t ∈ Ico 0 T, q t ≤ rL t) (hδ : 0 < δ) (hD : ContinuousOn D (Icc 0 T))
    (hD' : ∀ t ∈ Ico 0 T, ∃ y ≤ q t / δ, HasDerivWithinAt D y (Ici t) t) :
    D T - D 0 ≤ (ε T - ε 0) / δ ∧ D T - D 0 ≤ T * fB P / δ := by
  choose! y hy hy' using hD'
  have hTI : T ∈ Icc 0 T := right_mem_Icc.2 hT
  have h1 : D T ≤ (C T - C 0) / δ + D 0 := by
    refine Part1.comparison (v := fun t => (C t - C 0) / δ + D 0) (v' := fun t => rL t / δ) hD
      (fun t ht => hy' t ht) (((hC.sub continuousOn_const).div_const _).add continuousOn_const)
      (fun t ht => (((hC' t ht).sub_const _).div_const _).add_const _) (by simp) (fun t ht _ => ?_)
      T hTI
    exact (hy t ht).trans (div_le_div_of_nonneg_right (hq t ht) hδ.le)
  obtain ⟨h2, h3⟩ := h.creep_le_plain h₀ hfB hB hσ hκB hκ hC hC' T hTI
  have h4 : (C T - C 0) / δ ≤ (ε T - ε 0) / δ := div_le_div_of_nonneg_right h2 hδ.le
  have h5 : (ε T - ε 0) / δ ≤ T * fB P / δ := div_le_div_of_nonneg_right h3 hδ.le
  exact ⟨by linarith, by linarith⟩

/-- The positive part of a function has a rate just after each instant: that of the function where
it is positive, and zero where it is negative. Where the function is zero it is one of the two. -/
theorem hasDerivWithinAt_posPart {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivWithinAt f d (Ioi t) t) :
    HasDerivWithinAt (fun z => max (f z) 0) 0 (Ioi t) t ∧ f t ≤ 0 ∨
      HasDerivWithinAt (fun z => max (f z) 0) d (Ioi t) t ∧ 0 ≤ f t := by
  have hc := hf.continuousWithinAt
  rcases lt_trichotomy (f t) 0 with h1 | h1 | h1
  · refine Or.inl ⟨(hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_eventuallyEq ?_ ?_, h1.le⟩
    · filter_upwards [hc.eventually_lt_const h1] with z hz using max_eq_right hz.le
    · exact max_eq_right h1.le
  · have h2 := hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl) |>.1 hf
    have h3 : HasDerivWithinAt (fun z => max (f z) 0) (max d 0) (Ioi t) t := by
      refine (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).2
        ((h2.max tendsto_const_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h4 : 0 < (z - t)⁻¹ := inv_pos.2 (sub_pos.2 hz)
      simp only [slope, vsub_eq_sub, smul_eq_mul, h1, sub_zero, max_self]
      rw [mul_max_of_nonneg _ _ h4.le, mul_zero]
    rcases le_total d 0 with h4 | h4
    · exact Or.inl ⟨h3.congr_deriv (max_eq_right h4), h1.le⟩
    · exact Or.inr ⟨h3.congr_deriv (max_eq_left h4), h1.ge⟩
  · refine Or.inr ⟨hf.congr_of_eventuallyEq ?_ (max_eq_left h1.le), h1.le⟩
    filter_upwards [hc.eventually_const_lt h1] with z hz using max_eq_left hz.le

/-- **W24 (the usual assessment with the fastest metal).** The layer forms under load. Of the creep
rates it is only known that neither metal strains faster than `F` at its stress. So the layer may
even creep faster than the metal beside it. The creep strain of the layer is still at most that of
the fastest metal under the mean stress `P`. -/
theorem IsLayered.creep_le_fastest {F C : ℝ → ℝ} (h : IsLayered φ P T κB κL ε e σB σL v rB rL)
    (h₀ : σL 0 = P) (hF : Monotone F) (hB : ∀ t ∈ Ico 0 T, rB t ≤ F (σB t))
    (hL : ∀ t ∈ Ico 0 T, rL t ≤ F (σL t)) (hκB : Antitone κB) (hκ : Antitone κL)
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, C t - C 0 ≤ t * F P := by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  intro x hx
  have hsub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
  have hsub' : Ioo 0 x ⊆ Ico 0 T := fun t ht => ⟨ht.1.le, ht.2.trans_le hx.2⟩
  set K : ℝ → ℝ := fun t => κL t + κB t * φ / (1 - φ) with hK
  have hKmono : Antitone K := fun t z htz => add_le_add (hκ htz)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hκB htz) h.share.1.le) hφ.le)
  -- the stress above `P` stands for elastic strain that the layer can still turn into creep
  have hrate : ∀ t ∈ Ioo 0 x, ∃ d ≤ F P,
      HasDerivWithinAt (fun z => C z + K t * max (σL z - P) 0) d (Ioi t) t := fun t ht => by
    have ht' := hsub' ht
    have h1 := (hC' t ht').mono Ioi_subset_Ici_self
    have h2 := (((h.rateσ t ht').mono Ioi_subset_Ici_self).sub_const P)
    rcases hasDerivWithinAt_posPart h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨_, by linarith [hL t ht', hF (sub_nonpos.1 h4)], h1.add (h3.const_mul (K t))⟩
    · refine ⟨_, ?_, h1.add (h3.const_mul (K t))⟩
      have h5 : σB t ≤ P := by
        nlinarith [h.equil t (Ico_subset_Icc_self ht'), mul_nonneg h.share.1.le h4]
      linarith [h.gain t ht', hB t ht', hF h5, mul_comm (K t) (v t)]
  choose! d hd hd' using hrate
  have h1 := sub_le_integral_of_companion (f := fun t => C t + K t * max (σL t - P) 0)
    (G := fun t z => C z + K t * max (σL z - P) 0) (d := d) (φ := fun _ => F P) hx.1
    (fun _ _ => rfl)
    (fun t ht => (hC.mono hsub t ht).add (continuousWithinAt_const.mul
      (((h.contσ.mono hsub t ht).sub_const P).max continuousWithinAt_const)))
    (fun t _ z _ htz => add_le_add_right
      (mul_le_mul_of_nonneg_right (hKmono htz) (le_max_right _ _)) _)
    (fun t _ z _ hzt => add_le_add_right
      (mul_le_mul_of_nonneg_right (hKmono hzt) (le_max_right _ _)) _)
    hd' (integrableOn_const (by simp)) hd
  simp only [h₀, sub_self, max_self, mul_zero, add_zero, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at h1
  linarith [mul_nonneg (h.compliance_pos x).le (le_max_right (σL x - P) 0)]

/-- **W14 (what it costs to assume that the layer was there before the load).** From a time `0` on
two sections have the same metals and the same load, but the stress of the layer starts higher in
the second, or is the same, as in a section that was carburised before it was loaded. Then the
stress of its layer is never lower and its layer never creeps less. The extra creep strain is never
more than the elastic strain that goes with the extra stress at the start, however long the
service. -/
theorem IsLayered.excess {kB kL : ℝ} {ε' e' σB' σL' v' rB' rL' C C' : ℝ → ℝ} {fL : ℝ → ℝ → ℝ}
    (h : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε e σB σL v rB rL)
    (h' : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε' e' σB' σL' v' rB' rL')
    (hfB : Monotone fB) (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t))
    (hB' : ∀ t ∈ Ico 0 T, rB' t = fB (σB' t)) (hfL : ∀ t ∈ Ico 0 T, Monotone (fL t))
    (hL : ∀ t ∈ Ico 0 T, rL t = fL t (σL t)) (hL' : ∀ t ∈ Ico 0 T, rL' t = fL t (σL' t))
    (h₀ : σL 0 ≤ σL' 0) (hC : ContinuousOn C (Icc 0 T)) (hC' : ContinuousOn C' (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hd' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C' (rL' t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, σL t ≤ σL' t ∧ C t - C 0 ≤ C' t - C' 0 ∧
      (C' t - C' 0) - (C t - C 0) ≤ (kL + kB * φ / (1 - φ)) * (σL' 0 - σL 0) := by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  have hK : 0 < kL + kB * φ / (1 - φ) := h.compliance_pos 0
  -- where the layer has less stress, the metal has more
  have hother : ∀ t ∈ Icc 0 T, σL t ≤ σL' t → σB' t ≤ σB t := fun t ht h1 => by
    nlinarith [h.equil t ht, h'.equil t ht, mul_le_mul_of_nonneg_left h1 h.share.1.le]
  have hother' : ∀ t ∈ Icc 0 T, σL' t ≤ σL t → σB t ≤ σB' t := fun t ht h1 => by
    nlinarith [h.equil t ht, h'.equil t ht, mul_le_mul_of_nonneg_left h1 h.share.1.le]
  have hσ : ∀ t ∈ Icc 0 T, σL t ≤ σL' t :=
    Part1.comparison h.contσ h.rateσ h'.contσ h'.rateσ h₀ fun t ht hlt => by
      refine le_of_mul_le_mul_right ?_ hK
      rw [h.gain t ht, h'.gain t ht, hB t ht, hB' t ht, hL t ht, hL' t ht]
      exact sub_le_sub (hfB (hother' t (Ico_subset_Icc_self ht) hlt.le)) (hfL t ht hlt.le)
  intro t ht
  refine ⟨hσ t ht, ?_, ?_⟩
  · have h1 := Part1.comparison (u := fun t => C t - C 0) (v := fun t => C' t - C' 0)
      (hC.sub continuousOn_const) (fun z hz => (hd z hz).sub_const _)
      (hC'.sub continuousOn_const) (fun z hz => (hd' z hz).sub_const _) (by simp)
      (fun z hz _ => by
        rw [hL z hz, hL' z hz]
        exact hfL z hz (hσ z (Ico_subset_Icc_self hz))) t ht
    exact h1
  · have h1 := Part1.comparison
      (u := fun t => C' t - C' 0 + (kL + kB * φ / (1 - φ)) * (σL' t - σL' 0))
      (v := fun t => C t - C 0 + (kL + kB * φ / (1 - φ)) * (σL t - σL 0))
      ((hC'.sub continuousOn_const).add (continuousOn_const.mul (h'.contσ.sub continuousOn_const)))
      (fun z hz => ((hd' z hz).sub_const _).add (((h'.rateσ z hz).sub_const _).const_mul _))
      ((hC.sub continuousOn_const).add (continuousOn_const.mul (h.contσ.sub continuousOn_const)))
      (fun z hz => ((hd z hz).sub_const _).add (((h.rateσ z hz).sub_const _).const_mul _))
      (by simp) (fun z hz _ => by
        have h2 := h.gain z hz
        have h3 := h'.gain z hz
        have h4 := hfB (hother z (Ico_subset_Icc_self hz) (hσ z (Ico_subset_Icc_self hz)))
        rw [hB z hz] at h2
        rw [hB' z hz] at h3
        linarith) t ht
    nlinarith [mul_le_mul_of_nonneg_left (hσ t ht) hK.le]

/-- `W15` for a metal that flows plastically beside the layer that was there before the load, at the
rate `a`. Its plastic strain `p` is added to the bound. -/
theorem IsLayered.whole_life_of_flow {kB kL : ℝ} {ε' e' σB' σL' v' rB' rL' C C' a p : ℝ → ℝ}
    {fL : ℝ → ℝ → ℝ} (h : IsLayered φ P T (fun _ => kB) κL ε e σB σL v rB rL)
    (h' : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε' e' σB' σL' v' rB' rL')
    (h₀ : σL 0 = P) (h₀' : P ≤ σL' 0) (hσ : ∀ t ∈ Icc 0 T, σL t ∈ Icc P s)
    (hκ : Antitone κL) (hk : ∀ t, kL ≤ κL t)
    (hfB : Monotone fB) (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t))
    (hB' : ∀ t ∈ Ico 0 T, rB' t = fB (σB' t) + a t) (ha : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (hfL : ∀ t ∈ Ico 0 T, Monotone (fL t))
    (hL : ∀ t ∈ Ico 0 T, fL t (σL t) ≤ rL t) (hL' : ∀ t ∈ Ico 0 T, rL' t = fL t (σL' t))
    (hs : ∀ t ∈ Ico 0 T, ∀ x ≤ s, fL t x ≤ fB ((P - φ * x) / (1 - φ)))
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ContinuousOn C' (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hd' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C' (rL' t) (Ici t) t)
    (hp : ContinuousOn p (Icc 0 T)) (hp' : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (a t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, σL t ≤ σL' t ∧ (C' t - C' 0) - (C t - C 0) ≤
      (kL + kB * φ / (1 - φ)) * (σL' 0 - P) + (κL 0 - kL) * (s - P) + (p t - p 0) := by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  have hK : 0 < kL + kB * φ / (1 - φ) := h'.compliance_pos 0
  have hσB' : ∀ t ∈ Icc 0 T, σB' t = (P - φ * σL' t) / (1 - φ) := fun t ht => by
    rw [eq_div_iff hφ.ne', ← h'.equil t ht]
    ring
  have hother : ∀ t ∈ Icc 0 T, σL t ≤ σL' t → σB' t ≤ σB t := fun t ht h1 => by
    nlinarith [h.equil t ht, h'.equil t ht, mul_le_mul_of_nonneg_left h1 h.share.1.le]
  have hother' : ∀ t ∈ Icc 0 T, σL' t ≤ σL t → σB t ≤ σB' t := fun t ht h1 => by
    nlinarith [h.equil t ht, h'.equil t ht, mul_le_mul_of_nonneg_left h1 h.share.1.le]
  have hle : ∀ t ∈ Icc 0 T, σL t ≤ σL' t :=
    Part1.comparison h.contσ h.rateσ h'.contσ h'.rateσ (h₀.le.trans h₀') fun t ht hlt => by
      have htI := Ico_subset_Icc_self ht
      have h1 := h.gain t ht
      have h2 := h'.gain t ht
      -- the finished layer has less than its steady stress, so it still gains
      have h3 : 0 ≤ v' t * (kL + kB * φ / (1 - φ)) := by
        rw [h2, hB' t ht, hL' t ht, hσB' t htI]
        linarith [hs t ht _ (hlt.le.trans (hσ t htI).2), ha t ht]
      have h4 := nonneg_of_mul_nonneg_left h3 hK
      have h5 : v t * (κL t + kB * φ / (1 - φ)) ≤ v' t * (kL + kB * φ / (1 - φ)) := by
        rw [h1, h2, hB t ht, hB' t ht, hL' t ht]
        linarith [hfB (hother' t htI hlt.le), (hfL t ht hlt.le).trans (hL t ht), ha t ht]
      refine le_of_mul_le_mul_right (h5.trans ?_) (h.compliance_pos t)
      exact mul_le_mul_of_nonneg_left (by linarith [hk t]) h4
  intro t ht
  refine ⟨hle t ht, ?_⟩
  have h1 := Part1.comparison
    (u := fun t => C' t - C' 0 + (kL + kB * φ / (1 - φ)) * (σL' t - σL' 0) - (p t - p 0))
    (v := fun t => ε t - ε 0 + kB * φ / (1 - φ) * (σL t - σL 0))
    (((hC'.sub continuousOn_const).add (continuousOn_const.mul
      (h'.contσ.sub continuousOn_const))).sub (hp.sub continuousOn_const))
    (fun z hz => (((hd' z hz).sub_const _).add (((h'.rateσ z hz).sub_const _).const_mul _)).sub
      ((hp' z hz).sub_const _))
    ((h.contε.sub continuousOn_const).add (continuousOn_const.mul (h.contσ.sub continuousOn_const)))
    (fun z hz => ((h.rateε z hz).sub_const _).add (((h.rateσ z hz).sub_const _).const_mul _))
    (by simp) (fun z hz _ => by
      have h2 := h'.gain z hz
      have h3 : rB z = e z + kB * φ / (1 - φ) * v z := by
        rw [← h.metal z hz]
        ring
      have h4 := hfB (hother z (Ico_subset_Icc_self hz) (hle z (Ico_subset_Icc_self hz)))
      rw [← hB z hz] at h4
      rw [hB' z hz] at h2
      linarith) t ht
  have h2 := (h.lag h₀ hσ hκ hC hd t ht).2
  have h3 := mul_le_mul_of_nonneg_left (hle t ht) hK.le
  have h4 := mul_le_mul_of_nonneg_right (hk t) (sub_nonneg.2 (hσ t ht).2)
  simp only [h₀] at h1
  linarith

/-- **W15 (the same over the whole life).** The first layer forms under load: it starts at the mean
stress `P`, its modulus grows on any course, and it always strains at least as fast as the finished
layer would. The second one was finished before the load. The finished layer creeps no faster than
the metal beside it up to the stress `s`, which the first never passes (`W10`). After the load has
come, both metals follow the creep law `fB`. Then the first layer never has more stress than the
second, from the first hour on, and the second never creeps more than the first by more than a fixed
strain, however long the first takes to form. -/
theorem IsLayered.whole_life {kB kL : ℝ} {ε' e' σB' σL' v' rB' rL' C C' : ℝ → ℝ}
    {fL : ℝ → ℝ → ℝ} (h : IsLayered φ P T (fun _ => kB) κL ε e σB σL v rB rL)
    (h' : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε' e' σB' σL' v' rB' rL')
    (h₀ : σL 0 = P) (h₀' : P ≤ σL' 0) (hσ : ∀ t ∈ Icc 0 T, σL t ∈ Icc P s)
    (hκ : Antitone κL) (hk : ∀ t, kL ≤ κL t)
    (hfB : Monotone fB) (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t))
    (hB' : ∀ t ∈ Ico 0 T, rB' t = fB (σB' t)) (hfL : ∀ t ∈ Ico 0 T, Monotone (fL t))
    (hL : ∀ t ∈ Ico 0 T, fL t (σL t) ≤ rL t) (hL' : ∀ t ∈ Ico 0 T, rL' t = fL t (σL' t))
    (hs : ∀ t ∈ Ico 0 T, ∀ x ≤ s, fL t x ≤ fB ((P - φ * x) / (1 - φ)))
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ContinuousOn C' (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hd' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C' (rL' t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, σL t ≤ σL' t ∧ (C' t - C' 0) - (C t - C 0) ≤
      (kL + kB * φ / (1 - φ)) * (σL' 0 - P) + (κL 0 - kL) * (s - P) := by
  simpa using h.whole_life_of_flow h' h₀ h₀' hσ hκ hk hfB hB (a := fun _ => 0) (p := fun _ => 0)
    (by simpa using hB') (fun _ _ => le_rfl) hfL hL hL' hs hC hC' hd hd' continuousOn_const
    fun t _ => hasDerivWithinAt_const t _ _

/-- **W25 (the same for a bar loaded above the yield stress of the metal).** The metal flows when
the load comes. After that the metal beside the first layer unloads and only creeps. The metal
beside the second carries less at first and more as its layer relaxes, so it may flow again, at the
rate `a`. Its yield stress is `Y p` after the plastic strain `p`, and `q` is the plastic strain that
the load `P` does in the metal alone. Then the second layer creeps more than the first by at most
the strain of `W15` and the plastic strain `q - p 0` that its metal had still to do when the load
had come. -/
theorem IsLayered.whole_life_of_yield {kB kL q : ℝ} {ε' e' σB' σL' v' rB' rL' C C' a p : ℝ → ℝ}
    {Y : ℝ → ℝ} {fL : ℝ → ℝ → ℝ} (h : IsLayered φ P T (fun _ => kB) κL ε e σB σL v rB rL)
    (h' : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε' e' σB' σL' v' rB' rL')
    (h₀ : σL 0 = P) (h₀' : P ≤ σL' 0) (hσ : ∀ t ∈ Icc 0 T, σL t ∈ Icc P s)
    (hκ : Antitone κL) (hk : ∀ t, kL ≤ κL t)
    (hfB : Monotone fB) (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t))
    (hB' : ∀ t ∈ Ico 0 T, rB' t = fB (σB' t) + a t) (ha : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (hfL : ∀ t ∈ Ico 0 T, Monotone (fL t))
    (hL : ∀ t ∈ Ico 0 T, fL t (σL t) ≤ rL t) (hL' : ∀ t ∈ Ico 0 T, rL' t = fL t (σL' t))
    (hs : ∀ t ∈ Ico 0 T, ∀ x ≤ s, fL t x ≤ fB ((P - φ * x) / (1 - φ)))
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ContinuousOn C' (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hd' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C' (rL' t) (Ici t) t)
    (hp : ContinuousOn p (Icc 0 T)) (hp' : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (a t) (Ici t) t)
    (hY : StrictMono Y) (hyield : ∀ t ∈ Ico 0 T, a t = 0 ∨ Y (p t) ≤ σB' t) (hq : Y q = P)
    (hp₀ : p 0 ≤ q) :
    ∀ t ∈ Icc 0 T, σL t ≤ σL' t ∧ (C' t - C' 0) - (C t - C 0) ≤
      (kL + kB * φ / (1 - φ)) * (σL' 0 - P) + (κL 0 - kL) * (s - P) + (q - p 0) := by
  have h1 := h.whole_life_of_flow h' h₀ h₀' hσ hκ hk hfB hB hB' ha hfL hL hL' hs hC hC' hd hd' hp
    hp'
  -- the metal never carries more than `P`, so it never flows further than `q`
  have h2 : ∀ t ∈ Icc 0 T, p t ≤ q := Part1.comparison (v' := fun _ => 0) hp hp' continuousOn_const
    (fun t _ => hasDerivWithinAt_const t _ _) hp₀ fun t ht hlt => by
      refine (hyield t ht).elim (fun h3 => h3.le) fun h3 => ?_
      have htI := Ico_subset_Icc_self ht
      have h4 := ((hσ t htI).1.trans (h1 t htI).1)
      have h5 : σB' t ≤ P := by
        nlinarith [h'.equil t htI, h'.share.2, mul_le_mul_of_nonneg_left h4 h'.share.1.le]
      linarith [hY hlt]
  exact fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.trans (by linarith [h2 t ht])⟩

/-- **W26 (the usual assessment covers the layer that was there before, too).** The finished layer
is there before the load, which stays elastic or at least gives it no more than the stress `s`. It
creeps no faster than the metal beside it as long as its stress is at most `s`. Then its stress
never falls below the first one, and its creep strain is at most the strain that the section gains
and at most that of the same section without a layer. -/
theorem IsLayered.finished_creep_le_plain {kB kL : ℝ} {C : ℝ → ℝ}
    (h : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε e σB σL v rB rL) (h₀ : σL 0 ∈ Icc P s)
    (hfB : Monotone fB) (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t))
    (hslow : ∀ t ∈ Ico 0 T, σL t ≤ s → rL t ≤ rB t)
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, σL 0 ≤ σL t ∧ C t - C 0 ≤ ε t - ε 0 ∧ ε t - ε 0 ≤ t * fB P := by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  have hK : 0 < kL + kB * φ / (1 - φ) := h.compliance_pos 0
  have hσ : ∀ t ∈ Icc 0 T, σL 0 ≤ σL t := Part1.comparison (u' := fun _ => 0) continuousOn_const
    (fun t _ => hasDerivWithinAt_const t _ _) h.contσ h.rateσ le_rfl fun t ht hlt => by
      refine nonneg_of_mul_nonneg_left ?_ hK
      rw [h.gain t ht]
      linarith [hslow t ht (hlt.le.trans h₀.2)]
  intro t ht
  have h1 := Part1.comparison (u := fun t => C t - C 0 + kL * (σL t - σL 0))
    (v := fun t => ε t - ε 0)
    ((hC.sub continuousOn_const).add (continuousOn_const.mul (h.contσ.sub continuousOn_const)))
    (fun z hz => ((hC' z hz).sub_const _).add (((h.rateσ z hz).sub_const _).const_mul _))
    (h.contε.sub continuousOn_const) (fun z hz => (h.rateε z hz).sub_const _) (by simp)
    (fun z hz _ => by linarith [h.layer z hz]) t ht
  have h2 := Part1.comparison (u := fun t => ε t - ε 0 + kB * φ / (1 - φ) * (σL t - σL 0))
    (v := fun t => t * fB P) (v' := fun _ => fB P)
    ((h.contε.sub continuousOn_const).add (continuousOn_const.mul (h.contσ.sub continuousOn_const)))
    (fun z hz => ((h.rateε z hz).sub_const _).add (((h.rateσ z hz).sub_const _).const_mul _))
    (continuousOn_id.mul continuousOn_const)
    (fun z _ => by simpa using ((hasDerivAt_id z).mul_const (fB P)).hasDerivWithinAt) (by simp)
    (fun z hz _ => by
      have hzI := Ico_subset_Icc_self hz
      have h3 : rB z = e z + kB * φ / (1 - φ) * v z := by
        rw [← h.metal z hz]
        ring
      have h4 : σB z ≤ P := by
        nlinarith [h.equil z hzI, mul_le_mul_of_nonneg_left (h₀.1.trans (hσ z hzI)) h.share.1.le]
      linarith [hB z hz, hfB h4]) t ht
  have h5 := sub_nonneg.2 (hσ t ht)
  have h6 : 0 < kB * φ / (1 - φ) := div_pos (mul_pos (h.posB 0) h.share.1) hφ
  exact ⟨hσ t ht, by linarith [mul_nonneg (h.posL 0).le h5], by linarith [mul_nonneg h6.le h5]⟩

/-- With elastic loading the extra stress of a layer that was there before the load costs at most
the elastic strain by which the metal alone would stretch more than the layer alone. -/
theorem excess_of_elastic_start {EB EL : ℝ} (hEB : 0 < EB) (hEL : 0 < EL) (hφ : φ ∈ Ioo 0 1) :
    (1 / EL + 1 / EB * φ / (1 - φ)) * (EL * P / (φ * EL + (1 - φ) * EB) - P) =
      P * (1 / EB - 1 / EL) := by
  have h1 : 1 - φ ≠ 0 := by linarith [hφ.2]
  have h2 : φ * EL + (1 - φ) * EB ≠ 0 :=
    (add_pos (mul_pos hφ.1 hEL) (mul_pos (by linarith [hφ.2]) hEB)).ne'
  have h3 : EL * P / (φ * EL + (1 - φ) * EB) - P =
      (1 - φ) * P * (EL - EB) / (φ * EL + (1 - φ) * EB) := by
    rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
    ring
  have h4 : 1 / EL + 1 / EB * φ / (1 - φ) =
      (φ * EL + (1 - φ) * EB) / (EL * EB * (1 - φ)) := by
    field_simp
    ring
  rw [h3, h4, mul_comm, div_mul_div_cancel₀ h2]
  field_simp

/-- Fibres that start with the same stress `P ≥ 0`, share a strain and creep along their stresses
are never in compression. The force of all the fibres in compression together cannot grow. -/
theorem no_compression {ι : Type*} [Fintype ι] {φ : ι → ℝ} {κ P T : ℝ} {ε : ℝ → ℝ} {σ c : ι → ℝ → ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hφ : ∀ j, 0 ≤ φ j) (hsum : ∑ j, φ j = 1) (hκ : 0 < κ) (hP : 0 ≤ P)
    (hequil : ∀ t ∈ Icc 0 T, ∑ j, φ j * σ j t = P)
    (hcompat : ∀ j, ∀ t ∈ Icc 0 T, κ * σ j t + c j t = ε t) (hc₀ : ∀ j, c j 0 = 0)
    (hc : ∀ j, ContinuousOn (c j) (Icc 0 T))
    (hrate : ∀ j, ∀ t ∈ Ico 0 T, HasDerivWithinAt (c j) (f j t (σ j t)) (Ici t) t)
    (htens : ∀ j, ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ x → 0 ≤ f j t x)
    (hcomp : ∀ j, ∀ t ∈ Ico 0 T, ∀ x ≤ 0, f j t x ≤ 0) :
    ∀ j, ∀ t ∈ Icc 0 T, φ j = 0 ∨ 0 ≤ σ j t := by
  classical
  -- the strain is the mean of the creep strains and the elastic strain of the load
  have hε : ∀ t ∈ Icc 0 T, ε t = κ * P + ∑ j, φ j * c j t := fun t ht => by
    calc ε t = ∑ j, φ j * ε t := by rw [← Finset.sum_mul, hsum, one_mul]
      _ = ∑ j, (κ * (φ j * σ j t) + φ j * c j t) :=
        Finset.sum_congr rfl fun j _ => by rw [← hcompat j t ht]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hequil t ht]
  -- the size of the compression of a fibre, times `κ`
  set n : ι → ℝ → ℝ := fun j t => c j t - (κ * P + ∑ l, φ l * c l t) with hn
  have hnσ : ∀ j, ∀ t ∈ Icc 0 T, n j t = -(κ * σ j t) := fun j t ht => by
    simp only [hn, ← hε t ht, ← hcompat j t ht]
    ring
  have hncont : ∀ j, ContinuousOn (n j) (Icc 0 T) := fun j => (hc j).sub
    (continuousOn_const.add (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hc l)))
  have hN : ∀ t ∈ Ico 0 T, ∃ d ≤ 0,
      HasDerivWithinAt (fun z => ∑ j, φ j * max (n j z) 0) d (Ici t) t := fun t ht => by
    have htI := Ico_subset_Icc_self ht
    set E := ∑ l, φ l * f l t (σ l t) with hE
    have h1 : ∀ j, HasDerivWithinAt (n j) (f j t (σ j t) - E) (Ioi t) t := fun j =>
      ((hrate j t ht).sub ((HasDerivWithinAt.fun_sum fun l _ =>
        (hrate l t ht).const_mul (φ l)).const_add (κ * P))).mono Ioi_subset_Ici_self
    -- the fibres in compression are `S`
    have h2 : ∀ j, ∃ b : Prop, HasDerivWithinAt (fun z => max (n j z) 0)
        (if b then f j t (σ j t) - E else 0) (Ioi t) t ∧ (b → f j t (σ j t) ≤ 0) ∧
          (¬b → 0 ≤ f j t (σ j t)) := fun j => by
      rcases hasDerivWithinAt_posPart (h1 j) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [hnσ j t htI] at h4
      · exact ⟨False, by simpa using h3, False.elim, fun _ =>
          htens j t ht _ (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ κ * σ j t) hκ)⟩
      · exact ⟨True, by simpa using h3, fun _ => hcomp j t ht _
          (nonpos_of_mul_nonpos_right (by linarith : κ * σ j t ≤ 0) hκ), fun h => (h trivial).elim⟩
    choose S hS hneg hpos using h2
    refine ⟨∑ j, φ j * if S j then f j t (σ j t) - E else 0, ?_,
      (HasDerivWithinAt.fun_sum fun j _ => (hS j).const_mul (φ j)).Ici_of_Ioi⟩
    set A := ∑ j, φ j * if S j then f j t (σ j t) else 0 with hA
    set B := ∑ j, φ j * if S j then 0 else f j t (σ j t) with hB
    set s := ∑ j, φ j * if S j then 1 else 0 with hs
    have h3 : E = A + B := by
      rw [hE, hA, hB, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have h4 : ∑ j, φ j * (if S j then f j t (σ j t) - E else 0) = A - s * E := by
      rw [hA, hs, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have h5 : A ≤ 0 := Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hφ j) (by split_ifs with h; exacts [hneg j h, le_rfl])
    have h6 : 0 ≤ B := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hφ j) (by split_ifs with h; exacts [le_rfl, hpos j h])
    have h7 : 0 ≤ s := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hφ j) (by split_ifs <;> norm_num)
    have h8 : s ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (hφ j) (by split_ifs <;> norm_num)
    rw [h4, h3]
    nlinarith [mul_nonneg h7 h6, mul_nonneg_of_nonpos_of_nonpos h5 (sub_nonpos.2 h8)]
  choose! d hd hd' using hN
  intro j t ht
  have h1 := Part1.comparison (v := fun _ => 0) (v' := fun _ => 0)
    (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul fun z hz =>
      (hncont j z hz).max continuousWithinAt_const) hd' continuousOn_const
    (fun t _ => hasDerivWithinAt_const t _ _)
    (by simp [hn, hc₀, max_eq_right (neg_nonpos.2 (mul_nonneg hκ.le hP))])
    (fun t ht _ => hd t ht) t ht
  have h2 : φ j * max (n j t) 0 ≤ 0 := (Finset.single_le_sum (f := fun j => φ j * max (n j t) 0)
    (fun l _ => mul_nonneg (hφ l) (le_max_right _ _)) (Finset.mem_univ j)).trans h1
  refine (hφ j).eq_or_lt.imp Eq.symm fun h3 => ?_
  have h4 := (le_max_left (n j t) 0).trans (nonpos_of_mul_nonpos_right h2 h3)
  rw [hnσ j t ht] at h4
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ κ * σ j t) hκ

/-- **W16 (a layer that grows inwards).** The section consists of fibres `j` with the shares `φ j`
of the area and one modulus that stays constant. The mean stress is `P ≥ 0`. Each fibre creeps along
its stress and follows a law `f j` of its own that changes with time. So a layer may grow inwards at
any speed, with any profile of hardening. At every instant and every stress in tension the fibre `i`
creeps no faster than any other, as the face of the layer does, and the fibre `k` no slower, as the
plain metal at the core does with its constant law `f₀`. The laws of these two do not fall with
stress. Then no fibre is ever in compression, the face always carries at least the mean stress and
the core at most, no fibre carries more than the face, and the creep strain of the face never
exceeds the strain that the section gains, nor the creep strain of the same section without a
layer. -/
theorem slowest_fibre {ι : Type*} [Fintype ι] {φ : ι → ℝ} {κ P T : ℝ} {ε : ℝ → ℝ} {σ c : ι → ℝ → ℝ}
    {f : ι → ℝ → ℝ → ℝ} {f₀ : ℝ → ℝ} {i k : ι} (hφ : ∀ j, 0 < φ j) (hsum : ∑ j, φ j = 1)
    (hκ : 0 < κ) (hP : 0 ≤ P) (hequil : ∀ t ∈ Icc 0 T, ∑ j, φ j * σ j t = P)
    (hcompat : ∀ j, ∀ t ∈ Icc 0 T, κ * σ j t + c j t = ε t) (hc₀ : ∀ j, c j 0 = 0)
    (hc : ∀ j, ContinuousOn (c j) (Icc 0 T))
    (hrate : ∀ j, ∀ t ∈ Ico 0 T, HasDerivWithinAt (c j) (f j t (σ j t)) (Ici t) t)
    (htens : ∀ j, ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ x → 0 ≤ f j t x)
    (hcomp : ∀ j, ∀ t ∈ Ico 0 T, ∀ x ≤ 0, f j t x ≤ 0)
    (hmono : ∀ t ∈ Ico 0 T, Monotone (f i t)) (hf₀ : Monotone f₀)
    (hcore : ∀ t ∈ Ico 0 T, f k t = f₀)
    (hslow : ∀ j, ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ x → f i t x ≤ f j t x)
    (hfast : ∀ j, ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ x → f j t x ≤ f₀ x) :
    ∀ t ∈ Icc 0 T, (∀ j, 0 ≤ σ j t ∧ σ j t ≤ σ i t) ∧ P ≤ σ i t ∧ σ k t ≤ P ∧ c i t ≤ ε t - ε 0 ∧
      ε t - ε 0 ≤ t * f₀ P := by
  have hσ₀ : ∀ j, ∀ t ∈ Icc 0 T, 0 ≤ σ j t := fun j t ht =>
    (no_compression (fun j => (hφ j).le) hsum hκ hP hequil hcompat hc₀ hc hrate htens hcomp j t
      ht).resolve_left (hφ j).ne'
  -- a fibre with less creep strain has more stress
  have hσ : ∀ j l, ∀ z ∈ Icc 0 T, κ * (σ j z - σ l z) = c l z - c j z := fun j l z hz => by
    linarith [hcompat j z hz, hcompat l z hz]
  have hstress : ∀ j l, ∀ z ∈ Icc 0 T, c l z ≤ c j z → σ j z ≤ σ l z := fun j l z hz h1 => by
    have h2 := hσ j l z hz
    nlinarith
  have hface : ∀ j, ∀ z ∈ Icc 0 T, σ j z ≤ σ i z := fun j z hz => hstress j i z hz <|
    Part1.comparison (hc i) (hrate i) (hc j) (hrate j) (by rw [hc₀, hc₀]) (fun y hy hlt =>
      (hmono y hy (hstress i j y (Ico_subset_Icc_self hy) hlt.le)).trans
        (hslow j y hy _ (hσ₀ j y (Ico_subset_Icc_self hy)))) z hz
  have hmetal : ∀ j, ∀ z ∈ Icc 0 T, σ k z ≤ σ j z := fun j z hz => hstress k j z hz <|
    Part1.comparison (hc j) (hrate j) (hc k) (hrate k) (by rw [hc₀, hc₀]) (fun y hy hlt => by
      rw [hcore y hy]
      have hyI := Ico_subset_Icc_self hy
      exact (hfast j y hy _ (hσ₀ j y hyI)).trans (hf₀ (hstress j k y hyI hlt.le))) z hz
  have hmean : ∀ z ∈ Icc 0 T, P ≤ σ i z ∧ σ k z ≤ P := fun z hz => by
    rw [← hequil z hz, ← one_mul (σ i z), ← one_mul (σ k z), ← hsum, Finset.sum_mul, Finset.sum_mul]
    exact ⟨Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hface j z hz) (hφ j).le,
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmetal j z hz) (hφ j).le⟩
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  -- every fibre starts at the mean stress
  have hstart : ε 0 = κ * P := by
    have h1 := hmean 0 h0
    have h2 := hσ i k 0 h0
    rw [hc₀, hc₀, sub_self] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left hκ.ne'
    rw [← hcompat i 0 h0, hc₀, add_zero, le_antisymm (by linarith) h1.1]
  have hk : c k t ≤ t * f₀ P := by
    refine Part1.comparison (v := fun t => t * f₀ P) (v' := fun _ => f₀ P) (hc k) (hrate k)
      (continuousOn_id.mul continuousOn_const)
      (fun z _ => by simpa using ((hasDerivAt_id z).mul_const (f₀ P)).hasDerivWithinAt)
      (by simp [hc₀]) (fun z hz _ => ?_) t ht
    rw [hcore z hz]
    exact hf₀ (hmean z (Ico_subset_Icc_self hz)).2
  refine ⟨fun j => ⟨hσ₀ j t ht, hface j t ht⟩, (hmean t ht).1, (hmean t ht).2, ?_, ?_⟩
  · linarith [hcompat i t ht, mul_le_mul_of_nonneg_left (hmean t ht).1 hκ.le]
  · linarith [hcompat k t ht, mul_le_mul_of_nonneg_left (hmean t ht).2 hκ.le]

/-- **W17 (why new stiffness must form without stress).** Suppose instead that the stress were the
modulus of the instant times the whole elastic strain. Strain a bar to `x` with the modulus `E`, let
the modulus grow to `E'`, and let the bar go. The work put in is negative: the bar has given out the
energy `(E' - E) x² / 2`, which no load has supplied. -/
theorem total_form_gains {E E' x : ℝ} (hE : E < E') (hx : x ≠ 0) :
    (∫ y in 0..x, E * y) + ∫ y in x..0, E' * y = -((E' - E) * x ^ 2 / 2) ∧
      (∫ y in 0..x, E * y) + ∫ y in x..0, E' * y < 0 := by
  have h1 : (∫ y in 0..x, E * y) + ∫ y in x..0, E' * y = -((E' - E) * x ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_id]
    ring
  refine ⟨h1, h1 ▸ ?_⟩
  have := mul_pos (sub_pos.2 hE) (pow_pos (abs_pos.2 hx) 2)
  rw [sq_abs] at this
  linarith

end Part8
