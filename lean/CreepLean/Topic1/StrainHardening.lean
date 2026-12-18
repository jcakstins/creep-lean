module

public import CreepLean.Topic1.Defs
public import CreepLean.ODE.Comparison

/-!
# Topic 1, Part G — strain-hardening creep laws

R5 assessments use a strain-hardening creep law: the creep rate `F σ e` depends on the stress
and on the creep strain accumulated so far. The dwell is then described by the creep strain
`ε(t)` accumulated in the dwell, with stress `σ₀ − (E/Z)·ε` (`IsSHDwell` in `Defs.lean`).
`ε₀ = 0` is primary creep re-initiated at the start of the dwell.

Proved here, all for no primary load:

* `G1`, `G2` creep strain and stress are non-decreasing in `Z`, for **any** hardening law
  (rate non-decreasing in stress, zero at zero stress, non-increasing in strain).
* `G4` damage per dwell is non-decreasing in `Z` for any hardening law, when the ductility
  depends on stress only (a lower shelf, for example).
* `G3`, `G5`, `G5b` for a hardening law of the form `F σ e = a(σ)/c(e)` with `a` and `c`
  log-concave (power laws are), the creep rate at every instant is non-decreasing in `Z`, and
  so is any damage rate that rises with both strain rate and stress.

Write the stress dependence so that it is monotone on the whole real line, for example with
`norton`. The power `s ^ n` alone is not, under Lean's convention for negative `s`.

## What is not true in general

`G5` cannot be extended to every hardening law. If creep stops at a finite strain (saturating
primary creep) and ductility rises with strain rate, a *lower* follow-up factor can give
*more* damage. Example, with `E = σ₀ = 1`, `ε₀ = 0`, `T = 1`: the creep rate is `1` for
stress above `0.8`, `1/2` for stress in `(0, 0.8]`, and `0` once the creep strain reaches
`1/2`; the ductility is `max(1, 2ε̇)`. With `Z = 1` the damage is `0.2/2 + 0.3/1 = 0.4`; with
`Z = 2` it is `0.4/2 + 0.1/1 = 0.3`. Both dwells use up the same strain, but the low-`Z`
dwell spends more of it at the low rate, where the ductility is lower. This example is
checked in exact arithmetic by `numerics/checks/topic1_statements.py`; it is not formalised.

## Open

* Relaxation with primary load *and* strain hardening (both rates evaluated at the same
  accumulated strain). Monotonicity in `Z` is not proved.
* The composite law "larger of primary and secondary rate" with rate-dependent ductility.
  No violation was found numerically.
-/

@[expose] public section

open Set Filter Topology

namespace CreepLean

/-- The creep strain accumulated in the dwell is non-negative. -/
theorem IsSHDwell.nonneg {E Z σ₀ ε₀ T : ℝ} {F : ℝ → ℝ → ℝ} {ε : ℝ → ℝ}
    (h : IsSHDwell E Z F σ₀ ε₀ T ε) : ∀ t ∈ Icc 0 T, 0 ≤ ε t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [h.init]
  · exact (h.pos t ⟨h0, ht.2⟩).le

/-- **G0 (the stress does not change sign).** Starting from `σ₀ ≥ 0`, the stress
`σ₀ − (E/Z)·ε` stays non-negative. -/
theorem sh_stress_nonneg {E Z σ₀ ε₀ T : ℝ} {F : ℝ → ℝ → ℝ} {ε : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 ≤ σ₀)
    (hFσ : ∀ e, ε₀ < e → Monotone fun s => F s e) (hF0 : ∀ e, ε₀ < e → F 0 e = 0)
    (h : IsSHDwell E Z F σ₀ ε₀ T ε) :
    ∀ t ∈ Icc 0 T, 0 ≤ σ₀ - E / Z * ε t := by
  have hc : 0 < E / Z := div_pos hE hZ
  have hid : E / Z * (Z * σ₀ / E) = σ₀ := by field_simp
  have key : ∀ t ∈ Icc 0 T, ε t ≤ Z * σ₀ / E := by
    refine comparison_open (v := fun _ => Z * σ₀ / E) (v' := fun _ => 0) h.cont h.deriv
      continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
      (by rw [h.init]; positivity) ?_
    intro t ht hlt
    have hneg : σ₀ - E / Z * ε t ≤ 0 := by
      have := mul_lt_mul_of_pos_left hlt hc
      linarith
    have he : ε₀ < ε₀ + ε t := by linarith [h.pos t ⟨ht.1, ht.2.le⟩]
    have := hFσ _ he hneg
    simp only at this
    rwa [hF0 _ he] at this
  intro t ht
  have h2 : E / Z * ε t ≤ E / Z * (Z * σ₀ / E) := mul_le_mul_of_nonneg_left (key t ht) hc.le
  linarith

/-- **G1 (creep strain is monotone in Z under strain hardening).** The creep rate `F σ e` is
non-decreasing in stress, zero at zero stress, and non-increasing in accumulated strain
(hardening). These are only required for total strain above `ε₀` and non-negative stress. -/
theorem sh_strain_mono_Z {E Z₁ Z₂ σ₀ ε₀ T : ℝ} {F : ℝ → ℝ → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 ≤ σ₀)
    (hFσ : ∀ e, ε₀ < e → Monotone fun s => F s e) (hF0 : ∀ e, ε₀ < e → F 0 e = 0)
    (hFε : ∀ s, 0 ≤ s → AntitoneOn (F s) (Ioi ε₀))
    (h₁ : IsSHDwell E Z₁ F σ₀ ε₀ T ε₁) (h₂ : IsSHDwell E Z₂ F σ₀ ε₀ T ε₂) :
    ∀ t ∈ Icc 0 T, ε₁ t ≤ ε₂ t := by
  have hZ₂ : 0 < Z₂ := hZ₁.trans_le hZ
  have hs₂ := sh_stress_nonneg hE hZ₂ hσ₀ hFσ hF0 h₂
  refine comparison_open h₁.cont h₁.deriv h₂.cont h₂.deriv (by rw [h₁.init, h₂.init]) ?_
  intro t ht hlt
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hε₁ := h₁.pos t ⟨ht.1, ht.2.le⟩
  have hε₂ := h₂.pos t ⟨ht.1, ht.2.le⟩
  have hdiv : E / Z₂ ≤ E / Z₁ := div_le_div_of_nonneg_left hE.le hZ₁ hZ
  have hσ : σ₀ - E / Z₁ * ε₁ t ≤ σ₀ - E / Z₂ * ε₂ t := by
    have h1 : E / Z₂ * ε₂ t ≤ E / Z₂ * ε₁ t :=
      mul_le_mul_of_nonneg_left hlt.le (div_pos hE hZ₂).le
    have h2 : E / Z₂ * ε₁ t ≤ E / Z₁ * ε₁ t := mul_le_mul_of_nonneg_right hdiv hε₁.le
    linarith
  calc F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t)
      ≤ F (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₁ t) := hFσ _ (by linarith) hσ
    _ ≤ F (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t) :=
        hFε _ (hs₂ t ht') (by simp [hε₂]) (by simp [hε₁]) (by linarith)

/-- **G2 (stress is monotone in Z under strain hardening).** Same hypotheses as `G1`. -/
theorem sh_stress_mono_Z {E Z₁ Z₂ σ₀ ε₀ T : ℝ} {F : ℝ → ℝ → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 ≤ σ₀)
    (hFσ : ∀ e, ε₀ < e → Monotone fun s => F s e) (hF0 : ∀ e, ε₀ < e → F 0 e = 0)
    (hFε : ∀ s, 0 ≤ s → AntitoneOn (F s) (Ioi ε₀))
    (h₁ : IsSHDwell E Z₁ F σ₀ ε₀ T ε₁) (h₂ : IsSHDwell E Z₂ F σ₀ ε₀ T ε₂) :
    ∀ t ∈ Icc 0 T, σ₀ - E / Z₁ * ε₁ t ≤ σ₀ - E / Z₂ * ε₂ t := by
  have hZ₂ : 0 < Z₂ := hZ₁.trans_le hZ
  have hG1 := sh_strain_mono_Z hE hZ₁ hZ hσ₀ hFσ hF0 hFε h₁ h₂
  have hs₁ := sh_stress_nonneg hE hZ₁ hσ₀ hFσ hF0 h₁
  have key : ∀ t ∈ Icc 0 T, ε₂ t / Z₂ ≤ ε₁ t / Z₁ := by
    refine comparison_open (u := fun t => ε₂ t / Z₂) (v := fun t => ε₁ t / Z₁)
      (u' := fun t => F (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t) / Z₂)
      (v' := fun t => F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t) / Z₁)
      (h₂.cont.div_const _) (fun t ht => (h₂.deriv t ht).div_const _)
      (h₁.cont.div_const _) (fun t ht => (h₁.deriv t ht).div_const _)
      (by simp [h₁.init, h₂.init]) ?_
    intro t ht hlt
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hε₁ := h₁.pos t ⟨ht.1, ht.2.le⟩
    have hε₂ := h₂.pos t ⟨ht.1, ht.2.le⟩
    have hσ : σ₀ - E / Z₂ * ε₂ t ≤ σ₀ - E / Z₁ * ε₁ t := by
      have e1 : E / Z₁ * ε₁ t = E * (ε₁ t / Z₁) := by ring
      have e2 : E / Z₂ * ε₂ t = E * (ε₂ t / Z₂) := by ring
      rw [e1, e2]
      have := mul_lt_mul_of_pos_left hlt hE
      linarith
    have step1 : F (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t) ≤ F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₂ t) :=
      hFσ _ (by linarith) hσ
    have step2 : F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₂ t) ≤ F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t) :=
      hFε _ (hs₁ t ht') (by simp [hε₁]) (by simp [hε₂]) (by linarith [hG1 t ht'])
    have hpos : 0 ≤ F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t) := by
      have := hFσ (ε₀ + ε₁ t) (by linarith) (hs₁ t ht')
      simp only at this
      rwa [hF0 _ (by linarith)] at this
    calc F (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t) / Z₂
        ≤ F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t) / Z₂ :=
          div_le_div_of_nonneg_right (step1.trans step2) hZ₂.le
      _ ≤ F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t) / Z₁ :=
          div_le_div_of_nonneg_left hpos hZ₁ hZ
  intro t ht
  have e1 : E / Z₁ * ε₁ t = E * (ε₁ t / Z₁) := by ring
  have e2 : E / Z₂ * ε₂ t = E * (ε₂ t / Z₂) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left (key t ht) hE.le
  linarith

/-- **G3 (creep rate is monotone in Z for separable log-concave hardening).** Take a hardening
law `F σ e = a(σ)/c(e)` with `a` and `c` non-decreasing and log-concave: `halc` says `a'/a` is
non-increasing and `hclc` says `c'/c` is non-increasing. Power laws `a = A·σⁿ`, `c = e^m`
qualify. Then the creep rate at every instant after the start is non-decreasing in `Z`.

`c ε₀ = 0` is allowed: that is primary creep re-initiated at the start of the dwell (infinite
initial rate). `hpos₁` asks that the stress of the lower-`Z` dwell stays positive. -/
theorem sh_rate_mono_Z {E Z₁ Z₂ σ₀ ε₀ T : ℝ} {a a' c c' : ℝ → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 < σ₀)
    (ha : Monotone a) (ha0 : a 0 = 0) (hapos : ∀ s, 0 < s → 0 < a s)
    (hda : ∀ s, HasDerivAt a (a' s) s)
    (halc : ∀ x y, 0 < x → x ≤ y → a' y * a x ≤ a' x * a y)
    (hc : MonotoneOn c (Ici ε₀)) (hcpos : ∀ e, ε₀ < e → 0 < c e)
    (hcc : ContinuousOn c (Ici ε₀)) (hdc : ∀ e, ε₀ < e → HasDerivAt c (c' e) e)
    (hclc : ∀ x y, ε₀ < x → x ≤ y → c' y * c x ≤ c' x * c y)
    (h₁ : IsSHDwell E Z₁ (fun s e => a s / c e) σ₀ ε₀ T ε₁)
    (h₂ : IsSHDwell E Z₂ (fun s e => a s / c e) σ₀ ε₀ T ε₂)
    (hpos₁ : ∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z₁ * ε₁ t) :
    ∀ t ∈ Ioc 0 T,
      a (σ₀ - E / Z₁ * ε₁ t) / c (ε₀ + ε₁ t) ≤ a (σ₀ - E / Z₂ * ε₂ t) / c (ε₀ + ε₂ t) := by
  have hZ₂ : 0 < Z₂ := hZ₁.trans_le hZ
  have hFσ : ∀ e, ε₀ < e → Monotone fun s => a s / c e :=
    fun e he s s' hss => div_le_div_of_nonneg_right (ha hss) (hcpos e he).le
  have hF0 : ∀ e, ε₀ < e → a 0 / c e = 0 := fun e _ => by rw [ha0, zero_div]
  have hFε : ∀ s, 0 ≤ s → AntitoneOn (fun e => a s / c e) (Ioi ε₀) := by
    intro s hs x hx y hy hxy
    exact div_le_div_of_nonneg_left (ha0 ▸ ha hs) (hcpos x hx)
      (hc (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy)
  have hG1 := sh_strain_mono_Z hE hZ₁ hZ hσ₀.le hFσ hF0 hFε h₁ h₂
  have hG2 := sh_stress_mono_Z hE hZ₁ hZ hσ₀.le hFσ hF0 hFε h₁ h₂
  have hpos₂ : ∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z₂ * ε₂ t := fun t ht =>
    (hpos₁ t ht).trans_le (hG2 t ht)
  have ha' : ∀ s, 0 ≤ a' s := fun s => (hda s).nonneg_of_monotone ha
  -- reciprocal rate history: continuity and right derivative, for either trajectory
  have hrec : ∀ {Z : ℝ} {ε : ℝ → ℝ}, IsSHDwell E Z (fun s e => a s / c e) σ₀ ε₀ T ε →
      (∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z * ε t) →
      ContinuousOn (fun t => c (ε₀ + ε t) / a (σ₀ - E / Z * ε t)) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivWithinAt (fun t => c (ε₀ + ε t) / a (σ₀ - E / Z * ε t))
        (c' (ε₀ + ε t) / c (ε₀ + ε t) + E / Z * (a' (σ₀ - E / Z * ε t) / a (σ₀ - E / Z * ε t)))
        (Ici t) t := by
    intro Z ε h hpos
    have hσc : ContinuousOn (fun t => σ₀ - E / Z * ε t) (Icc 0 T) :=
      continuousOn_const.sub (continuousOn_const.mul h.cont)
    have hac : ContinuousOn (fun t => a (σ₀ - E / Z * ε t)) (Icc 0 T) := by
      intro t ht
      exact ContinuousAt.comp_continuousWithinAt (f := fun t => σ₀ - E / Z * ε t)
        (hda _).continuousAt (hσc t ht)
    have hcε : ContinuousOn (fun t => c (ε₀ + ε t)) (Icc 0 T) :=
      hcc.comp (continuousOn_const.add h.cont)
        (fun t ht => by have := h.nonneg t ht; simp only [mem_Ici]; linarith)
    constructor
    · exact hcε.div hac (fun t ht => (hapos _ (hpos t ht)).ne')
    · intro t ht
      have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hεpos : ε₀ < ε₀ + ε t := by linarith [h.pos t ⟨ht.1, ht.2.le⟩]
      have hcp : 0 < c (ε₀ + ε t) := hcpos _ hεpos
      have hap : 0 < a (σ₀ - E / Z * ε t) := hapos _ (hpos t ht')
      have hd : HasDerivWithinAt ε (a (σ₀ - E / Z * ε t) / c (ε₀ + ε t)) (Ici t) t :=
        h.deriv t ht
      have hσd : HasDerivWithinAt (fun t => σ₀ - E / Z * ε t)
          (-(E / Z * (a (σ₀ - E / Z * ε t) / c (ε₀ + ε t)))) (Ici t) t :=
        (hd.const_mul (E / Z)).const_sub σ₀
      have hed : HasDerivWithinAt (fun t => ε₀ + ε t)
          (a (σ₀ - E / Z * ε t) / c (ε₀ + ε t)) (Ici t) t := hd.const_add ε₀
      have h1 : HasDerivWithinAt (fun t => a (σ₀ - E / Z * ε t))
          (a' (σ₀ - E / Z * ε t) * (-(E / Z * (a (σ₀ - E / Z * ε t) / c (ε₀ + ε t)))))
          (Ici t) t :=
        HasDerivAt.comp_hasDerivWithinAt (h := fun t => σ₀ - E / Z * ε t) t (hda _) hσd
      have h2 : HasDerivWithinAt (fun t => c (ε₀ + ε t))
          (c' (ε₀ + ε t) * (a (σ₀ - E / Z * ε t) / c (ε₀ + ε t))) (Ici t) t :=
        HasDerivAt.comp_hasDerivWithinAt (h := fun t => ε₀ + ε t) t (hdc _ hεpos) hed
      have h3 := h2.div h1 hap.ne'
      refine h3.congr_deriv ?_
      have alg : ∀ A C A' C' k : ℝ, 0 < A → 0 < C →
          (C' * (A / C) * A - C * (A' * -(k * (A / C)))) / A ^ 2 = C' / C + k * (A' / A) := by
        intro A C A' C' k hA hC
        field_simp
        ring
      exact alg _ _ _ _ _ hap hcp
  obtain ⟨hc₁, hd₁⟩ := hrec h₁ hpos₁
  obtain ⟨hc₂, hd₂⟩ := hrec h₂ hpos₂
  have key := comparison_open hc₂ hd₂ hc₁ hd₁ (by simp [h₁.init, h₂.init]) (by
    intro t ht _
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hε₁ : ε₀ < ε₀ + ε₁ t := by linarith [h₁.pos t ⟨ht.1, ht.2.le⟩]
    have hε₂ : ε₀ < ε₀ + ε₂ t := by linarith [h₂.pos t ⟨ht.1, ht.2.le⟩]
    have he12 : ε₀ + ε₁ t ≤ ε₀ + ε₂ t := by linarith [hG1 t ht']
    have hs12 := hG2 t ht'
    have hs₁ := hpos₁ t ht'
    have hs₂ := hpos₂ t ht'
    have hc1 := hcpos _ hε₁
    have hc2 := hcpos _ hε₂
    have ha1 := hapos _ hs₁
    have ha2 := hapos _ hs₂
    have hI : c' (ε₀ + ε₂ t) / c (ε₀ + ε₂ t) ≤ c' (ε₀ + ε₁ t) / c (ε₀ + ε₁ t) := by
      rw [div_le_div_iff₀ hc2 hc1]
      exact hclc _ _ hε₁ he12
    have hII0 : a' (σ₀ - E / Z₂ * ε₂ t) / a (σ₀ - E / Z₂ * ε₂ t)
        ≤ a' (σ₀ - E / Z₁ * ε₁ t) / a (σ₀ - E / Z₁ * ε₁ t) := by
      rw [div_le_div_iff₀ ha2 ha1]
      exact halc _ _ hs₁ hs12
    have hnn : 0 ≤ a' (σ₀ - E / Z₂ * ε₂ t) / a (σ₀ - E / Z₂ * ε₂ t) :=
      div_nonneg (ha' _) ha2.le
    have hdiv : E / Z₂ ≤ E / Z₁ := div_le_div_of_nonneg_left hE.le hZ₁ hZ
    have hII : E / Z₂ * (a' (σ₀ - E / Z₂ * ε₂ t) / a (σ₀ - E / Z₂ * ε₂ t))
        ≤ E / Z₁ * (a' (σ₀ - E / Z₁ * ε₁ t) / a (σ₀ - E / Z₁ * ε₁ t)) :=
      calc E / Z₂ * (a' (σ₀ - E / Z₂ * ε₂ t) / a (σ₀ - E / Z₂ * ε₂ t))
          ≤ E / Z₁ * (a' (σ₀ - E / Z₂ * ε₂ t) / a (σ₀ - E / Z₂ * ε₂ t)) :=
            mul_le_mul_of_nonneg_right hdiv hnn
        _ ≤ E / Z₁ * (a' (σ₀ - E / Z₁ * ε₁ t) / a (σ₀ - E / Z₁ * ε₁ t)) :=
            mul_le_mul_of_nonneg_left hII0 (div_pos hE hZ₁).le
    linarith)
  intro t ht
  have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have hk := key t ht'
  have hc1 := hcpos _ (show ε₀ < ε₀ + ε₁ t by linarith [h₁.pos t ht])
  have hc2 := hcpos _ (show ε₀ < ε₀ + ε₂ t by linarith [h₂.pos t ht])
  have ha1 := hapos _ (hpos₁ t ht')
  have ha2 := hapos _ (hpos₂ t ht')
  rw [div_le_div_iff₀ hc1 hc2]
  rw [div_le_div_iff₀ ha2 ha1] at hk
  linarith

/-- **G5 (damage rate is monotone in Z for separable log-concave hardening).** With the
hypotheses of `G3`, any damage rate `D(ε̇, σ)` that is non-decreasing in both arguments is
non-decreasing in `Z` at every instant of the dwell. For Norton-type stress dependence and
SMDE ductility, `D = ε̇/ε_f` qualifies when `0 ≤ n₁ ≤ 1` and `m₁ ≥ 0`, with or without
shelves. -/
theorem sh_damageRate_mono_Z {E Z₁ Z₂ σ₀ ε₀ T : ℝ} {a a' c c' : ℝ → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 < σ₀)
    (ha : Monotone a) (ha0 : a 0 = 0) (hapos : ∀ s, 0 < s → 0 < a s)
    (hda : ∀ s, HasDerivAt a (a' s) s)
    (halc : ∀ x y, 0 < x → x ≤ y → a' y * a x ≤ a' x * a y)
    (hc : MonotoneOn c (Ici ε₀)) (hcpos : ∀ e, ε₀ < e → 0 < c e)
    (hcc : ContinuousOn c (Ici ε₀)) (hdc : ∀ e, ε₀ < e → HasDerivAt c (c' e) e)
    (hclc : ∀ x y, ε₀ < x → x ≤ y → c' y * c x ≤ c' x * c y)
    (hD : ∀ r r' s s', 0 < r → r ≤ r' → 0 < s → s ≤ s' → D r s ≤ D r' s')
    (h₁ : IsSHDwell E Z₁ (fun s e => a s / c e) σ₀ ε₀ T ε₁)
    (h₂ : IsSHDwell E Z₂ (fun s e => a s / c e) σ₀ ε₀ T ε₂)
    (hpos₁ : ∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z₁ * ε₁ t) :
    ∀ t ∈ Ioc 0 T,
      D (a (σ₀ - E / Z₁ * ε₁ t) / c (ε₀ + ε₁ t)) (σ₀ - E / Z₁ * ε₁ t)
        ≤ D (a (σ₀ - E / Z₂ * ε₂ t) / c (ε₀ + ε₂ t)) (σ₀ - E / Z₂ * ε₂ t) := by
  have hFσ : ∀ e, ε₀ < e → Monotone fun s => a s / c e :=
    fun e he s s' hss => div_le_div_of_nonneg_right (ha hss) (hcpos e he).le
  have hF0 : ∀ e, ε₀ < e → a 0 / c e = 0 := fun e _ => by rw [ha0, zero_div]
  have hFε : ∀ s, 0 ≤ s → AntitoneOn (fun e => a s / c e) (Ioi ε₀) := by
    intro s hs x hx y hy hxy
    exact div_le_div_of_nonneg_left (ha0 ▸ ha hs) (hcpos x hx)
      (hc (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy)
  have hG2 := sh_stress_mono_Z hE hZ₁ hZ hσ₀.le hFσ hF0 hFε h₁ h₂
  have hG3 := sh_rate_mono_Z hE hZ₁ hZ hσ₀ ha ha0 hapos hda halc hc hcpos hcc hdc hclc h₁ h₂ hpos₁
  intro t ht
  have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have hs₁ := hpos₁ t ht'
  have hr₁ : 0 < a (σ₀ - E / Z₁ * ε₁ t) / c (ε₀ + ε₁ t) :=
    div_pos (hapos _ hs₁) (hcpos _ (by linarith [h₁.pos t ht]))
  exact hD _ _ _ _ hr₁ (hG3 t ht) hs₁ (hG2 t ht')

/-- **G5b (damage per dwell is monotone in Z for separable log-concave hardening).** `G5`
integrated over the dwell. The two damage-rate histories are assumed integrable: with primary
creep re-initiated the rate is unbounded at the start of the dwell, so this is not automatic
for an arbitrary `D`. -/
theorem sh_damage_mono_Z {E Z₁ Z₂ σ₀ ε₀ T : ℝ} {a a' c c' : ℝ → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (ha : Monotone a) (ha0 : a 0 = 0) (hapos : ∀ s, 0 < s → 0 < a s)
    (hda : ∀ s, HasDerivAt a (a' s) s)
    (halc : ∀ x y, 0 < x → x ≤ y → a' y * a x ≤ a' x * a y)
    (hc : MonotoneOn c (Ici ε₀)) (hcpos : ∀ e, ε₀ < e → 0 < c e)
    (hcc : ContinuousOn c (Ici ε₀)) (hdc : ∀ e, ε₀ < e → HasDerivAt c (c' e) e)
    (hclc : ∀ x y, ε₀ < x → x ≤ y → c' y * c x ≤ c' x * c y)
    (hD : ∀ r r' s s', 0 < r → r ≤ r' → 0 < s → s ≤ s' → D r s ≤ D r' s')
    (h₁ : IsSHDwell E Z₁ (fun s e => a s / c e) σ₀ ε₀ T ε₁)
    (h₂ : IsSHDwell E Z₂ (fun s e => a s / c e) σ₀ ε₀ T ε₂)
    (hpos₁ : ∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z₁ * ε₁ t)
    (hint₁ : IntervalIntegrable
      (fun t => D (a (σ₀ - E / Z₁ * ε₁ t) / c (ε₀ + ε₁ t)) (σ₀ - E / Z₁ * ε₁ t))
      MeasureTheory.volume 0 T)
    (hint₂ : IntervalIntegrable
      (fun t => D (a (σ₀ - E / Z₂ * ε₂ t) / c (ε₀ + ε₂ t)) (σ₀ - E / Z₂ * ε₂ t))
      MeasureTheory.volume 0 T) :
    ∫ t in (0 : ℝ)..T, D (a (σ₀ - E / Z₁ * ε₁ t) / c (ε₀ + ε₁ t)) (σ₀ - E / Z₁ * ε₁ t)
      ≤ ∫ t in (0 : ℝ)..T, D (a (σ₀ - E / Z₂ * ε₂ t) / c (ε₀ + ε₂ t)) (σ₀ - E / Z₂ * ε₂ t) := by
  have hG5 := sh_damageRate_mono_Z hE hZ₁ hZ hσ₀ ha ha0 hapos hda halc hc hcpos hcc hdc hclc hD
    h₁ h₂ hpos₁
  exact intervalIntegral.integral_mono_on_of_le_Ioo hT hint₁ hint₂
    (fun t ht => hG5 t ⟨ht.1, ht.2.le⟩)

/-- **G4a (damage as an integral over creep strain).** For ductility that depends on stress
only, `∫₀ᵀ g(σ)·ε̇ dt = ∫₀^{ε(T)} g(σ₀ − (E/Z)·x) dx`, with `g = 1/ε_f`. -/
theorem sh_damage_eq_strain_integral {E Z σ₀ ε₀ T : ℝ} {F : ℝ → ℝ → ℝ} {g ε : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (hFσ : ∀ e, ε₀ < e → Monotone fun s => F s e) (hF0 : ∀ e, ε₀ < e → F 0 e = 0)
    (hgc : ContinuousOn g (Icc 0 σ₀))
    (h : IsSHDwell E Z F σ₀ ε₀ T ε) :
    ∫ t in (0 : ℝ)..T, g (σ₀ - E / Z * ε t) * F (σ₀ - E / Z * ε t) (ε₀ + ε t)
      = ∫ x in (0 : ℝ)..ε T, g (σ₀ - E / Z * x) := by
  have hc : 0 < E / Z := div_pos hE hZ
  have hs := sh_stress_nonneg hE hZ hσ₀ hFσ hF0 h
  have hmaps : ∀ t ∈ Icc 0 T, σ₀ - E / Z * ε t ∈ Icc 0 σ₀ := fun t ht =>
    ⟨hs t ht, by have := mul_nonneg hc.le (h.nonneg t ht); linarith⟩
  have hGc : ContinuousOn (fun x => g (σ₀ - E / Z * x)) {x | σ₀ - E / Z * x ∈ Icc 0 σ₀} :=
    hgc.comp (by fun_prop) (fun x hx => hx)
  have hf'nn : ∀ x ∈ Ioo 0 T, 0 ≤ F (σ₀ - E / Z * ε x) (ε₀ + ε x) := by
    intro x hx
    have he : ε₀ < ε₀ + ε x := by linarith [h.pos x ⟨hx.1, hx.2.le⟩]
    have := hFσ _ he (hs x (Ioo_subset_Icc_self hx))
    simp only at this
    rwa [hF0 _ he] at this
  have hder : ∀ x ∈ Ioo 0 T,
      HasDerivWithinAt ε (F (σ₀ - E / Z * ε x) (ε₀ + ε x)) (Ioi x) x :=
    fun x hx => (h.deriv x hx).mono Ioi_subset_Ici_self
  have hf'int : MeasureTheory.IntegrableOn (fun t => F (σ₀ - E / Z * ε t) (ε₀ + ε t))
      (Icc 0 T) MeasureTheory.volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact intervalIntegral.integrableOn_deriv_right_of_nonneg h.cont hder hf'nn
  have hGε : ContinuousOn ((fun x => g (σ₀ - E / Z * x)) ∘ ε) (Icc 0 T) :=
    hGc.comp h.cont hmaps
  have hsub := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := T) (f := ε)
    (f' := fun t => F (σ₀ - E / Z * ε t) (ε₀ + ε t)) (g := fun x => g (σ₀ - E / Z * x))
    (by rw [uIcc_of_le hT]; exact h.cont)
    (by
      intro x hx
      rw [min_eq_left hT, max_eq_right hT] at hx
      exact hder x hx)
    (by
      rw [min_eq_left hT, max_eq_right hT]
      refine hGc.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmaps t (Ioo_subset_Icc_self ht))
    (by
      rw [uIcc_of_le hT]
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.image_of_continuousOn h.cont) ?_
      refine hGc.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmaps t ht)
    (by
      rw [uIcc_of_le hT]
      exact hf'int.continuousOn_mul hGε isCompact_Icc)
  rw [h.init] at hsub
  exact hsub

/-- **G4 (rate-independent ductility: damage per dwell is monotone in Z for every hardening
law).** If the ductility depends on stress only (a constant shelf value, for example) and
does not rise with stress, damage per dwell is non-decreasing in `Z`. Here `g = 1/ε_f`, so the
left- and right-hand sides are `∫₀ᵀ ε̇/ε_f dt` for the two dwells. -/
theorem sh_damage_mono_Z_of_rate_independent {E Z₁ Z₂ σ₀ ε₀ T : ℝ} {F : ℝ → ℝ → ℝ}
    {g ε₁ ε₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (hFσ : ∀ e, ε₀ < e → Monotone fun s => F s e) (hF0 : ∀ e, ε₀ < e → F 0 e = 0)
    (hFε : ∀ s, 0 ≤ s → AntitoneOn (F s) (Ioi ε₀))
    (hg : MonotoneOn g (Icc 0 σ₀)) (hgc : ContinuousOn g (Icc 0 σ₀))
    (hg0 : ∀ s ∈ Icc 0 σ₀, 0 ≤ g s)
    (h₁ : IsSHDwell E Z₁ F σ₀ ε₀ T ε₁) (h₂ : IsSHDwell E Z₂ F σ₀ ε₀ T ε₂) :
    ∫ t in (0 : ℝ)..T, g (σ₀ - E / Z₁ * ε₁ t) * F (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t)
      ≤ ∫ t in (0 : ℝ)..T, g (σ₀ - E / Z₂ * ε₂ t) * F (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t) := by
  have hZ₂ : 0 < Z₂ := hZ₁.trans_le hZ
  rw [sh_damage_eq_strain_integral hE hZ₁ hσ₀ hT hFσ hF0 hgc h₁,
    sh_damage_eq_strain_integral hE hZ₂ hσ₀ hT hFσ hF0 hgc h₂]
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have he1 : 0 ≤ ε₁ T := h₁.nonneg T hT'
  have he12 : ε₁ T ≤ ε₂ T := sh_strain_mono_Z hE hZ₁ hZ hσ₀ hFσ hF0 hFε h₁ h₂ T hT'
  have hs1 := sh_stress_nonneg hE hZ₁ hσ₀ hFσ hF0 h₁ T hT'
  have hs2 := sh_stress_nonneg hE hZ₂ hσ₀ hFσ hF0 h₂ T hT'
  have hc1 : 0 < E / Z₁ := div_pos hE hZ₁
  have hc2 : 0 < E / Z₂ := div_pos hE hZ₂
  have hdiv : E / Z₂ ≤ E / Z₁ := div_le_div_of_nonneg_left hE.le hZ₁ hZ
  have hin1 : ∀ x ∈ Icc 0 (ε₁ T), σ₀ - E / Z₁ * x ∈ Icc 0 σ₀ := fun x hx =>
    ⟨by have := mul_le_mul_of_nonneg_left hx.2 hc1.le; linarith,
     by have := mul_nonneg hc1.le hx.1; linarith⟩
  have hin2 : ∀ x ∈ Icc 0 (ε₂ T), σ₀ - E / Z₂ * x ∈ Icc 0 σ₀ := fun x hx =>
    ⟨by have := mul_le_mul_of_nonneg_left hx.2 hc2.le; linarith,
     by have := mul_nonneg hc2.le hx.1; linarith⟩
  have hint2 : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ ε₂ T →
      IntervalIntegrable (fun x => g (σ₀ - E / Z₂ * x)) MeasureTheory.volume p q := by
    intro p q hp hpq hq
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    exact hgc.comp (by fun_prop) (fun x hx => hin2 x ⟨hp.trans hx.1, hx.2.trans hq⟩)
  have hint1 : IntervalIntegrable (fun x => g (σ₀ - E / Z₁ * x)) MeasureTheory.volume 0
      (ε₁ T) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he1]
    exact hgc.comp (by fun_prop) (fun x hx => hin1 x hx)
  have step1 : ∫ x in (0 : ℝ)..ε₁ T, g (σ₀ - E / Z₁ * x)
      ≤ ∫ x in (0 : ℝ)..ε₁ T, g (σ₀ - E / Z₂ * x) := by
    refine intervalIntegral.integral_mono_on he1 hint1 (hint2 0 (ε₁ T) le_rfl he1 he12) ?_
    intro x hx
    refine hg (hin1 x hx) (hin2 x ⟨hx.1, hx.2.trans he12⟩) ?_
    have := mul_le_mul_of_nonneg_right hdiv hx.1
    linarith
  have step2 : ∫ x in (0 : ℝ)..ε₁ T, g (σ₀ - E / Z₂ * x)
      ≤ ∫ x in (0 : ℝ)..ε₂ T, g (σ₀ - E / Z₂ * x) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint2 0 (ε₁ T) le_rfl he1 he12) (hint2 (ε₁ T) (ε₂ T) he1 he12 le_rfl)
    have hnn : 0 ≤ ∫ x in (ε₁ T)..(ε₂ T), g (σ₀ - E / Z₂ * x) :=
      intervalIntegral.integral_nonneg he12
        (fun x hx => hg0 _ (hin2 x ⟨he1.trans hx.1, hx.2⟩))
    linarith
  exact step1.trans step2

end CreepLean
