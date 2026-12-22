module

public import Part1.Relaxation

/-!
# Topic 1, Part D — relaxation with primary load

The relaxation equation with a primary (load-controlled) stress `σss`,

    dσ/dt = −(E / Zs) · (f(σ) − f(σss)),

is `IsFloorDwell` in `Defs.lean`. Public descriptions of R5 Volume 2/3 give the relaxation
equation in this form, with `σss` the rupture reference stress.

* `D1` the stress never undershoots `σss`; `D3` it tends to `σss`.
* `D4` the creep strain is forward creep at `σss` plus `Zs·(σ₀ − σ)/E`. Read backwards, this
  is the definition of the follow-up factor "after subtracting the steady-state creep strain".
* `D5`–`D7` stress, creep strain and damage are non-decreasing in `Zs`.
* `D8` a higher primary stress or a higher start-of-dwell stress gives a higher stress history.
* `D2`, `D2b` relaxing as if there were no primary load and then holding the stress at `σss`
  under-estimates the stress, and so every stress-monotone integral.

Everything here is proved (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part1

/-- The creep rate in excess of its value at `σss` is non-decreasing in stress. -/
theorem excess_monotone {f : ℝ → ℝ} (hf : Monotone f) (σss : ℝ) :
    Monotone fun s => f s - f σss := fun _ _ hab => sub_le_sub_right (hf hab) _

/-- **D1 (no undershoot).** With primary load the stress never drops below the primary-load
stress `σss`, never rises above `σ₀`, and never increases. -/
theorem floor_bounds {E Zs σss σ₀ T : ℝ} {f σ : ℝ → ℝ}
    (hE : 0 < E) (hZs : 0 < Zs) (hf : Monotone f) (hσ : σss ≤ σ₀)
    (h : IsFloorDwell E Zs f σss σ₀ T σ) :
    (∀ t ∈ Icc 0 T, σss ≤ σ t ∧ σ t ≤ σ₀) ∧ AntitoneOn σ (Icc 0 T) :=
  dwell_bounds_of_eq (f := fun s => f s - f σss) (σeq := σss) hE (fun _ _ => hZs)
    (excess_monotone hf σss) (sub_self _) hσ h

/-- **D2 (relaxing to zero and clipping under-estimates the stress).** With the same follow-up
factor, the stress with primary load is at least `max(σ_old(t), σss)`, where `σ_old` is the
stress history calculated as if there were no primary load. -/
theorem floor_dominates_clip {E Z σss σ₀ T : ℝ} {f σ σold : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hf : Monotone f) (hf0 : f 0 = 0) (hss : 0 ≤ σss)
    (hσ : σss ≤ σ₀)
    (h : IsFloorDwell E Z f σss σ₀ T σ) (hold : IsDwell E (fun _ => Z) f σ₀ T σold) :
    ∀ t ∈ Icc 0 T, max (σold t) σss ≤ σ t := by
  have hlow := (floor_bounds hE hZ hf hσ h).1
  have hfss : 0 ≤ f σss := hf0 ▸ hf hss
  have hcmp : ∀ t ∈ Icc 0 T, σold t ≤ σ t :=
    dwell_mono (f₁ := f) (f₂ := fun s => f s - f σss) (σ₂ := σ) hE (fun _ _ => hZ)
      (fun _ _ => le_rfl) hf hf0 (hss.trans hσ) le_rfl (fun _ _ => sub_le_self _ hfss) hold h
  exact fun t ht => max_le (hcmp t ht) (hlow t ht).1

/-- **D2b (… and so every stress-monotone integral).** Creep strain, damage, or any other
integral of a stress-monotone rate is at least as large with primary load as for the clipped
history of `D2`. -/
theorem floor_integral_dominates_clip {E Z σss σ₀ T : ℝ} {f h σ σold : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hf : Monotone f) (hf0 : f 0 = 0) (hss : 0 ≤ σss)
    (hσ : σss ≤ σ₀) (hT : 0 ≤ T) (hh : MonotoneOn h (Icc σss σ₀))
    (h' : IsFloorDwell E Z f σss σ₀ T σ) (hold : IsDwell E (fun _ => Z) f σ₀ T σold) :
    ∫ t in (0 : ℝ)..T, h (max (σold t) σss) ≤ ∫ t in (0 : ℝ)..T, h (σ t) := by
  obtain ⟨hb, ha⟩ := floor_bounds hE hZ hf hσ h'
  obtain ⟨hbold, haold⟩ := dwell_bounds hE (fun _ _ => hZ) hf hf0 (hss.trans hσ) hold
  refine integral_comp_mono hT hh (fun s hs t ht hst => max_le_max (haold hs ht hst) le_rfl) ha
    (fun t ht => ⟨le_max_right _ _, max_le (hbold t ht).2 hσ⟩) hb
    (floor_dominates_clip hE hZ hf hf0 hss hσ h' hold)

/-- **D3 (convergence).** If the dwell never ends and the creep law is strictly increasing in
stress, the stress tends to the primary-load stress `σss`. -/
theorem floor_tendsto {E Zs σss σ₀ : ℝ} {f σ : ℝ → ℝ}
    (hE : 0 < E) (hZs : 0 < Zs) (hf : StrictMono f) (hσ : σss ≤ σ₀)
    (h : ∀ T, IsFloorDwell E Zs f σss σ₀ T σ) :
    Tendsto σ atTop (𝓝 σss) := by
  have hc : 0 < E / Zs := div_pos hE hZs
  have hb := fun T => floor_bounds hE hZs hf.monotone hσ (h T)
  -- the stress gets within any η of the floor at some time
  have hclose : ∀ η > 0, ∃ t₀, 0 ≤ t₀ ∧ σ t₀ < σss + η := by
    intro η hη
    by_contra hcon
    push Not at hcon
    -- otherwise the stress would fall at a rate bounded away from zero for ever
    set δ := f (σss + η) - f σss with hδ
    have hδpos : 0 < δ := by have := hf (by linarith : σss < σss + η); linarith
    set T := (σ₀ - σss) / (E / Zs * δ) + 1 with hT
    have hTpos : 0 < T := by
      have : 0 ≤ (σ₀ - σss) / (E / Zs * δ) := div_nonneg (by linarith) (by positivity)
      linarith
    have hfence : ∀ t ∈ Icc 0 T, σ t ≤ σ₀ - E / Zs * δ * t := by
      refine comparison (v := fun t => σ₀ - E / Zs * δ * t) (v' := fun _ => -(E / Zs * δ))
        (h T).cont (h T).deriv (by fun_prop) ?_ (by simp [(h T).init]) ?_
      · intro t _
        have : HasDerivAt (fun t : ℝ => σ₀ - E / Zs * δ * t) (-(E / Zs * δ)) t := by
          simpa using ((hasDerivAt_id t).const_mul (E / Zs * δ)).const_sub σ₀
        exact this.hasDerivWithinAt
      · intro t ht _
        have h1 : δ ≤ f (σ t) - f σss := by
          have := hf.monotone (hcon t ht.1)
          linarith
        have := mul_le_mul_of_nonneg_left h1 hc.le
        linarith
    have h1 := hfence T ⟨hTpos.le, le_rfl⟩
    have h2 := ((hb T).1 T ⟨hTpos.le, le_rfl⟩).1
    have h3 : E / Zs * δ * T = (σ₀ - σss) + E / Zs * δ := by
      rw [hT]; field_simp
    have : 0 < E / Zs * δ := mul_pos hc hδpos
    linarith
  -- once close, it stays close: the stress never increases and never undershoots
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨t₀, ht₀, hlt⟩ := hclose η hη
  refine ⟨t₀, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := ht₀.trans ht
  have hlow := ((hb t).1 t ⟨ht0, le_rfl⟩).1
  have hanti := (hb t).2 ⟨ht₀, ht⟩ ⟨ht0, le_rfl⟩ ht
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- **D4 (creep strain with primary load).** The creep strain accumulated by time `t` is the
forward creep at the primary-load stress plus the relaxation part:

    ε_c(t) = f(σss)·t + Zs·(σ₀ − σ(t))/E.

Equivalently `Zs = E·(ε_c − f(σss)·t)/(σ₀ − σ)`: the follow-up factor obtained after
subtracting the steady-state creep strain. -/
theorem floor_creepStrain_eq {E Zs σss σ₀ T : ℝ} {f σ : ℝ → ℝ}
    (hE : 0 < E) (hZs : 0 < Zs) (hf : Continuous f) (h : IsFloorDwell E Zs f σss σ₀ T σ) :
    ∀ t ∈ Icc 0 T, creepStrain f σ t = f σss * t + Zs / E * (σ₀ - σ t) := by
  intro t ht
  have hfc : Continuous fun s => f s - f σss := by fun_prop
  have hrel := creepStrain_eq hE hZs hfc h t ht
  unfold creepStrain at hrel ⊢
  have hcont : ContinuousOn σ (Icc 0 t) := h.cont.mono (Icc_subset_Icc_right ht.2)
  have hint : IntervalIntegrable (fun s => f (σ s)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hf.comp_continuousOn hcont
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const] at hrel
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hrel
  linarith

/-- **D5 (stress is monotone in the follow-up factor, with primary load).** -/
theorem floor_stress_mono_Zs {E Z₁ Z₂ σss σ₀ T : ℝ} {f σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hf : Monotone f) (hσ : σss ≤ σ₀)
    (h₁ : IsFloorDwell E Z₁ f σss σ₀ T σ₁) (h₂ : IsFloorDwell E Z₂ f σss σ₀ T σ₂) :
    ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t :=
  dwell_mono (f₁ := fun s => f s - f σss) (f₂ := fun s => f s - f σss) (σeq := σss) hE
    (fun _ _ => hZ₁) (fun _ _ => hZ) (excess_monotone hf σss) (sub_self _) hσ le_rfl
    (fun _ _ => le_rfl) h₁ h₂

/-- **D6 (any stress-monotone rate integrates to more, with primary load).** Take `h = f` for
the creep strain per dwell. -/
theorem floor_integral_mono_Zs {E Z₁ Z₂ σss σ₀ T : ℝ} {f h σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hf : Monotone f) (hσ : σss ≤ σ₀) (hT : 0 ≤ T)
    (hh : MonotoneOn h (Icc σss σ₀))
    (h₁ : IsFloorDwell E Z₁ f σss σ₀ T σ₁) (h₂ : IsFloorDwell E Z₂ f σss σ₀ T σ₂) :
    ∫ t in (0 : ℝ)..T, h (σ₁ t) ≤ ∫ t in (0 : ℝ)..T, h (σ₂ t) := by
  obtain ⟨hb₁, ha₁⟩ := floor_bounds hE hZ₁ hf hσ h₁
  obtain ⟨hb₂, ha₂⟩ := floor_bounds hE (hZ₁.trans_le hZ) hf hσ h₂
  exact integral_comp_mono hT hh ha₁ ha₂ hb₁ hb₂ (floor_stress_mono_Zs hE hZ₁ hZ hf hσ h₁ h₂)

/-- **D7 (damage per dwell is monotone in the follow-up factor, with primary load)**, for any
ductility law whose damage rate `ε̇/ε_f` is non-decreasing in stress on `[σss, σ₀]`. The damage
rate uses the full creep rate `f(σ)`, forward creep included. -/
theorem floor_dwellDamage_mono_Zs {E Z₁ Z₂ σss σ₀ T : ℝ} {f σ₁ σ₂ : ℝ → ℝ} {εf : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hf : Monotone f) (hσ : σss ≤ σ₀) (hT : 0 ≤ T)
    (hg : MonotoneOn (damageRate εf f) (Icc σss σ₀))
    (h₁ : IsFloorDwell E Z₁ f σss σ₀ T σ₁) (h₂ : IsFloorDwell E Z₂ f σss σ₀ T σ₂) :
    dwellDamage εf f σ₁ T ≤ dwellDamage εf f σ₂ T :=
  floor_integral_mono_Zs hE hZ₁ hZ hf hσ hT hg h₁ h₂

/-- **D8 (a higher primary stress or start-of-dwell stress gives a higher stress history).**
So an upper bound on either is conservative for every stress-monotone integral. -/
theorem floor_stress_mono_primary {E Zs σss₁ σss₂ σ₀₁ σ₀₂ T : ℝ} {f σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZs : 0 < Zs) (hf : Monotone f) (hss : σss₁ ≤ σss₂)
    (hσ₁ : σss₁ ≤ σ₀₁) (hσ₀ : σ₀₁ ≤ σ₀₂)
    (h₁ : IsFloorDwell E Zs f σss₁ σ₀₁ T σ₁) (h₂ : IsFloorDwell E Zs f σss₂ σ₀₂ T σ₂) :
    ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t :=
  dwell_mono (f₁ := fun s => f s - f σss₁) (f₂ := fun s => f s - f σss₂) (σeq := σss₁) hE
    (fun _ _ => hZs) (fun _ _ => le_rfl) (excess_monotone hf σss₁) (sub_self _) hσ₁ hσ₀
    (fun _ _ => sub_le_sub_left (hf hss) _) h₁ h₂

/-- **D4a (two definitions of the follow-up factor).** Defined on the whole creep strain, the
follow-up factor of a dwell with primary load is `E·ε_c/(σ₀ − σ)`. It exceeds `Zs`, which is
defined after subtracting the creep strain at the primary-load stress, by
`E·f(σss)·t/(σ₀ − σ)`. -/
theorem follow_up_factor_convert {E Zs σss σ₀ T : ℝ} {f σ : ℝ → ℝ}
    (hE : 0 < E) (hZs : 0 < Zs) (hf : Continuous f) (h : IsFloorDwell E Zs f σss σ₀ T σ) :
    ∀ t ∈ Icc 0 T, σ t < σ₀ →
      E * creepStrain f σ t / (σ₀ - σ t) = Zs + E * (f σss * t) / (σ₀ - σ t) := by
  intro t ht hlt
  have hne : σ₀ - σ t ≠ 0 := by
    intro h0
    linarith
  rw [floor_creepStrain_eq hE hZs hf h t ht]
  field_simp
  ring

end Part1
