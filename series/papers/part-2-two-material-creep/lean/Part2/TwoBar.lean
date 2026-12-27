module

public import Part1

/-!
# Two bars of different materials that share one strain

Two bars are joined at their ends, so they always have the same total strain, and together
they carry a fixed load. Each bar has its own Young's modulus and its own creep law. This is
the simplest structure in which stress moves from one material to another as they creep: a
carburised surface layer on its substrate, a weld beside its parent metal.

The file defines the structure by its physics (`IsTwoBar`: equilibrium, compatibility, a
creep law in each bar) and proves what follows for *any* start of the dwell, whether the
start came from elastic loading, from plastic loading or from a mismatch strain.

| Part | Content |
|---|---|
| R | reduction to one relaxation equation; the follow-up factor |
| S | which way each stress moves, bounds on creep strain and on damage |
| N | Norton creep in both bars: steady state, the matching condition, displacement control |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part2

open Part1

/-! ## The structure -/

/-- `IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂` : two bars in parallel during a dwell of
length `T`. Bar `i` has Young's modulus `Eᵢ`, creep law `fᵢ` (creep strain rate as a function
of stress) and a share `φᵢ` of the total cross-section. `σᵢ` is its stress and `cᵢ` the creep
strain it has accumulated in the dwell.

* `equil` : the bars carry the mean stress `P` between them, `φ₁·σ₁ + φ₂·σ₂ = P`.
* `compat` : the bars have the same total strain. `m` is the *mismatch strain*: the amount by
  which the stress-free length of bar 2 exceeds that of bar 1 at the start of the dwell,
  as a strain. It is zero after purely elastic loading; plastic strain on loading, a
  difference in thermal expansion or a residual stress all enter through `m`.
* `creepᵢ` : each bar creeps at the rate its own law gives at its own stress.

The theorems assume `E₁, E₂, φ₁, φ₂ > 0`. Nothing forces `φ₁ + φ₂ = 1`. -/
structure IsTwoBar (E₁ E₂ φ₁ φ₂ : ℝ) (f₁ f₂ : ℝ → ℝ) (P m T : ℝ) (σ₁ σ₂ c₁ c₂ : ℝ → ℝ) :
    Prop where
  equil : ∀ t ∈ Icc 0 T, φ₁ * σ₁ t + φ₂ * σ₂ t = P
  compat : ∀ t ∈ Icc 0 T, σ₁ t / E₁ + c₁ t = σ₂ t / E₂ + c₂ t + m
  init₁ : c₁ 0 = 0
  init₂ : c₂ 0 = 0
  cont₁ : ContinuousOn c₁ (Icc 0 T)
  cont₂ : ContinuousOn c₂ (Icc 0 T)
  creep₁ : ∀ t ∈ Ico 0 T, HasDerivWithinAt c₁ (f₁ (σ₁ t)) (Ici t) t
  creep₂ : ∀ t ∈ Ico 0 T, HasDerivWithinAt c₂ (f₂ (σ₂ t)) (Ici t) t

/-- **Elastic follow-up factor seen by bar 2**: `Z = 1 + φ₂·E₂ / (φ₁·E₁)`. It is the classical
value for a creeping bar in parallel with an elastic one. Here bar 1 creeps too, and the
factor still governs (statement `R2`). -/
noncomputable def followUp (E₁ E₂ φ₁ φ₂ : ℝ) : ℝ :=
  1 + φ₂ * E₂ / (φ₁ * E₁)

/-- Stress in bar 1 when the stress in bar 2 is `s`, from equilibrium. -/
noncomputable def partnerStress (φ₁ φ₂ P s : ℝ) : ℝ :=
  (P - φ₂ * s) / φ₁

/-- **Redistribution law**: the creep rate of bar 2 less that of bar 1, as a function of the
stress `s` in bar 2 alone. It is zero exactly at a steady-state stress. -/
noncomputable def redistLaw (φ₁ φ₂ : ℝ) (f₁ f₂ : ℝ → ℝ) (P s : ℝ) : ℝ :=
  f₂ s - f₁ (partnerStress φ₁ φ₂ P s)

/-- **Stress in bar 2 at the start of the dwell**, from the load and the mismatch strain. -/
noncomputable def startStress (E₁ E₂ φ₁ φ₂ P m : ℝ) : ℝ :=
  E₂ / followUp E₁ E₂ φ₁ φ₂ * (P / (φ₁ * E₁) - m)

/-- **Steady-state stress of bar 2 for Norton creep with a common exponent**:
`P / (φ₁·(A₂/A₁)^(1/n) + φ₂)`. -/
noncomputable def nortonSteady (φ₁ φ₂ A₁ A₂ n P : ℝ) : ℝ :=
  P / (φ₁ * (A₂ / A₁) ^ (1 / n) + φ₂)

/-! ## Part R — reduction to one relaxation equation -/

theorem followUp_pos {E₁ E₂ φ₁ φ₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁)
    (hφ₂ : 0 < φ₂) : 0 < followUp E₁ E₂ φ₁ φ₂ := by
  unfold followUp; positivity

/-- The stress in bar 1 is fixed by the stress in bar 2. -/
theorem IsTwoBar.stress₁ {E₁ E₂ φ₁ φ₂ P m T : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hφ₁ : 0 < φ₁) (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    ∀ t ∈ Icc 0 T, σ₁ t = partnerStress φ₁ φ₂ P (σ₂ t) := by
  intro t ht
  have := h.equil t ht
  unfold partnerStress
  field_simp
  linarith

/-- **R1 (stress from creep strains).** The stress in bar 2 is its start value less `E₂/Z`
times the creep strain by which bar 2 has got ahead of bar 1:

    σ₂(t) = σ₂(0) − (E₂/Z)·(c₂(t) − c₁(t)),      Z = 1 + φ₂E₂/(φ₁E₁).

Read the other way round: the difference in creep strain between the bars is the elastic
follow-up strain `Z·(σ₂(0) − σ₂(t))/E₂` of the stress change, exactly, at every instant. -/
theorem twoBar_stress_eq {E₁ E₂ φ₁ φ₂ P m T : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    ∀ t ∈ Icc 0 T, σ₂ t =
      startStress E₁ E₂ φ₁ φ₂ P m - E₂ / followUp E₁ E₂ φ₁ φ₂ * (c₂ t - c₁ t) := by
  intro t ht
  have h1 := h.stress₁ hφ₁ t ht
  have h2 := h.compat t ht
  rw [h1] at h2
  unfold partnerStress at h2
  unfold startStress followUp
  field_simp at h2 ⊢
  linarith

/-- **R2 (one relaxation equation).** The stress in bar 2 is the stress history of a dwell in
the sense of the single-point model: modulus `E₂`, constant follow-up factor
`Z = 1 + φ₂E₂/(φ₁E₁)`, and the redistribution law in place of the creep law,

    dσ₂/dt = −(E₂/Z)·[ f₂(σ₂) − f₁((P − φ₂σ₂)/φ₁) ].

Every theorem about `IsDwell` therefore applies to it. -/
theorem twoBar_isDwell {E₁ E₂ φ₁ φ₂ P m T : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hT : 0 ≤ T)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    IsDwell E₂ (fun _ => followUp E₁ E₂ φ₁ φ₂) (redistLaw φ₁ φ₂ f₁ f₂ P)
      (startStress E₁ E₂ φ₁ φ₂ P m) T σ₂ := by
  have heq := twoBar_stress_eq hE₁ hE₂ hφ₁ hφ₂ h
  set s₀ := startStress E₁ E₂ φ₁ φ₂ P m
  set Z := followUp E₁ E₂ φ₁ φ₂
  refine ⟨?_, ?_, ?_⟩
  · have := heq 0 ⟨le_rfl, hT⟩
    rw [this, h.init₁, h.init₂]; ring
  · have hg : ContinuousOn (fun t => s₀ - E₂ / Z * (c₂ t - c₁ t)) (Icc 0 T) :=
      continuousOn_const.sub (continuousOn_const.mul (h.cont₂.sub h.cont₁))
    exact hg.congr heq
  · intro t ht
    have hg : HasDerivWithinAt (fun t => s₀ - E₂ / Z * (c₂ t - c₁ t))
        (-(E₂ / Z) * redistLaw φ₁ φ₂ f₁ f₂ P (σ₂ t)) (Ici t) t := by
      have h1 := ((h.creep₂ t ht).sub (h.creep₁ t ht)).const_mul (E₂ / Z)
      have h2 := h1.const_sub s₀
      have hσ₁ := h.stress₁ hφ₁ t (Ico_subset_Icc_self ht)
      convert h2 using 1
      unfold redistLaw
      rw [hσ₁]; ring
    refine hg.congr_of_eventuallyEq ?_ (heq t (Ico_subset_Icc_self ht))
    have hmem : Ico t T ∈ 𝓝[Ici t] t := Ico_mem_nhdsGE ht.2
    filter_upwards [hmem] with r hr
    exact heq r ⟨ht.1.trans hr.1, hr.2.le⟩

/-- The redistribution law is non-decreasing in the stress of bar 2 when both creep laws are
non-decreasing: raising the stress in bar 2 speeds bar 2 up and, by equilibrium, slows bar 1
down. -/
theorem redistLaw_monotone {φ₁ φ₂ P : ℝ} {f₁ f₂ : ℝ → ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) : Monotone (redistLaw φ₁ φ₂ f₁ f₂ P) := by
  intro a b hab
  unfold redistLaw
  have h1 : partnerStress φ₁ φ₂ P b ≤ partnerStress φ₁ φ₂ P a := by
    unfold partnerStress
    gcongr
  have := hf₁ h1
  have := hf₂ hab
  linarith

/-! ## Part S — which way the stresses move, and bounds on creep strain and damage -/

/-- **S1 (no overshoot).** Let `s*` be a steady-state stress of bar 2 (both bars creep at the
same rate there). If bar 2 starts the dwell at or above `s*`, its stress never increases and
never drops below `s*`; the stress in bar 1 never decreases and never exceeds its own
steady-state value. -/
theorem twoBar_bounds {E₁ E₂ φ₁ φ₂ P m T sstar : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hT : 0 ≤ T)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : sstar ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    (∀ t ∈ Icc 0 T, sstar ≤ σ₂ t ∧ σ₂ t ≤ startStress E₁ E₂ φ₁ φ₂ P m) ∧
      AntitoneOn σ₂ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, σ₁ t ≤ partnerStress φ₁ φ₂ P sstar) ∧ MonotoneOn σ₁ (Icc 0 T) := by
  obtain ⟨hb, ha⟩ := dwell_bounds_of_eq hE₂ (fun _ _ => followUp_pos hE₁ hE₂ hφ₁ hφ₂)
    (redistLaw_monotone hφ₁ hφ₂ hf₁ hf₂) hss hstart (twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT h)
  have hpart : ∀ a b : ℝ, a ≤ b → partnerStress φ₁ φ₂ P b ≤ partnerStress φ₁ φ₂ P a := by
    intro a b hab
    unfold partnerStress
    gcongr
  refine ⟨hb, ha, fun t ht => ?_, fun s hs t ht hst => ?_⟩
  · rw [h.stress₁ hφ₁ t ht]
    exact hpart _ _ (hb t ht).1
  · rw [h.stress₁ hφ₁ s hs, h.stress₁ hφ₁ t ht]
    exact hpart _ _ (ha hs ht hst)

/-- **S2 (creep strain stays within one elastic follow-up strain of the steady-state line).**
Let bar 2 start at or above its steady-state stress `s*`, and let `ε̇* = f₂(s*)` be the
steady-state creep rate (the same in both bars). Then at every instant of the dwell

    ε̇*·t ≤ c₂(t) ≤ ε̇*·t + Z·(σ₂(0) − σ₂(t))/E₂,
    ε̇*·t − Z·(σ₂(0) − σ₂(t))/E₂ ≤ c₁(t) ≤ ε̇*·t.

The bar that sheds stress creeps more than the steady-state calculation says, the bar that
picks stress up creeps less, and neither by more than the elastic follow-up strain of the
stress change so far, which is itself at most `Z·(σ₂(0) − s*)/E₂`. No statement about how far
the redistribution has gone is needed. -/
theorem twoBar_creepStrain_bounds {E₁ E₂ φ₁ φ₂ P m T sstar : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : sstar ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    ∀ t ∈ Icc 0 T,
      f₂ sstar * t ≤ c₂ t ∧
      c₂ t ≤ f₂ sstar * t +
        followUp E₁ E₂ φ₁ φ₂ / E₂ * (startStress E₁ E₂ φ₁ φ₂ P m - σ₂ t) ∧
      f₂ sstar * t -
        followUp E₁ E₂ φ₁ φ₂ / E₂ * (startStress E₁ E₂ φ₁ φ₂ P m - σ₂ t) ≤ c₁ t ∧
      c₁ t ≤ f₂ sstar * t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨hb, -, hb₁, -⟩ := twoBar_bounds hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ hss hstart h
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  have hrate : f₁ (partnerStress φ₁ φ₂ P sstar) = f₂ sstar := by
    unfold redistLaw at hss; linarith
  have hline : ∀ r : ℝ, HasDerivWithinAt (fun r : ℝ => f₂ sstar * r) (f₂ sstar) (Ici r) r :=
    fun r => by simpa using ((hasDerivAt_id r).const_mul (f₂ sstar)).hasDerivWithinAt
  have hlinec : ContinuousOn (fun r : ℝ => f₂ sstar * r) (Icc 0 T) := by fun_prop
  -- bar 2 creeps at least as fast as the steady state, bar 1 at most as fast
  have h2 : f₂ sstar * t ≤ c₂ t :=
    comparison hlinec (fun r _ => hline r) h.cont₂ h.creep₂ (by simp [h.init₂])
      (fun r hr _ => hf₂ (hb r (Ico_subset_Icc_self hr)).1) t ht
  have h1 : c₁ t ≤ f₂ sstar * t :=
    comparison h.cont₁ h.creep₁ hlinec (fun r _ => hline r) (by simp [h.init₁])
      (fun r hr _ => hrate ▸ hf₁ (hb₁ r (Ico_subset_Icc_self hr))) t ht
  -- the difference of the creep strains is the follow-up strain of the stress change (R1)
  have hdiff : c₂ t - c₁ t =
      followUp E₁ E₂ φ₁ φ₂ / E₂ * (startStress E₁ E₂ φ₁ φ₂ P m - σ₂ t) := by
    rw [twoBar_stress_eq hE₁ hE₂ hφ₁ hφ₂ h t ht]
    field_simp
    ring
  refine ⟨h2, ?_, ?_, h1⟩ <;> linarith

/-- **S3 (the single-point relaxation equation with primary load is an upper bound).** Let
`σR` solve the relaxation equation of the single-point model with primary load,

    dσR/dt = −(E₂/Z)·( f₂(σR) − f₂(s*) ),      σR(0) = σ₂(0),

with the elastic follow-up factor `Z = 1 + φ₂E₂/(φ₁E₁)` and with the steady-state stress `s*`
of bar 2 in the place of the primary-load stress. Then `σ₂ ≤ σR` throughout the dwell,
whatever the creep law of bar 1: creep of the partner only makes bar 2 shed its excess
stress sooner. -/
theorem twoBar_le_floorDwell {E₁ E₂ φ₁ φ₂ P m T sstar : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ σR : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hT : 0 ≤ T)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : sstar ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂)
    (hR : IsFloorDwell E₂ (followUp E₁ E₂ φ₁ φ₂) f₂ sstar (startStress E₁ E₂ φ₁ φ₂ P m) T σR) :
    ∀ t ∈ Icc 0 T, σ₂ t ≤ σR t := by
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  have hRb := (floor_bounds hE₂ hZ hf₂ hstart hR).1
  have hrate : f₁ (partnerStress φ₁ φ₂ P sstar) = f₂ sstar := by
    unfold redistLaw at hss; linarith
  refine dwell_mono hE₂ (fun _ _ => hZ) (fun _ _ => le_rfl)
    (redistLaw_monotone hφ₁ hφ₂ hf₁ hf₂) hss hstart le_rfl ?_
    (twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT h) hR
  intro t ht
  have h1 : partnerStress φ₁ φ₂ P (σR t) ≤ partnerStress φ₁ φ₂ P sstar := by
    unfold partnerStress
    have := (hRb t (Ico_subset_Icc_self ht)).1
    gcongr
  have := hf₁ h1
  unfold redistLaw
  linarith

/-- **S4 (damage and every other stress-monotone integral).** Let `g` be non-decreasing in
stress between `s*` and the start stress (a damage rate, a creep rate). With bar 2 starting
at or above its steady-state stress `s*`,

    g(s*)·T ≤ ∫₀ᵀ g(σ₂) dt ≤ ∫₀ᵀ g(σR) dt,

where `σR` is the single-point history of `S3`. The left side is what a steady-state
calculation gives: it under-estimates the bar that sheds stress. -/
theorem twoBar_integral_bounds {E₁ E₂ φ₁ φ₂ P m T sstar : ℝ}
    {f₁ f₂ g σ₁ σ₂ c₁ c₂ σR : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hT : 0 ≤ T)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : sstar ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (hg : MonotoneOn g (Icc sstar (startStress E₁ E₂ φ₁ φ₂ P m)))
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂)
    (hR : IsFloorDwell E₂ (followUp E₁ E₂ φ₁ φ₂) f₂ sstar (startStress E₁ E₂ φ₁ φ₂ P m) T σR) :
    g sstar * T ≤ ∫ t in (0 : ℝ)..T, g (σ₂ t) ∧
      ∫ t in (0 : ℝ)..T, g (σ₂ t) ≤ ∫ t in (0 : ℝ)..T, g (σR t) := by
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  obtain ⟨hb, ha, -, -⟩ := twoBar_bounds hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ hss hstart h
  obtain ⟨hRb, hRa⟩ := floor_bounds hE₂ hZ hf₂ hstart hR
  constructor
  · have hconst : AntitoneOn (fun _ : ℝ => sstar) (Icc 0 T) := fun _ _ _ _ _ => le_rfl
    have := integral_comp_mono (σ₁ := fun _ => sstar) hT hg hconst ha
      (fun _ _ => ⟨le_rfl, hstart⟩) hb (fun t ht => (hb t ht).1)
    simpa [mul_comm] using this
  · exact integral_comp_mono hT hg ha hRa hb hRb
      (twoBar_le_floorDwell hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ hss hstart h hR)

/-- **The creep strain is the integral of the creep rate**, for a non-decreasing law `f`, a
continuous stress and a continuous creep strain `c` that starts at zero. -/
theorem creep_eq_integral {f σ c : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : Monotone f)
    (hσ : ContinuousOn σ (Icc 0 T)) (h0 : c 0 = 0) (hc : ContinuousOn c (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt c (f (σ t)) (Ici t) t) :
    c T = ∫ t in (0 : ℝ)..T, f (σ t) := by
  have hi : IntervalIntegrable (fun t => f (σ t)) MeasureTheory.volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    obtain ⟨a, ha⟩ := (isCompact_Icc.image_of_continuousOn hσ).bddBelow
    obtain ⟨b, hb⟩ := (isCompact_Icc.image_of_continuousOn hσ).bddAbove
    refine MeasureTheory.IntegrableOn.of_bound (by simp) (hf.measurable.comp_aemeasurable
      (hσ.aemeasurable measurableSet_Icc)).aestronglyMeasurable (max |f a| |f b|) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    exact abs_le_max_abs_abs (hf (ha ⟨t, ht, rfl⟩)) (hf (hb ⟨t, ht, rfl⟩))
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (by rwa [uIcc_of_le hT])
    (fun t ht => ?_) hi, h0, sub_zero]
  rw [min_eq_left hT, max_eq_right hT] at ht
  exact (hd t ⟨ht.1.le, ht.2⟩).Ioi_of_Ici

/-- **S10 (creep strain from the stress history).** In a two-bar structure with creep laws that are
non-decreasing in stress, the creep strain of each bar at the end of the dwell is the integral of
its creep rate. With this the integral bounds of `S4` and `S9` hold for the creep strain. -/
theorem twoBar_creep_eq_integral {E₁ E₂ φ₁ φ₂ P m T : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hT : 0 ≤ T)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    c₁ T = ∫ t in (0 : ℝ)..T, f₁ (σ₁ t) ∧ c₂ T = ∫ t in (0 : ℝ)..T, f₂ (σ₂ t) := by
  have h₂ := (twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT h).cont
  have h₁ : ContinuousOn σ₁ (Icc 0 T) :=
    ((continuousOn_const.sub (continuousOn_const.mul h₂)).div_const φ₁).congr (h.stress₁ hφ₁)
  exact ⟨creep_eq_integral hT hf₁ h₁ h.init₁ h.cont₁ h.creep₁,
    creep_eq_integral hT hf₂ h₂ h.init₂ h.cont₂ h.creep₂⟩

/-- **S4a (creep strain of the bar that sheds stress).** Under the conditions of `S3` the creep
strain of bar 2 lies between that of the steady state and that of the single point:

    f₂(s*)·T ≤ c₂(T) ≤ ∫₀ᵀ f₂(σR) dt. -/
theorem twoBar_creep_le_floorDwell {E₁ E₂ φ₁ φ₂ P m T sstar : ℝ}
    {f₁ f₂ σ₁ σ₂ c₁ c₂ σR : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hT : 0 ≤ T)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : sstar ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂)
    (hR : IsFloorDwell E₂ (followUp E₁ E₂ φ₁ φ₂) f₂ sstar (startStress E₁ E₂ φ₁ φ₂ P m) T σR) :
    f₂ sstar * T ≤ c₂ T ∧ c₂ T ≤ ∫ t in (0 : ℝ)..T, f₂ (σR t) := by
  rw [(twoBar_creep_eq_integral hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ h).2]
  exact twoBar_integral_bounds hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ hss hstart (hf₂.monotoneOn _) h hR

/-- **S5 (a faster-creeping partner in tension raises the stress in bar 2).** Two two-bar
structures differ only in the creep law of bar 1. Bar 1 of the first structure is in tension
during the dwell, and the second partner creeps at least as fast at every tensile stress. Then bar 2
carries at least as much stress in the second structure at every instant.

This is how a creep-resistant layer picks up stress from a substrate that creeps faster. Nothing is
asked of the laws at compressive stress. `S5a` says when bar 1 stays in tension, and `S5b` is the
case of a partner in compression, where the order is the opposite one. -/
theorem twoBar_stress_mono_partner {E₁ E₂ φ₁ φ₂ P m T : ℝ}
    {f₁ g₁ f₂ σ₁ σ₂ c₁ c₂ τ₁ τ₂ d₁ d₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hT : 0 ≤ T)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) (hle : ∀ s, 0 ≤ s → f₁ s ≤ g₁ s)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) (htens : ∀ t ∈ Icc 0 T, 0 ≤ σ₁ t)
    (h' : IsTwoBar E₁ E₂ φ₁ φ₂ g₁ f₂ P m T τ₁ τ₂ d₁ d₂) :
    ∀ t ∈ Icc 0 T, σ₂ t ≤ τ₂ t := by
  have hd := twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT h
  have hd' := twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT h'
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  refine comparison hd.cont hd.deriv hd'.cont hd'.deriv (by rw [hd.init, hd'.init]) ?_
  intro t ht hlt
  have h1 := redistLaw_monotone (P := P) hφ₁ hφ₂ hf₁ hf₂ hlt.le
  have hpos : 0 ≤ partnerStress φ₁ φ₂ P (τ₂ t) := by
    have h3 := htens t (Ico_subset_Icc_self ht)
    rw [h.stress₁ hφ₁ t (Ico_subset_Icc_self ht)] at h3
    refine h3.trans ?_
    unfold partnerStress
    gcongr
  have h2 : redistLaw φ₁ φ₂ g₁ f₂ P (τ₂ t) ≤ redistLaw φ₁ φ₂ f₁ f₂ P (τ₂ t) := by
    unfold redistLaw
    linarith [hle _ hpos]
  have hc : 0 ≤ E₂ / followUp E₁ E₂ φ₁ φ₂ := (div_pos hE₂ hZ).le
  have := mul_le_mul_of_nonneg_left (h2.trans h1) hc
  linarith

/-- **S6 (convergence).** Let bar 2 start at or above a steady-state stress, let its creep law be
strictly increasing and that of bar 1 non-decreasing. If the dwell never ends, the stress in bar 2
tends to the steady-state stress. -/
theorem twoBar_tendsto {E₁ E₂ φ₁ φ₂ P m sstar : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hf₁ : Monotone f₁) (hf₂ : StrictMono f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : sstar ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : ∀ T, IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    Tendsto σ₂ atTop (𝓝 sstar) := by
  have hF : StrictMono (redistLaw φ₁ φ₂ f₁ f₂ P) := by
    intro a b hab
    unfold redistLaw
    have h1 : partnerStress φ₁ φ₂ P b ≤ partnerStress φ₁ φ₂ P a := by
      unfold partnerStress
      gcongr
    have := hf₁ h1
    have := hf₂ hab
    linarith
  refine floor_tendsto hE₂ (followUp_pos hE₁ hE₂ hφ₁ hφ₂) hF hstart fun T => ?_
  rcases le_or_gt 0 T with hT | hT
  · have hd := twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT (h T)
    exact ⟨hd.init, hd.cont, fun t ht => by simpa [hss] using hd.deriv t ht⟩
  · have hd := twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ le_rfl (h 0)
    refine ⟨hd.init, ?_, fun t ht => absurd (ht.1.trans_lt ht.2) (not_lt.mpr hT.le)⟩
    rw [Icc_eq_empty (not_le.mpr hT)]
    exact continuousOn_empty _

/-- **S7 (the labels can be swapped).** Exchanging the two bars gives a two-bar structure
again, with the sign of the mismatch strain reversed. Parts R and S are stated for bar 2
starting at or above its steady-state stress; when it starts below, bar 1 starts above its
own, and the same statements apply with the labels exchanged. -/
theorem IsTwoBar.symm {E₁ E₂ φ₁ φ₂ P m T : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    IsTwoBar E₂ E₁ φ₂ φ₁ f₂ f₁ P (-m) T σ₂ σ₁ c₂ c₁ :=
  ⟨fun t ht => by linarith [h.equil t ht], fun t ht => by linarith [h.compat t ht],
    h.init₂, h.init₁, h.cont₂, h.cont₁, h.creep₂, h.creep₁⟩

/-! ## Part N — Norton creep with the same exponent in both bars -/

/-- `((A₂/A₁)^(1/n))^n = A₂/A₁`. -/
theorem ratio_rpow_cancel {A₁ A₂ n : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hn : 0 < n) :
    ((A₂ / A₁) ^ (1 / n)) ^ n = A₂ / A₁ := by
  rw [← Real.rpow_mul (div_pos hA₂ hA₁).le, one_div_mul_cancel hn.ne', Real.rpow_one]

/-- **N1 (steady state).** For Norton creep with coefficients `A₁`, `A₂` and a common exponent
`n`, under a tensile load, both bars creep at the same rate when the stress in bar 2 is

    s* = P / (φ₁·(A₂/A₁)^(1/n) + φ₂).

This is the classical steady-state solution of the two-bar structure. -/
theorem nortonSteady_isSteady {φ₁ φ₂ A₁ A₂ n P : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hn : 0 < n) (hP : 0 ≤ P) :
    redistLaw φ₁ φ₂ (norton A₁ n) (norton A₂ n) P (nortonSteady φ₁ φ₂ A₁ A₂ n P) = 0 := by
  set r := (A₂ / A₁) ^ (1 / n) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos (div_pos hA₂ hA₁) _
  have hD : 0 < φ₁ * r + φ₂ := by positivity
  have hs : 0 ≤ P / (φ₁ * r + φ₂) := div_nonneg hP hD.le
  have hpart : partnerStress φ₁ φ₂ P (P / (φ₁ * r + φ₂)) = P / (φ₁ * r + φ₂) * r := by
    unfold partnerStress
    field_simp
    ring
  unfold redistLaw nortonSteady
  rw [← hr, hpart, norton_of_nonneg hs, norton_of_nonneg (mul_nonneg hs hrpos.le),
    Real.mul_rpow hs hrpos.le, hr, ratio_rpow_cancel hA₁ hA₂ hn]
  field_simp
  ring

/-- **N2 (steady-state stress of the partner).** At the steady state of `N1` the stress in
bar 1 is `P / (φ₁ + φ₂·(A₁/A₂)^(1/n))`. -/
theorem nortonSteady_partner {φ₁ φ₂ A₁ A₂ n P : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    partnerStress φ₁ φ₂ P (nortonSteady φ₁ φ₂ A₁ A₂ n P) =
      P / (φ₁ + φ₂ * (A₁ / A₂) ^ (1 / n)) := by
  have hr : 0 < (A₂ / A₁) ^ (1 / n) := Real.rpow_pos_of_pos (div_pos hA₂ hA₁) _
  have hinv : (A₁ / A₂) ^ (1 / n) = ((A₂ / A₁) ^ (1 / n))⁻¹ := by
    rw [← Real.inv_rpow (div_pos hA₂ hA₁).le, inv_div]
  unfold partnerStress nortonSteady
  rw [hinv]
  field_simp
  ring

/-- **N3 (the matching condition).** After elastic loading (no mismatch strain) under a
tensile load, bar 2 starts the dwell at or above its steady-state stress exactly when

    (A₁/A₂)^(1/n) ≤ E₂/E₁.

With equality the elastic stresses are the steady-state stresses (`N3a`). A layer that is stiffer
but creeps more slowly sheds stress if its stiffness ratio exceeds this power of the creep-rate
ratio, and picks stress up otherwise. -/
theorem elastic_start_ge_steady_iff {E₁ E₂ φ₁ φ₂ A₁ A₂ n P : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hP : 0 < P) :
    nortonSteady φ₁ φ₂ A₁ A₂ n P ≤ startStress E₁ E₂ φ₁ φ₂ P 0 ↔
      (A₁ / A₂) ^ (1 / n) ≤ E₂ / E₁ := by
  have hr : 0 < (A₂ / A₁) ^ (1 / n) := Real.rpow_pos_of_pos (div_pos hA₂ hA₁) _
  have hinv : (A₁ / A₂) ^ (1 / n) = ((A₂ / A₁) ^ (1 / n))⁻¹ := by
    rw [← Real.inv_rpow (div_pos hA₂ hA₁).le, inv_div]
  have hstart : startStress E₁ E₂ φ₁ φ₂ P 0 = P / (φ₁ * (E₁ / E₂) + φ₂) := by
    unfold startStress followUp
    rw [sub_zero]
    field_simp
  rw [hstart, hinv]
  unfold nortonSteady
  set r := (A₂ / A₁) ^ (1 / n)
  rw [div_le_div_iff_of_pos_left hP (by positivity) (by positivity),
    inv_le_comm₀ hr (by positivity), inv_div]
  constructor
  · intro h
    have := (mul_le_mul_iff_right₀ hφ₁).mp (by linarith : φ₁ * (E₁ / E₂) ≤ φ₁ * r)
    exact this
  · intro h
    have := mul_le_mul_of_nonneg_left h hφ₁.le
    linarith

/-- **N3a (with matching ratios nothing redistributes).** Let `(A₁/A₂)^(1/n) = E₂/E₁`, equality in
`N3`. After elastic loading under a tensile load the stresses are those of the steady state at
every instant of the dwell. -/
theorem twoBar_norton_matched {E₁ E₂ φ₁ φ₂ A₁ A₂ n P T : ℝ} {σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hn : 0 < n) (hP : 0 < P)
    (hmatch : (A₁ / A₂) ^ (1 / n) = E₂ / E₁)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ (norton A₁ n) (norton A₂ n) P 0 T σ₁ σ₂ c₁ c₂) :
    ∀ t ∈ Icc 0 T, σ₁ t = partnerStress φ₁ φ₂ P (nortonSteady φ₁ φ₂ A₁ A₂ n P) ∧
      σ₂ t = nortonSteady φ₁ φ₂ A₁ A₂ n P := by
  intro t ht
  have hr : (A₂ / A₁) ^ (1 / n) = E₁ / E₂ := by
    rw [← inv_div, Real.inv_rpow (div_pos hA₁ hA₂).le, hmatch, inv_div]
  have hstart : startStress E₁ E₂ φ₁ φ₂ P 0 = nortonSteady φ₁ φ₂ A₁ A₂ n P := by
    unfold startStress followUp nortonSteady
    rw [hr, sub_zero]
    field_simp
  have hb := (twoBar_bounds hE₁ hE₂ hφ₁ hφ₂ (ht.1.trans ht.2) (norton_properties hA₁.le hn).1
    (norton_properties hA₂.le hn).1 (nortonSteady_isSteady hφ₁ hφ₂ hA₁ hA₂ hn hP.le) hstart.ge
    h).1 t ht
  rw [hstart] at hb
  have h₂ : σ₂ t = nortonSteady φ₁ φ₂ A₁ A₂ n P := le_antisymm hb.2 hb.1
  exact ⟨by rw [h.stress₁ hφ₁ t ht, h₂], h₂⟩

/-- The redistribution law under displacement control (no load) with a common Norton exponent
is itself a Norton law, with coefficient `A₂ + A₁·(φ₂/φ₁)ⁿ`. -/
theorem redistLaw_norton_zero_load {φ₁ φ₂ A₁ A₂ n : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hn : 0 < n) :
    redistLaw φ₁ φ₂ (norton A₁ n) (norton A₂ n) 0 = norton (A₂ + A₁ * (φ₂ / φ₁) ^ n) n := by
  funext s
  have hρ : 0 < φ₂ / φ₁ := div_pos hφ₂ hφ₁
  have hpart : partnerStress φ₁ φ₂ 0 s = -(φ₂ / φ₁ * s) := by
    unfold partnerStress; field_simp; ring
  unfold redistLaw
  rw [hpart]
  rcases le_or_gt 0 s with hs | hs
  · rcases hs.eq_or_lt with rfl | hs'
    · simp [norton, Real.zero_rpow hn.ne']
    · have hneg : ¬ (0 ≤ -(φ₂ / φ₁ * s)) := by
        have := mul_pos hρ hs'; linarith
      rw [norton_of_nonneg hs, norton_of_nonneg hs]
      unfold norton
      simp only [hneg, ↓reduceIte, neg_neg]
      rw [Real.mul_rpow hρ.le hs]
      ring
  · have hpos : 0 ≤ -(φ₂ / φ₁ * s) := by
      have := mul_neg_of_pos_of_neg hρ hs; linarith
    have hns : ¬ (0 ≤ s) := not_le.mpr hs
    rw [norton_of_nonneg hpos]
    unfold norton
    simp only [hns, ↓reduceIte]
    rw [show -(φ₂ / φ₁ * s) = φ₂ / φ₁ * -s by ring, Real.mul_rpow hρ.le (by linarith)]
    ring

/-- **N4 (displacement control: closed form).** With no load (the stresses come from a
mismatch strain alone), a common Norton exponent `n > 1` and bar 2 starting in tension, the
stress in bar 2 is the closed-form relaxation of the single-point model with follow-up factor
`Z = 1 + φ₂E₂/(φ₁E₁)` and the creep coefficient `A₂ + A₁·(φ₂/φ₁)ⁿ`. -/
theorem twoBar_zero_load_eq_nortonRelax {E₁ E₂ φ₁ φ₂ A₁ A₂ n m T : ℝ}
    {σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hA₁ : 0 ≤ A₁) (hA₂ : 0 < A₂)
    (hn : 1 < n) (hstart : 0 < startStress E₁ E₂ φ₁ φ₂ 0 m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ (norton A₁ n) (norton A₂ n) 0 m T σ₁ σ₂ c₁ c₂) :
    EqOn σ₂ (nortonRelax E₂ (A₂ + A₁ * (φ₂ / φ₁) ^ n) n (followUp E₁ E₂ φ₁ φ₂)
      (startStress E₁ E₂ φ₁ φ₂ 0 m)) (Icc 0 T) := by
  rcases le_or_gt 0 T with hT | hT
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.mpr hT)
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  have hAe : 0 < A₂ + A₁ * (φ₂ / φ₁) ^ n := by
    have : 0 ≤ A₁ * (φ₂ / φ₁) ^ n :=
      mul_nonneg hA₁ (Real.rpow_nonneg (div_pos hφ₂ hφ₁).le _)
    linarith
  have hd := twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT h
  rw [redistLaw_norton_zero_load hφ₁ hφ₂ (by linarith)] at hd
  exact dwell_unique hE₂ (fun _ _ => hZ) (norton_properties hAe.le (by linarith)).1 hd
    (nortonRelax_isDwell hE₂ hAe hn hZ hstart)

/-- **N5 (displacement control: damage in bar 2).** Under the conditions of `N4`, with the
stress-modified ductility `ε_f = C·ε̇^n₁·σ^(−m₁)` in bar 2, the creep damage of bar 2 over the
dwell is the single-point damage for the creep coefficient `A_eff = A₂ + A₁·(φ₂/φ₁)ⁿ`,
multiplied by `(A₂/A_eff)^(1−n₁)`:

    d₂ = (A₂/A_eff)^(1−n₁) · nortonSmdeDamage(E₂, A_eff, n, Z, σ₂(0), T, C, n₁, m₁).

The single-point results (master curve, bound without a creep coefficient) carry over with
this factor, which is at most one for `n₁ ≤ 1`. -/
theorem twoBar_zero_load_damage {E₁ E₂ φ₁ φ₂ A₁ A₂ n m T C n₁ m₁ : ℝ}
    {σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hA₁ : 0 ≤ A₁) (hA₂ : 0 < A₂)
    (hn : 1 < n) (hC : 0 < C) (hT : 0 ≤ T) (hstart : 0 < startStress E₁ E₂ φ₁ φ₂ 0 m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ (norton A₁ n) (norton A₂ n) 0 m T σ₁ σ₂ c₁ c₂) :
    dwellDamage (smde C n₁ m₁) (norton A₂ n) σ₂ T =
      (A₂ / (A₂ + A₁ * (φ₂ / φ₁) ^ n)) ^ (1 - n₁) *
        nortonSmdeDamage E₂ (A₂ + A₁ * (φ₂ / φ₁) ^ n) n (followUp E₁ E₂ φ₁ φ₂)
          (startStress E₁ E₂ φ₁ φ₂ 0 m) T C n₁ m₁ := by
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  set Ae := A₂ + A₁ * (φ₂ / φ₁) ^ n with hAe_def
  have hAe : 0 < Ae := by
    have : 0 ≤ A₁ * (φ₂ / φ₁) ^ n :=
      mul_nonneg hA₁ (Real.rpow_nonneg (div_pos hφ₂ hφ₁).le _)
    linarith
  have heq := twoBar_zero_load_eq_nortonRelax hE₁ hE₂ hφ₁ hφ₂ hA₁ hA₂ hn hstart h
  have hcoef : A₂ / (C * A₂ ^ n₁) = (A₂ / Ae) ^ (1 - n₁) * (Ae / (C * Ae ^ n₁)) := by
    have h1 : 0 < A₂ ^ n₁ := Real.rpow_pos_of_pos hA₂ _
    have h2 : 0 < Ae ^ n₁ := Real.rpow_pos_of_pos hAe _
    rw [Real.rpow_sub (div_pos hA₂ hAe), Real.rpow_one, Real.div_rpow hA₂.le hAe.le]
    field_simp
  unfold nortonSmdeDamage dwellDamage
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  have hpos := nortonRelax_pos hE₂ hAe hn hZ hstart ht.1
  simp only [heq ht]
  rw [damageRate_smde_norton hA₂ hC hpos, damageRate_smde_norton hAe hC hpos, hcoef]
  ring

end Part2
