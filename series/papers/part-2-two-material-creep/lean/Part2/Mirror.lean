module

public import Part2.Approach

/-!
# Two bars, the mirrored cases: the bar that gains stress, a partner in compression

Change the sign of the load, the mismatch strain, the stresses and the creep strains, and replace
each creep law `f` by `s ↦ −f(−s)`. The result is a two-bar structure again (`IsTwoBar.neg`), and
the new creep laws are non-decreasing when the old ones are. So every statement about a bar that
starts above its steady-state stress has a mirror image for a bar that starts below it, and every
statement about a partner in tension has one for a partner in compression.

| Part | Content |
|---|---|
| S | the single-point equation as a lower bound for the bar that gains stress; its time ratio |
| S | a partner stays in tension; a partner in compression that creeps faster |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part2

open Part1

/-! ## The mirror image -/

/-- The mirror image of a two-bar structure: the load, the mismatch strain, the stresses and the
creep strains change sign, and each creep law `f` becomes `s ↦ −f(−s)`. -/
theorem IsTwoBar.neg {E₁ E₂ φ₁ φ₂ P m T : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    IsTwoBar E₁ E₂ φ₁ φ₂ (fun s => -f₁ (-s)) (fun s => -f₂ (-s)) (-P) (-m) T
      (fun t => -σ₁ t) (fun t => -σ₂ t) (fun t => -c₁ t) (fun t => -c₂ t) where
  equil t ht := by linarith [h.equil t ht]
  compat t ht := by
    rw [neg_div, neg_div]
    linarith [h.compat t ht]
  init₁ := by simp [h.init₁]
  init₂ := by simp [h.init₂]
  cont₁ := h.cont₁.neg
  cont₂ := h.cont₂.neg
  creep₁ t ht := (h.creep₁ t ht).fun_neg.congr_deriv (by simp)
  creep₂ t ht := (h.creep₂ t ht).fun_neg.congr_deriv (by simp)

/-- The mirror image of a non-decreasing law is non-decreasing. -/
theorem mono_mirror {f : ℝ → ℝ} (hf : Monotone f) : Monotone fun s => -f (-s) :=
  fun _ _ hab => neg_le_neg (hf (neg_le_neg hab))

/-- The redistribution law of the mirror image. -/
theorem redistLaw_mirror {φ₁ φ₂ P s : ℝ} {f₁ f₂ : ℝ → ℝ} :
    redistLaw φ₁ φ₂ (fun s => -f₁ (-s)) (fun s => -f₂ (-s)) (-P) (-s) =
      -redistLaw φ₁ φ₂ f₁ f₂ P s := by
  have : -partnerStress φ₁ φ₂ (-P) (-s) = partnerStress φ₁ φ₂ P s := by
    unfold partnerStress
    ring
  simp only [redistLaw, this, neg_neg]
  ring

/-- The start stress of the mirror image. -/
theorem startStress_mirror {E₁ E₂ φ₁ φ₂ P m : ℝ} :
    startStress E₁ E₂ φ₁ φ₂ (-P) (-m) = -startStress E₁ E₂ φ₁ φ₂ P m := by
  unfold startStress
  ring

/-- The mirror image of a relaxation with primary load. -/
theorem floorDwell_mirror {E Z s₀ sstar T : ℝ} {f σ : ℝ → ℝ} (h : IsFloorDwell E Z f sstar s₀ T σ) :
    IsFloorDwell E Z (fun s => -f (-s)) (-sstar) (-s₀) T fun t => -σ t :=
  ⟨by simp [h.init], h.cont.neg, fun t ht =>
    (h.deriv t ht).fun_neg.congr_deriv (by simp only [neg_neg]; ring)⟩

section

variable {E₁ E₂ φ₁ φ₂ P m T sstar : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}

/-! ## Part S — the bar that gains stress -/

/-- **S8 (the single-point relaxation equation is a lower bound for the bar that gains stress).**
Let bar 2 start at or below its steady-state stress `s*`, and let `σR` solve the equation of `S3`,

    dσR/dt = −(E₂/Z)·( f₂(σR) − f₂(s*) ),      σR(0) = σ₂(0).

Then `σR ≤ σ₂ ≤ s*` throughout the dwell, whatever the creep law of bar 1: creep of the partner
makes bar 2 gain its stress sooner than the equation says. -/
theorem floorDwell_le_twoBar {σR : ℝ → ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁)
    (hφ₂ : 0 < φ₂) (hT : 0 ≤ T) (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : startStress E₁ E₂ φ₁ φ₂ P m ≤ sstar)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂)
    (hR : IsFloorDwell E₂ (followUp E₁ E₂ φ₁ φ₂) f₂ sstar (startStress E₁ E₂ φ₁ φ₂ P m) T σR) :
    ∀ t ∈ Icc 0 T, σR t ≤ σ₂ t ∧ σ₂ t ≤ sstar := by
  have hss' : redistLaw φ₁ φ₂ (fun s => -f₁ (-s)) (fun s => -f₂ (-s)) (-P) (-sstar) = 0 := by
    rw [redistLaw_mirror, hss, neg_zero]
  have hst : -sstar ≤ startStress E₁ E₂ φ₁ φ₂ (-P) (-m) := by
    rw [startStress_mirror]
    exact neg_le_neg hstart
  intro t ht
  have h1 := twoBar_le_floorDwell hE₁ hE₂ hφ₁ hφ₂ hT (mono_mirror hf₁) (mono_mirror hf₂) hss' hst
    h.neg (by rw [startStress_mirror]; exact floorDwell_mirror hR) t ht
  have h2 := ((twoBar_bounds hE₁ hE₂ hφ₁ hφ₂ hT (mono_mirror hf₁) (mono_mirror hf₂) hss' hst
    h.neg).1 t ht).1
  exact ⟨neg_le_neg_iff.mp h1, neg_le_neg_iff.mp h2⟩

/-- **S9 (damage and every other stress-monotone integral, for the bar that gains stress).** Let `g`
be non-decreasing in stress between the start stress and `s*`. With bar 2 starting at or below its
steady-state stress `s*`,

    ∫₀ᵀ g(σR) dt ≤ ∫₀ᵀ g(σ₂) dt ≤ g(s*)·T,

where `σR` is the single-point history of `S8`. The right side is what a steady-state calculation
gives: it is not less than the true value for this bar. -/
theorem twoBar_integral_bounds_gaining {g σR : ℝ → ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁)
    (hφ₂ : 0 < φ₂) (hT : 0 ≤ T) (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : startStress E₁ E₂ φ₁ φ₂ P m ≤ sstar)
    (hg : MonotoneOn g (Icc (startStress E₁ E₂ φ₁ φ₂ P m) sstar))
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂)
    (hR : IsFloorDwell E₂ (followUp E₁ E₂ φ₁ φ₂) f₂ sstar (startStress E₁ E₂ φ₁ φ₂ P m) T σR) :
    ∫ t in (0 : ℝ)..T, g (σR t) ≤ ∫ t in (0 : ℝ)..T, g (σ₂ t) ∧
      ∫ t in (0 : ℝ)..T, g (σ₂ t) ≤ g sstar * T := by
  have hss' : redistLaw φ₁ φ₂ (fun s => -f₁ (-s)) (fun s => -f₂ (-s)) (-P) (-sstar) = 0 := by
    rw [redistLaw_mirror, hss, neg_zero]
  have hst : -sstar ≤ startStress E₁ E₂ φ₁ φ₂ (-P) (-m) := by
    rw [startStress_mirror]
    exact neg_le_neg hstart
  have hg' : MonotoneOn (fun s => -g (-s)) (Icc (-sstar) (startStress E₁ E₂ φ₁ φ₂ (-P) (-m))) := by
    rw [startStress_mirror]
    intro a ha b hb hab
    exact neg_le_neg (hg ⟨le_neg.mp hb.2, neg_le.mp hb.1⟩ ⟨le_neg.mp ha.2, neg_le.mp ha.1⟩
      (neg_le_neg hab))
  have key := twoBar_integral_bounds hE₁ hE₂ hφ₁ hφ₂ hT (mono_mirror hf₁) (mono_mirror hf₂) hss' hst
    hg' h.neg (by rw [startStress_mirror]; exact floorDwell_mirror hR)
  simp only [neg_neg, intervalIntegral.integral_neg] at key
  constructor <;> linarith [key.1, key.2]

/-- **S9a (creep strain of the bar that gains stress).** Under the conditions of `S8` the creep
strain of bar 2 lies between that of the single point and that of the steady state:

    ∫₀ᵀ f₂(σR) dt ≤ c₂(T) ≤ f₂(s*)·T. -/
theorem floorDwell_le_twoBar_creep {σR : ℝ → ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁)
    (hφ₂ : 0 < φ₂) (hT : 0 ≤ T) (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : startStress E₁ E₂ φ₁ φ₂ P m ≤ sstar)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂)
    (hR : IsFloorDwell E₂ (followUp E₁ E₂ φ₁ φ₂) f₂ sstar (startStress E₁ E₂ φ₁ φ₂ P m) T σR) :
    ∫ t in (0 : ℝ)..T, f₂ (σR t) ≤ c₂ T ∧ c₂ T ≤ f₂ sstar * T := by
  rw [(twoBar_creep_eq_integral hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ h).2]
  exact twoBar_integral_bounds_gaining hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ hss hstart (hf₂.monotoneOn _) h hR

/-- **S2c (the time to a creep strain, for the bar that gains stress).** Let bar 2 start at or
below its steady-state stress and reach the creep strain `e > 0` at the instant `t`. The
steady-state calculation gives the time `e/ε̇*`. The true time is not shorter, and it is at most
`1 + a*/e` times as long, with `a* = Z·(s* − σ₂(0))/E₂`. -/
theorem twoBar_time_to_strain_gaining (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : startStress E₁ E₂ φ₁ φ₂ P m ≤ sstar)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂)
    {t e : ℝ} (ht : t ∈ Icc 0 T) (he : 0 < e) (hreach : c₂ t = e) :
    1 ≤ t / (e / f₂ sstar) ∧ t / (e / f₂ sstar) ≤
      1 + followUp E₁ E₂ φ₁ φ₂ / E₂ * (sstar - startStress E₁ E₂ φ₁ φ₂ P m) / e := by
  have hn := h.neg
  have hss' : redistLaw φ₁ φ₂ (fun s => -f₁ (-s)) (fun s => -f₂ (-s)) (-P) (-sstar) = 0 := by
    rw [redistLaw_mirror, hss, neg_zero]
  have hst : -sstar ≤ startStress E₁ E₂ φ₁ φ₂ (-P) (-m) := by
    rw [startStress_mirror]
    exact neg_le_neg hstart
  have h1 := (twoBar_creepStrain_bounds hE₁ hE₂ hφ₁ hφ₂ (mono_mirror hf₁) (mono_mirror hf₂) hss' hst
    hn t ht).1
  have h2 := (abs_le.mp (twoBar_allowance hE₁ hE₂ hφ₁ hφ₂ (mono_mirror hf₁) (mono_mirror hf₂) hss'
    hst hn t ht).2).2
  rw [startStress_mirror] at h2
  simp only [neg_neg, hreach] at h1 h2
  rw [div_div_eq_mul_div, le_div_iff₀ he, div_le_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']
  constructor <;> linarith

/-! ## Part S — a partner in tension, and one in compression -/

/-- **S5a (a partner that starts in tension stays in tension).** Let bar 1 be in tension at the
start of the dwell and in the steady state. Then it is in tension at every instant, because its
stress moves one way between the two. -/
theorem twoBar_partner_tension (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hT : 0 ≤ T) (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hs : 0 ≤ partnerStress φ₁ φ₂ P sstar)
    (h0 : 0 ≤ σ₁ 0) (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    ∀ t ∈ Icc 0 T, 0 ≤ σ₁ t := by
  have hss' : redistLaw φ₂ φ₁ f₂ f₁ P (partnerStress φ₁ φ₂ P sstar) = 0 := by
    have hback : partnerStress φ₂ φ₁ P (partnerStress φ₁ φ₂ P sstar) = sstar := by
      unfold partnerStress
      field_simp
      ring
    unfold redistLaw at hss ⊢
    rw [hback]
    linarith
  have hi := (twoBar_isDwell hE₂ hE₁ hφ₂ hφ₁ hT h.symm).init
  intro t ht
  rcases le_total (partnerStress φ₁ φ₂ P sstar) (startStress E₂ E₁ φ₂ φ₁ P (-m)) with hc | hc
  · exact hs.trans ((twoBar_bounds hE₂ hE₁ hφ₂ hφ₁ hT hf₂ hf₁ hss' hc h.symm).1 t ht).1
  · have hneg := twoBar_bounds hE₂ hE₁ hφ₂ hφ₁ hT (mono_mirror hf₂) (mono_mirror hf₁)
      (by rw [redistLaw_mirror, hss', neg_zero])
      (by rw [startStress_mirror]; exact neg_le_neg hc) h.symm.neg
    have := (hneg.1 t ht).2
    rw [startStress_mirror, ← hi] at this
    linarith

/-- **S5b (a faster-creeping partner in compression lowers the stress in bar 2).** Let bar 1 of the
first structure be in compression during the dwell, and let the second partner creep at least as
fast at every compressive stress: its rate, which is negative there, is the lower one. Then bar 2
carries at most as much stress in the second structure at every instant. With no load bar 1 is in
compression whenever bar 2 is in tension, which is the case of `N9`. -/
theorem twoBar_stress_anti_partner {g₁ τ₁ τ₂ d₁ d₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hT : 0 ≤ T)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) (hle : ∀ s, s ≤ 0 → g₁ s ≤ f₁ s)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) (hcomp : ∀ t ∈ Icc 0 T, σ₁ t ≤ 0)
    (h' : IsTwoBar E₁ E₂ φ₁ φ₂ g₁ f₂ P m T τ₁ τ₂ d₁ d₂) :
    ∀ t ∈ Icc 0 T, τ₂ t ≤ σ₂ t := by
  intro t ht
  have := twoBar_stress_mono_partner hE₁ hE₂ hφ₁ hφ₂ hT (mono_mirror hf₁) (mono_mirror hf₂)
    (g₁ := fun s => -g₁ (-s)) (fun s hs => neg_le_neg (hle (-s) (neg_nonpos.mpr hs))) h.neg
    (fun t ht => neg_nonneg.mpr (hcomp t ht)) h'.neg t ht
  linarith

end

end Part2
