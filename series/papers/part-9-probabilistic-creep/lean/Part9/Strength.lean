module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Part9.Scatter

/-!
# One hidden strength for each cast

The scatter of a power-law steel is explained by one number for each cast: its **strength** `S`. The
creep rate and the rupture life of the cast at the stress `σ` are those of the reference metal at
the stress `σ / S`. The stress exponents are `n` for the creep rate and `m` for the rupture life.

| Part | Content |
|---|---|
| H | when one strength explains the tests, the scatter it predicts, the worst cast, a held bar |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace Part9

/-- **H1 (one strength, one curve).** The cast `i` creeps at the rate `a i σ ^ n` and ruptures at
the time `b i σ ^ (-m)`, with `a i`, `b i` and `n` positive. These three statements say the same:

* every cast has a strength `S i` such that its creep rate and its life at the stress `σ` are those
  of one reference metal at the stress `σ / S i`;
* the points of all casts at all stresses lie on one curve of life against creep rate;
* `b i (a i) ^ (m / n)` is the same number for all casts. -/
theorem one_strength_iff {ι : Type*} [Nonempty ι] {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {n m : ℝ} (hn : 0 < n) :
    List.TFAE [
      ∃ S : ι → ℝ, (∀ i, 0 < S i) ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i, ∀ σ : ℝ, 0 < σ →
        a i * σ ^ n = A * (σ / S i) ^ n ∧ b i * σ ^ (-m) = B * (σ / S i) ^ (-m),
      ∃ g : ℝ → ℝ, ∀ i, ∀ σ : ℝ, 0 < σ → b i * σ ^ (-m) = g (a i * σ ^ n),
      ∃ M : ℝ, ∀ i, b i * a i ^ (m / n) = M] := by
  have key : ∀ x : ℝ, 0 < x → (x ^ n) ^ (m / n) = x ^ m := fun x hx => by
    rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hn.ne']
  tfae_have 1 → 2 := by
    rintro ⟨S, hS, A, B, hA, hB, h⟩
    refine ⟨fun r => B * (r / A) ^ (-(m / n)), fun i σ hσ => ?_⟩
    have h1 : 0 < σ / S i := div_pos hσ (hS i)
    simp only
    rw [(h i σ hσ).1, (h i σ hσ).2, mul_div_cancel_left₀ _ hA.ne',
      Real.rpow_neg h1.le, Real.rpow_neg (Real.rpow_nonneg h1.le _), key _ h1]
  tfae_have 2 → 3 := by
    rintro ⟨g, hg⟩
    obtain ⟨o⟩ := ‹Nonempty ι›
    refine ⟨b o * a o ^ (m / n), fun i => ?_⟩
    have h1 : 0 < a o / a i := div_pos (ha o) (ha i)
    have h2 : 0 < (a o / a i) ^ (1 / n) := by positivity
    have h3 : ((a o / a i) ^ (1 / n)) ^ n = a o / a i := by
      rw [← Real.rpow_mul h1.le, one_div_mul_cancel hn.ne', Real.rpow_one]
    have h4 := hg i _ h2
    have h5 := hg o 1 one_pos
    rw [h3, mul_div_cancel₀ _ (ha i).ne'] at h4
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one] at h5
    rw [← h5, ← Real.rpow_mul h1.le, Real.div_rpow (ha o).le (ha i).le,
      show 1 / n * -m = -(m / n) by ring, Real.rpow_neg (ha o).le, Real.rpow_neg (ha i).le] at h4
    have h6 : 0 < a o ^ (m / n) := Real.rpow_pos_of_pos (ha o) _
    rw [← h4]
    field_simp
  tfae_have 3 → 1 := by
    rintro ⟨M, hM⟩
    obtain ⟨o⟩ := ‹Nonempty ι›
    refine ⟨fun i => a i ^ (-(1 / n)), fun i => Real.rpow_pos_of_pos (ha i) _, 1, M, one_pos, ?_,
      fun i σ hσ => ⟨?_, ?_⟩⟩
    · rw [← hM o]
      exact mul_pos (hb o) (Real.rpow_pos_of_pos (ha o) _)
    · rw [Real.div_rpow hσ.le (Real.rpow_nonneg (ha i).le _), ← Real.rpow_mul (ha i).le,
        show -(1 / n) * n = -1 by field_simp, Real.rpow_neg_one, div_inv_eq_mul]
      ring
    · rw [Real.div_rpow hσ.le (Real.rpow_nonneg (ha i).le _), ← Real.rpow_mul (ha i).le,
        show -(1 / n) * -m = m / n by ring, ← hM i]
      have : 0 < a i ^ (m / n) := Real.rpow_pos_of_pos (ha i) _
      field_simp
  tfae_finish

/-- The life ratio of a cast with the strength `S`, over the strength 1 of the reference metal. -/
noncomputable def lifeRatio (m S : ℝ) : ℝ := S ^ m

/-- The ductility ratio of a cast with the strength `S`: its life ratio times the ratio `S ^ (-n)`
of the creep rates. -/
noncomputable def ductilityRatio (n m S : ℝ) : ℝ := S ^ (m - n)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **H2 (the scatter of the tests).** The strength `S` of a cast is random, with any distribution.
In a test at a constant stress the creep rate over that of the reference metal is `S ^ (-n)`, the
life ratio is `S ^ m`, and the ductility ratio is their product `S ^ (m - n)`. So the standard
deviations of the logarithms of life, creep rate and ductility are in the ratio `m : n : |m - n|`,
whatever the distribution. -/
theorem test_scatter {S : Ω → ℝ} (hS : ∀ ω, 0 < S ω) (n m : ℝ) :
    (∀ ω, ductilityRatio n m (S ω) = lifeRatio m (S ω) * S ω ^ (-n)) ∧
    √Var[fun ω => Real.log (S ω ^ (-n)); μ] = |n| * √Var[fun ω => Real.log (S ω); μ] ∧
    √Var[fun ω => Real.log (lifeRatio m (S ω)); μ] = |m| * √Var[fun ω => Real.log (S ω); μ] ∧
    √Var[fun ω => Real.log (ductilityRatio n m (S ω)); μ] =
      |m - n| * √Var[fun ω => Real.log (S ω); μ] := by
  have key : ∀ p : ℝ, √Var[fun ω => Real.log (S ω ^ p); μ] =
      |p| * √Var[fun ω => Real.log (S ω); μ] := fun p => by
    simp only [Real.log_rpow (hS _)]
    rw [variance_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  refine ⟨fun ω => ?_, ?_, key m, key (m - n)⟩
  · rw [ductilityRatio, lifeRatio, ← Real.rpow_add (hS ω), sub_eq_add_neg]
  · rw [key, abs_neg]

/-- **H3 (the scatter of a component).** The strength `S` of the cast is random, with any
distribution whose logarithm has a finite variance. The mean damage rate at the point never rises
with time in the reference metal. Then the standard deviation of the logarithm of the damage is at
most the larger of `|m|` and `|m - n|` times that of the logarithm of the strength: the scatter of
the damage is no larger than that of the test lives or that of the test ductilities. -/
theorem component_scatter [IsProbabilityMeasure μ] {D : ℝ → ℝ} (h : Slowing D) (hD : Measurable D)
    (h0 : ∀ x, 0 < x → 0 < D x) {T : ℝ} (hT : 0 < T) {S : Ω → ℝ} (hS : ∀ ω, 0 < S ω)
    (hSm : Measurable S) (hS2 : MemLp (fun ω => Real.log (S ω)) 2 μ) (n m : ℝ) :
    √Var[fun ω => Real.log (castDamage D T (lifeRatio m (S ω)) (ductilityRatio n m (S ω))); μ] ≤
      max |m| |m - n| * √Var[fun ω => Real.log (S ω); μ] := by
  set L := max |m| |m - n| with hL
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : ∀ ω, 0 < lifeRatio m (S ω) := fun ω => Real.rpow_pos_of_pos (hS ω) _
  have h2 : ∀ ω, 0 < ductilityRatio n m (S ω) := fun ω => Real.rpow_pos_of_pos (hS ω) _
  have h3 : Measurable fun ω => lifeRatio m (S ω) := hSm.pow_const _
  have h4 : Measurable fun ω => ductilityRatio n m (S ω) := hSm.pow_const _
  have h5 := variance_le_of_pairs (μ := μ) (X := fun ω => L * Real.log (S ω)) (Y := fun _ => 0)
    (Real.measurable_log.comp ((hD.comp ((h4.div h3).mul_const T)).div h4)).aestronglyMeasurable
    (hS2.const_mul L) (memLp_const 0) fun ω ω' => by
      refine (log_castDamage_sq_le h hT (h1 ω) (h2 ω) (h1 ω') (h2 ω') h0).trans ?_
      have h6 : ∀ p : ℝ, |p| ≤ L → (Real.log (S ω ^ p) - Real.log (S ω' ^ p)) ^ 2 ≤
          (L * Real.log (S ω) - L * Real.log (S ω')) ^ 2 + (0 - 0) ^ 2 := fun p hp => by
        rw [Real.log_rpow (hS _), Real.log_rpow (hS _), ← mul_sub, ← mul_sub, mul_pow, mul_pow,
          sub_zero, zero_pow two_ne_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (hp.trans (le_abs_self L))) (sq_nonneg _)
      exact max_le (h6 m (le_max_left _ _)) (h6 (m - n) (le_max_right _ _))
  rw [variance_const_mul, show Var[fun _ : Ω => (0 : ℝ); μ] = 0 from variance_zero μ,
    add_zero] at h5
  refine (Real.sqrt_le_sqrt h5).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL0]

/-- **H4 (which cast is worst).** `κ` is the damage rate at the point over the mean damage rate, in
the reference metal at the time `S ^ (-n) T`. The logarithm of the damage changes with the logarithm
of the strength at the rate `n (1 - m / n - κ)`. So a stronger cast has less damage if `κ` is above
`1 - m / n`, and more damage if it is below. -/
theorem worst_strength {D : ℝ → ℝ} {T S n m : ℝ} (hT : 0 < T) (hS : 0 < S) (hn : 0 < n)
    (hD : DifferentiableAt ℝ D (S ^ (-n) * T)) (h0 : 0 < D (S ^ (-n) * T)) :
    HasDerivAt (fun x => Real.log
        (castDamage D T (lifeRatio m (Real.exp x)) (ductilityRatio n m (Real.exp x))))
      (n * (1 - m / n - rateRatio D (S ^ (-n) * T))) (Real.log S) ∧
    (n * (1 - m / n - rateRatio D (S ^ (-n) * T)) < 0 ↔
      1 - m / n < rateRatio D (S ^ (-n) * T)) ∧
    (0 < n * (1 - m / n - rateRatio D (S ^ (-n) * T)) ↔
      rateRatio D (S ^ (-n) * T) < 1 - m / n) := by
  have hk : 0 < lifeRatio m S := Real.rpow_pos_of_pos hS _
  have hy : 0 < ductilityRatio n m S := Real.rpow_pos_of_pos hS _
  have h1 : ductilityRatio n m S / lifeRatio m S = S ^ (-n) := by
    rw [ductilityRatio, lifeRatio, ← Real.rpow_sub hS]
    ring_nf
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1] at hD h0 ⊢
    have h2 := (weights hT hk hy hD h0).1
    have h3 : HasDerivAt (fun x : ℝ => (m * x, (m - n) * x)) (m, m - n) (Real.log S) := by
      simpa using ((hasDerivAt_id' (Real.log S)).const_mul m).prodMk
        ((hasDerivAt_id' (Real.log S)).const_mul (m - n))
    have h4 : (Real.log (lifeRatio m S), Real.log (ductilityRatio n m S)) =
        (m * Real.log S, (m - n) * Real.log S) := by
      rw [lifeRatio, ductilityRatio, Real.log_rpow hS, Real.log_rpow hS]
    rw [h4] at h2
    have h5 := h2.comp_hasDerivAt (Real.log S) h3
    refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp
      field_simp
      ring
    · simp only [Function.comp_apply, lifeRatio, ductilityRatio, ← Real.exp_mul, mul_comm]
  · rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hn, neg_pos, sub_neg]
  · rw [mul_pos_iff_of_pos_left hn, sub_pos]

/-- **H5 (the failure probability from one analysis).** The component made of the reference metal
has the damage `d` below 1 at the point, and the mean damage rate there never rises with time. The
stress exponents satisfy `0 < m < n`. Then the point fails, with a damage of 1 or more, only if the
strength of the cast is at most `d ^ (1 / m)` or at least `d ^ (-1 / (n - m))`. So for every
distribution of the strength the failure probability is at most the share of the casts outside these
two limits. -/
theorem failure_of_strength {D : ℝ → ℝ} (h : Slowing D) {T : ℝ} (hT : 0 < T) (h0 : 0 < D T)
    {n m : ℝ} (hm : 0 < m) (hmn : m < n) [IsProbabilityMeasure μ] {S : Ω → ℝ}
    (hS : ∀ ω, 0 < S ω) :
    (∀ ω, 1 ≤ castDamage D T (lifeRatio m (S ω)) (ductilityRatio n m (S ω)) →
      S ω ≤ D T ^ (1 / m) ∨ D T ^ (-(1 / (n - m))) ≤ S ω) ∧
    μ.real {ω | 1 ≤ castDamage D T (lifeRatio m (S ω)) (ductilityRatio n m (S ω))} ≤
      μ.real {ω | S ω ≤ D T ^ (1 / m) ∨ D T ^ (-(1 / (n - m))) ≤ S ω} := by
  have key : ∀ ω, 1 ≤ castDamage D T (lifeRatio m (S ω)) (ductilityRatio n m (S ω)) →
      S ω ≤ D T ^ (1 / m) ∨ D T ^ (-(1 / (n - m))) ≤ S ω := fun ω h1 => by
    have hp : 0 < n - m := sub_pos.2 hmn
    have hk : 0 < lifeRatio m (S ω) := Real.rpow_pos_of_pos (hS ω) _
    have hy : 0 < ductilityRatio n m (S ω) := Real.rpow_pos_of_pos (hS ω) _
    have h2 := h1.trans (castDamage_le_scatterFactor h hT hk hy)
    rw [scatterFactor, max_mul_of_nonneg _ _ h0.le, le_max_iff, one_div_mul_eq_div,
      one_div_mul_eq_div, one_le_div hk, one_le_div hy] at h2
    refine h2.imp (fun h3 => ?_) fun h3 => ?_
    · have h4 := Real.rpow_le_rpow hk.le h3 (one_div_pos.2 hm).le
      rwa [lifeRatio, ← Real.rpow_mul (hS ω).le, mul_one_div_cancel hm.ne', Real.rpow_one] at h4
    · have h4 := Real.rpow_le_rpow_of_nonpos hy h3 (neg_nonpos.2 (one_div_pos.2 hp).le)
      rwa [ductilityRatio, ← Real.rpow_mul (hS ω).le,
        show (m - n) * -(1 / (n - m)) = 1 by field_simp; ring, Real.rpow_one] at h4
  exact ⟨key, measureReal_mono key⟩

/-- **H6 (scatter that cancels).** Each cast has one strength `S`, and the damage at the point grows
as the power `κ` of time in the reference metal. The standard deviation of the logarithm of the
damage is `|n (1 - κ) - m|` times that of the logarithm of the strength. If the strength scatters at
all, the damage is the same in all casts exactly if `κ = 1 - m / n`. -/
theorem power_strength [IsProbabilityMeasure μ] {c κ T n m : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hn : n ≠ 0) {S : Ω → ℝ} (hS : ∀ ω, 0 < S ω) (hS2 : MemLp (fun ω => Real.log (S ω)) 2 μ) :
    √Var[fun ω => Real.log (castDamage (fun t => c * t ^ κ) T
        (lifeRatio m (S ω)) (ductilityRatio n m (S ω))); μ] =
      |n * (1 - κ) - m| * √Var[fun ω => Real.log (S ω); μ] ∧
    (0 < Var[fun ω => Real.log (S ω); μ] →
      (Var[fun ω => Real.log (castDamage (fun t => c * t ^ κ) T
        (lifeRatio m (S ω)) (ductilityRatio n m (S ω))); μ] = 0 ↔ κ = 1 - m / n)) := by
  have h1 : ∀ ω, Real.log (castDamage (fun t => c * t ^ κ) T (lifeRatio m (S ω))
      (ductilityRatio n m (S ω))) =
        (Real.log c + κ * Real.log T) + (n * (1 - κ) - m) * Real.log (S ω) := fun ω => by
    have h2 : 0 < lifeRatio m (S ω) := Real.rpow_pos_of_pos (hS ω) _
    have h3 : 0 < ductilityRatio n m (S ω) := Real.rpow_pos_of_pos (hS ω) _
    rw [log_castDamage_power hc hT h2 h3, lifeRatio, ductilityRatio, Real.log_rpow (hS ω),
      Real.log_rpow (hS ω)]
    ring
  simp_rw [h1]
  rw [variance_const_add (hS2.const_mul _).aestronglyMeasurable, variance_const_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  refine ⟨rfl, fun h => ?_⟩
  rw [mul_eq_zero, or_iff_left h.ne', pow_eq_zero_iff two_ne_zero]
  constructor
  · intro h2
    field_simp
    linarith
  · rintro rfl
    field_simp
    ring

/-- The stress of a bar that is loaded to the stress `s₀` and then held at that length, at the time
`t`. The modulus times the creep rate at the stress `σ` is `c σ ^ n`. -/
noncomputable def relaxed (n c s₀ t : ℝ) : ℝ :=
  s₀ * (1 + (n - 1) * c * s₀ ^ (n - 1) * t) ^ (-(1 / (n - 1)))

/-- The damage of the held bar at the time `T`. The life in a test at the stress `σ` is
`B σ ^ (-m)`. -/
noncomputable def heldDamage (n m c B s₀ T : ℝ) : ℝ := ∫ t in 0..T, relaxed n c s₀ t ^ m / B

section Held

variable {n m c B s₀ : ℝ}

lemma relaxed_pos (hn : 1 < n) (hc : 0 < c) (hs : 0 < s₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < relaxed n c s₀ t := by
  have h1 : 0 < n - 1 := sub_pos.2 hn
  have h2 : 0 < s₀ ^ (n - 1) := Real.rpow_pos_of_pos hs _
  unfold relaxed
  positivity

/-- The stress satisfies the equation of a held bar. -/
lemma relaxed_deriv (hn : 1 < n) (hc : 0 < c) (hs : 0 < s₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (relaxed n c s₀) (-(c * relaxed n c s₀ t ^ n)) t := by
  have h1 : 0 < n - 1 := sub_pos.2 hn
  have h2 : 0 < s₀ ^ (n - 1) := Real.rpow_pos_of_pos hs _
  have hx : 0 < 1 + (n - 1) * c * s₀ ^ (n - 1) * t := by positivity
  have h3 := ((((hasDerivAt_id t).const_mul ((n - 1) * c * s₀ ^ (n - 1))).const_add 1).rpow_const
    (p := -(1 / (n - 1))) (Or.inl hx.ne')).const_mul s₀
  refine h3.congr_deriv ?_
  have h4 : s₀ ^ n = s₀ * s₀ ^ (n - 1) := by
    rw [← Real.rpow_one_add' hs.le (by linarith)]
    congr 1
    ring
  have h5 : -(1 / (n - 1)) - 1 = -(1 / (n - 1)) * n := by
    field_simp
    ring
  rw [relaxed, Real.mul_rpow hs.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, h4, h5, id]
  field_simp

lemma relaxed_antitone (hn : 1 < n) (hc : 0 < c) (hs : 0 < s₀) :
    AntitoneOn (relaxed n c s₀) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (relaxed_deriv hn hc hs ht).continuousAt.continuousWithinAt)
    (fun t ht => (relaxed_deriv hn hc hs (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have := relaxed_pos hn hc hs (interior_subset ht)
  have : 0 < relaxed n c s₀ t ^ n := Real.rpow_pos_of_pos this _
  nlinarith

/-- The damage of the held bar in closed form. -/
lemma heldDamage_eq (hn : 1 < n) (hmn : m < n - 1) (hc : 0 < c) (hB : 0 < B) (hs : 0 < s₀)
    {T : ℝ} (hT : 0 ≤ T) :
    heldDamage n m c B s₀ T =
      s₀ ^ m / (B * ((n - 1) * c * s₀ ^ (n - 1)) * (1 - m / (n - 1))) *
        ((1 + (n - 1) * c * s₀ ^ (n - 1) * T) ^ (1 - m / (n - 1)) - 1) := by
  have h1 : 0 < n - 1 := sub_pos.2 hn
  have h2 : 0 < s₀ ^ (n - 1) := Real.rpow_pos_of_pos hs _
  set b := (n - 1) * c * s₀ ^ (n - 1) with hb
  have hb0 : 0 < b := by positivity
  set p := 1 - m / (n - 1) with hp
  have hp0 : 0 < p := by rw [hp, sub_pos, div_lt_one h1]; exact hmn
  have key : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t => s₀ ^ m / (B * b * p) * ((1 + b * t) ^ p - 1))
      (relaxed n c s₀ t ^ m / B) t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hx : 0 < 1 + b * t := by have := mul_nonneg hb0.le ht.1; linarith
    refine (((((hasDerivAt_id t).const_mul b).const_add 1).rpow_const (p := p)
      (Or.inl hx.ne')).sub_const 1 |>.const_mul (s₀ ^ m / (B * b * p))).congr_deriv ?_
    have h5 : -(1 / (n - 1)) * m = p - 1 := by rw [hp]; ring
    rw [relaxed, ← hb, Real.mul_rpow hs.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, h5,
      id]
    field_simp
  have hcont : ContinuousOn (fun t => relaxed n c s₀ t ^ m / B) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun t ht => (((relaxed_deriv hn hc hs ht.1).continuousAt.rpow_const
      (Or.inl (relaxed_pos hn hc hs ht.1).ne')).div_const B).continuousWithinAt
  rw [heldDamage, intervalIntegral.integral_eq_sub_of_hasDerivAt key hcont.intervalIntegrable]
  simp

/-- **H7 (a held bar).** A bar is loaded to the stress `s₀` and then held at that length. The
modulus times the creep rate is `c σ ^ n` and the life in a test is `B σ ^ (-m)`, with
`0 < m < n - 1`. The stress falls as `relaxed`, and the mean damage rate never rises. As time goes
on, the damage rate over the mean damage rate tends to `1 - m / (n - 1)`. So for a cast with the
strength `S` the logarithm of the damage changes with the logarithm of the strength at a rate that
tends to `m / (n - 1)`, against `-m` in the test at a constant stress. -/
theorem held_bar (hm : 0 < m) (hmn : m < n - 1) (hc : 0 < c) (hB : 0 < B) (hs : 0 < s₀) :
    (relaxed n c s₀ 0 = s₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt (relaxed n c s₀) (-(c * relaxed n c s₀ t ^ n)) t) ∧
    Slowing (heldDamage n m c B s₀) ∧
    Filter.Tendsto (rateRatio (heldDamage n m c B s₀)) Filter.atTop (nhds (1 - m / (n - 1))) ∧
    ∀ S, 0 < S → Filter.Tendsto
      (fun T => n * (1 - m / n - rateRatio (heldDamage n m c B s₀) (S ^ (-n) * T)))
        Filter.atTop (nhds (m / (n - 1))) := by
  have hn : 1 < n := by linarith
  have h1 : 0 < n - 1 := sub_pos.2 hn
  have h2 : 0 < s₀ ^ (n - 1) := Real.rpow_pos_of_pos hs _
  have hlim : Filter.Tendsto (rateRatio (heldDamage n m c B s₀)) Filter.atTop
      (nhds (1 - m / (n - 1))) := by
    set b := (n - 1) * c * s₀ ^ (n - 1) with hb
    have hb0 : 0 < b := by positivity
    set p := 1 - m / (n - 1) with hp
    have hp0 : 0 < p := by rw [hp, sub_pos, div_lt_one h1]; exact hmn
    have hX : Filter.Tendsto (fun x : ℝ => 1 + b * x) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.const_mul_atTop hb0)
    have h3 : Filter.Tendsto (fun x : ℝ => p * (1 - (1 + b * x)⁻¹) / (1 - (1 + b * x) ^ (-p)))
        Filter.atTop (nhds (p * (1 - 0) / (1 - 0))) :=
      ((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hX)).const_mul p).div
        (tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop hp0).comp hX)) (by norm_num)
    rw [sub_zero, mul_one, div_one] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hx1 : 1 < 1 + b * x := by have := mul_pos hb0 hx; linarith
    have hx0 : 0 < 1 + b * x := one_pos.trans hx1
    have h4 : HasDerivAt (heldDamage n m c B s₀)
        (s₀ ^ m / (B * b * p) * (b * 1 * p * (1 + b * x) ^ (p - 1))) x := by
      refine ((((((hasDerivAt_id x).const_mul b).const_add 1).rpow_const (p := p)
        (Or.inl hx0.ne')).sub_const 1).const_mul (s₀ ^ m / (B * b * p))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact heldDamage_eq hn hmn hc hB hs hy.le
    have h5 : 1 < (1 + b * x) ^ p := Real.one_lt_rpow hx1 hp0
    have h6 : 0 < s₀ ^ m := Real.rpow_pos_of_pos hs _
    rw [rateRatio, h4.deriv, heldDamage_eq hn hmn hc hB hs hx.le, ← hb, ← hp, Real.rpow_neg hx0.le,
      Real.rpow_sub_one hx0.ne']
    have h7 : (1 + b * x) ^ p - 1 ≠ 0 := (sub_pos.2 h5).ne'
    have h8 : (1 + b * x) ^ p ≠ 0 := (one_pos.trans h5).ne'
    have h9 : 1 - ((1 + b * x) ^ p)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => h7 (by rw [← inv_inv ((1 + b * x) ^ p), ← h]; norm_num)
    field_simp
    ring
  refine ⟨⟨by simp [relaxed], fun t ht => relaxed_deriv hn hc hs ht⟩, ?_, hlim, fun S hS => ?_⟩
  · have h3 : ∀ t : ℝ, 0 ≤ max t 0 := fun t => le_max_right _ _
    have h4 : Continuous fun t : ℝ => relaxed n c s₀ (max t 0) ^ m / B := by
      refine continuous_iff_continuousAt.2 fun t => ContinuousAt.div_const ?_ B
      exact (((relaxed_deriv hn hc hs (h3 t)).continuousAt).comp (f := fun t : ℝ => max t 0)
        (by fun_prop)).rpow_const (Or.inl (relaxed_pos hn hc hs (h3 t)).ne')
    have h5 := slowing_of_rate (δ := fun t => relaxed n c s₀ (max t 0) ^ m / B)
      (fun t _ => div_nonneg (Real.rpow_nonneg (relaxed_pos hn hc hs (h3 t)).le _) hB.le)
      (fun a _ b _ hab => div_le_div_of_nonneg_right (Real.rpow_le_rpow
        (relaxed_pos hn hc hs (h3 b)).le
        (relaxed_antitone hn hc hs (h3 a) (h3 b) (max_le_max_right 0 hab)) hm.le) hB.le)
      fun T => h4.intervalIntegrable _ _
    have h6 : EqOn (fun T => ∫ t in 0..T, relaxed n c s₀ (max t 0) ^ m / B)
        (heldDamage n m c B s₀) (Ioi 0) := fun T hT => by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (le_of_lt hT)] at ht
      simp only [max_eq_left ht.1]
    exact ⟨h5.mono.congr h6, h5.mean.congr fun t ht => by simp only [← h6 ht]⟩
  · have h3 : 0 < S ^ (-n) := Real.rpow_pos_of_pos hS _
    have h4 :=
      ((hlim.comp (Filter.tendsto_id.const_mul_atTop h3)).const_sub (1 - m / n)).const_mul n
    have h5 : n * (1 - m / n - (1 - m / (n - 1))) = m / (n - 1) := by
      have : n ≠ 0 := by linarith
      field_simp
      ring
    rwa [h5] at h4

end Held

end Part9
