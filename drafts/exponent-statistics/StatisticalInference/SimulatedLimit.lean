module

public import StatisticalInference.Permutations
public import StatisticalInference.Regression

/-!
# The simulated limit of a test

The probability that the value of a test exceeds a limit from simulated data, for known constants.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace StatisticalInference

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Values of independent data with the same distribution can be exchanged. -/
lemma independentExchange {𝒴 : Type*} [MeasurableSpace 𝒴] {B : ℕ} {Y : Fin (B + 1) → Ω → 𝒴}
    {f : 𝒴 → ℝ} (hY : ∀ i, Measurable (Y i)) (hf : Measurable f) (independent : iIndepFun Y P)
    (sameLaw : ∀ i, P.map (Y i) = P.map (Y 0)) (σ : Equiv.Perm (Fin (B + 1))) :
    P.map (fun ω i => f (Y (σ i) ω)) = P.map fun ω i => f (Y i ω) := by
  have mf : Measurable fun (y : Fin (B + 1) → 𝒴) i => f (y i) := by fun_prop
  have h1 : P.map (fun ω i => Y (σ i) ω) = P.map fun ω i => Y i ω := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hY i).aemeasurable).1 independent,
      (iIndepFun_iff_map_fun_eq_pi_map fun i => (hY (σ i)).aemeasurable).1
        (independent.precomp σ.injective)]
    congr 1
    funext i
    rw [sameLaw, sameLaw i]
  have h2 := congrArg (Measure.map fun (y : Fin (B + 1) → 𝒴) i => f (y i)) h1
  rwa [Measure.map_map mf (Measurable.of_eval fun i => hY (σ i)),
    Measure.map_map mf (Measurable.of_eval fun i => hY i)] at h2

/-- **Simulated limit.** `Y 0` are the observed data and `Y 1` to `Y B` the simulated data. All are
independent and have the same distribution. At least `m` of the `B` simulated ratios are not above
the limit. Then the observed ratio exceeds the limit with a probability of at most `(B - m + 1) / (B
+ 1)`. The program takes the second largest of 199 values, which has `m = 198`. The bound is 2/200 =
1 %. The 99 % quantile of 200 values, which was used before, has `m = 198` and the bound 3/201 = 1.5
%. -/
theorem simulatedLimit {𝒴 : Type*} [MeasurableSpace 𝒴] {B m : ℕ} {Y : Fin (B + 1) → Ω → 𝒴}
    {ratio : 𝒴 → ℝ} {limit : Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hr : Measurable ratio)
    (independent : iIndepFun Y P) (sameLaw : ∀ i, P.map (Y i) = P.map (Y 0)) (hm : m ≤ B)
    (below : ∀ ω, m ≤ (Finset.univ.filter fun b : Fin B => ratio (Y b.succ ω) ≤ limit ω).card) :
    P.real {ω | limit ω < ratio (Y 0 ω)} ≤ (B - m + 1) / (B + 1) := by
  have hm' : (m : ℝ) ≤ B := by exact_mod_cast hm
  have test := rankTest P (T := fun i ω => ratio (Y i ω)) (fun i => hr.comp (hY i))
    (independentExchange P hY hr independent sameLaw)
    (α := (B - m + 1) / (B + 1)) (by have := sub_nonneg.2 hm'; positivity)
  refine (measureReal_mono fun ω hω => ?_).trans test
  change pValue _ _ ≤ _
  unfold pValue
  gcongr
  have split : (Finset.univ.filter fun b : Fin B => ratio (Y b.succ ω) ≤ limit ω).card +
      (Finset.univ.filter fun b : Fin B => ratio (Y 0 ω) ≤ ratio (Y b.succ ω)).card ≤ B := by
    rw [← Finset.card_union_of_disjoint]
    · simpa using Finset.card_le_univ (α := Fin B) _
    · refine Finset.disjoint_left.2 fun b h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have : limit ω < ratio (Y 0 ω) := hω
      linarith
  have h1 := below ω
  have h2 : (Finset.univ.filter fun b : Fin B => ratio (Y 0 ω) ≤ ratio (Y b.succ ω)).card + m
      ≤ B := by omega
  have h3 : ((Finset.univ.filter fun b : Fin B => ratio (Y 0 ω) ≤ ratio (Y b.succ ω)).card : ℝ) + m
      ≤ B := by exact_mod_cast h2
  linarith

/-- Logarithms of the lives of all tests if one strength and one activation energy for each heat are
sufficient (`d = 0`, `oneStrengthIff`). `F z` is the common curve at the temperature variable `z`.
`r` contains the strengths of the heats, their activation energies and the scatter of the tests. -/
def lives {I H : Type*} (F : ℝ → ℝ → ℝ) (heat : I → H) (x z : I → ℝ)
    (r : (H → ℝ) × (H → ℝ) × (I → ℝ)) (i : I) : ℝ :=
  lnLife (F (z i)) (r.2.1 (heat i) * z i) (r.1 (heat i)) 0 (x i) + r.2.2 i

/-- **One strength is sufficient.** The strengths, the activation energies and the scatter of the
observed tests, `R 0`, have the distribution from which the simulated ones, `R 1` to `R B`, are
drawn, and all are independent. Then the ratio of the observed data exceeds the limit with a
probability of at most `(B - m + 1) / (B + 1)`. A ratio above the limit is therefore improbable if
one strength and one activation energy for each heat, the common curve `F` and the assumed
distributions are all correct. It does not show which of these is wrong. -/
theorem oneStrength {I H : Type*} {B m : ℕ} {F : ℝ → ℝ → ℝ} {heat : I → H} {x z : I → ℝ}
    {R : Fin (B + 1) → Ω → (H → ℝ) × (H → ℝ) × (I → ℝ)} {ratio : (I → ℝ) → ℝ} {limit : Ω → ℝ}
    (hF : ∀ z, Measurable (F z)) (hR : ∀ i, Measurable (R i)) (hr : Measurable ratio)
    (independent : iIndepFun R P) (sameLaw : ∀ i, P.map (R i) = P.map (R 0)) (hm : m ≤ B)
    (below : ∀ ω, m ≤ (Finset.univ.filter fun b : Fin B =>
      ratio (lives F heat x z (R b.succ ω)) ≤ limit ω).card) :
    P.real {ω | limit ω < ratio (lives F heat x z (R 0 ω))} ≤ (B - m + 1) / (B + 1) := by
  have ml : Measurable (lives F heat x z) := Measurable.of_eval fun i => by
    unfold lives lnLife
    have := hF (z i)
    fun_prop
  refine simulatedLimit P (Y := fun i ω => lives F heat x z (R i ω)) (fun i => ml.comp (hR i)) hr
    (independent.comp _ fun _ => ml) (fun i => ?_) hm below
  have h := congrArg (Measure.map (lives F heat x z)) (sameLaw i)
  rwa [Measure.map_map ml (hR i), Measure.map_map ml (hR 0)] at h

/-- Logarithms of the lives of all tests if the heats have no exponent of their own. `F z` is the
common curve at the temperature variable `z`. `r` contains the factors on time of the heats, their
strengths, their activation energies and the scatter of the tests. -/
def livesEqual {I H : Type*} (F : ℝ → ℝ → ℝ) (heat : I → H) (x z : I → ℝ)
    (r : (H → ℝ) × (H → ℝ) × (H → ℝ) × (I → ℝ)) (i : I) : ℝ :=
  lnLife (F (z i)) (r.1 (heat i) + r.2.2.1 (heat i) * z i) (r.2.1 (heat i)) 0 (x i) + r.2.2.2 i

/-- **No exponent of its own.** The factors on time, the strengths, the activation energies and the
scatter of the observed tests, `R 0`, have the joint distribution from which the simulated ones, `R
1` to `R B`, are drawn, and the `B + 1` sets are independent of each other. Within a set nothing is
assumed: the constants of a heat can be correlated in any way, and one of them can be zero in all
heats. Then the ratio of the observed data exceeds the limit with a probability of at most `(B - m +
1) / (B + 1)`. `oneStrength` is the case without a factor on time. A ratio above the limit does not
show which of the conditions is wrong: the description, the curve `F` or the distributions. -/
theorem equalExponents {I H : Type*} {B m : ℕ} {F : ℝ → ℝ → ℝ} {heat : I → H} {x z : I → ℝ}
    {R : Fin (B + 1) → Ω → (H → ℝ) × (H → ℝ) × (H → ℝ) × (I → ℝ)} {ratio : (I → ℝ) → ℝ}
    {limit : Ω → ℝ} (hF : ∀ z, Measurable (F z)) (hR : ∀ i,
        Measurable (R i)) (hr : Measurable ratio)
    (independent : iIndepFun R P) (sameLaw : ∀ i, P.map (R i) = P.map (R 0)) (hm : m ≤ B)
    (below : ∀ ω, m ≤ (Finset.univ.filter fun b : Fin B =>
      ratio (livesEqual F heat x z (R b.succ ω)) ≤ limit ω).card) :
    P.real {ω | limit ω < ratio (livesEqual F heat x z (R 0 ω))} ≤ (B - m + 1) / (B + 1) := by
  have ml : Measurable (livesEqual F heat x z) := Measurable.of_eval fun i => by
    unfold livesEqual lnLife
    have := hF (z i)
    fun_prop
  refine simulatedLimit P (Y := fun i ω => livesEqual F heat x z (R i ω)) (fun i => ml.comp (hR i))
    hr (independent.comp _ fun _ => ml) (fun i => ?_) hm below
  have h := congrArg (Measure.map (livesEqual F heat x z)) (sameLaw i)
  rwa [Measure.map_map ml (hR i), Measure.map_map ml (hR 0)] at h

end StatisticalInference
