module

public import Part2.Bars

/-!
# A graded layer and the uniform layer that replaces it

A surface layer whose creep properties vary with depth is often replaced, in a calculation, by
a uniform layer with average properties. This file says exactly what that replacement keeps
and what it loses, for Norton creep with a common exponent in the steady state of statement
`M4`.

Write `κᵢ = Aᵢ^(−1/n)` for the *creep strength* of slice `i`: the stress it needs for a unit
creep rate. In the steady state the stress of every slice is proportional to its strength.

* The steady state depends on the slices of the layer only through `Σ φᵢ·κᵢ`. A uniform layer
  of the same total share whose strength is the area mean of the strengths has the same sum,
  so it carries the same load, leaves every other bar at the same stress and gives the same
  creep rate (`G1`, `G5`). The average that is exact is the mean of the strength.
* It cannot give the stress within the layer: the stress of a slice is the stress of the
  uniform layer times `κᵢ / mean κ`, and the strongest slice is above it (`G2`).
* Averaging the creep coefficient `Aᵢ` instead makes the layer look weaker than it is, for any
  grading (`G3`). Averaging the reduction of the creep rate, `1/Aᵢ`, makes it look stronger
  (`G4`).

| Part | Content |
|---|---|
| G | a graded layer against the uniform layer with average properties |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set

open Part1

namespace Part2

variable {ι : Type*} [Fintype ι]

/-- The area mean of the creep strengths `Aᵢ^(−1/n)` of the slices of a layer. -/
noncomputable def meanStrength (φ A : ι → ℝ) (n : ℝ) : ℝ :=
  (∑ i, φ i * A i ^ (-(1 / n))) / ∑ i, φ i

/-- The creep coefficient of the uniform layer whose strength is the mean strength. -/
noncomputable def equivalentCoefficient (φ A : ι → ℝ) (n : ℝ) : ℝ :=
  meanStrength φ A n ^ (-n)

theorem meanStrength_pos [Nonempty ι] {φ A : ι → ℝ} {n : ℝ} (hφ : ∀ i, 0 < φ i)
    (hA : ∀ i, 0 < A i) : 0 < meanStrength φ A n :=
  div_pos
    (Finset.sum_pos (fun i _ => mul_pos (hφ i) (Real.rpow_pos_of_pos (hA i) _))
      Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ => hφ i) Finset.univ_nonempty)

/-- The strength of the equivalent uniform layer is the mean strength. -/
theorem equivalentCoefficient_strength [Nonempty ι] {φ A : ι → ℝ} {n : ℝ} (hφ : ∀ i, 0 < φ i)
    (hA : ∀ i, 0 < A i) (hn : 0 < n) :
    equivalentCoefficient φ A n ^ (-(1 / n)) = meanStrength φ A n := by
  have hm := meanStrength_pos (n := n) hφ hA
  unfold equivalentCoefficient
  rw [← Real.rpow_mul hm.le]
  have : -n * -(1 / n) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- **Jensen's inequality for a negative power.** For positive weights that add to one and
positive numbers `aᵢ`, the mean of `aᵢ^(−p)` is at least the `−p`-th power of the mean. -/
theorem rpow_neg_mean_le_mean_rpow_neg [Nonempty ι] {w a : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw' : ∑ i, w i = 1) (ha : ∀ i, 0 < a i) {p : ℝ} (hp : 0 ≤ p) :
    (∑ i, w i * a i) ^ (-p) ≤ ∑ i, w i * a i ^ (-p) := by
  have hpos : 0 < ∑ i, w i * a i :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (ha i)) Finset.univ_nonempty
  have hlog : ∑ i, w i * Real.log (a i) ≤ Real.log (∑ i, w i * a i) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := w)
      (p := a) (fun i _ => (hw i).le) hw' (fun i _ => ha i)
    simpa [smul_eq_mul] using h
  have hexp : Real.exp (∑ i, w i * (-p * Real.log (a i))) ≤
      ∑ i, w i * Real.exp (-p * Real.log (a i)) := by
    have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
      (p := fun i => -p * Real.log (a i)) (fun i _ => (hw i).le) hw' (fun i _ => mem_univ _)
    simpa [smul_eq_mul] using h
  have hsum : ∑ i, w i * (-p * Real.log (a i)) = -p * ∑ i, w i * Real.log (a i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc (∑ i, w i * a i) ^ (-p) = Real.exp (Real.log (∑ i, w i * a i) * -p) :=
        Real.rpow_def_of_pos hpos _
    _ ≤ Real.exp (∑ i, w i * (-p * Real.log (a i))) := by
        apply Real.exp_le_exp.mpr
        rw [hsum]
        nlinarith
    _ ≤ ∑ i, w i * Real.exp (-p * Real.log (a i)) := hexp
    _ = ∑ i, w i * a i ^ (-p) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.rpow_def_of_pos (ha i), mul_comm (Real.log (a i))]

/-- **G1 (the uniform layer that is equivalent in the steady state).** Let a layer be cut into
slices with shares `φᵢ` and Norton coefficients `Aᵢ`, with a common exponent `n`, and let the
uniform layer have the share `Σ φᵢ` and the coefficient `(mean κ)^(−n)`, where `mean κ` is the
area mean of the strengths `κᵢ = Aᵢ^(−1/n)`. Then

* the two layers have the same `Σ φ·κ`, the only way in which the layer enters the steady
  state of statement `M4`: every other bar has the same stress and the creep rate is the same;
* at any reference stress `r` the uniform layer carries the same load as the slices together;
* the uniform layer creeps at the common rate `rⁿ` at its stress `r·mean κ`. -/
theorem uniform_layer_equivalent [Nonempty ι] {φ A : ι → ℝ} {n : ℝ} (hφ : ∀ i, 0 < φ i)
    (hA : ∀ i, 0 < A i) (hn : 0 < n) :
    ((∑ i, φ i) * equivalentCoefficient φ A n ^ (-(1 / n)) = ∑ i, φ i * A i ^ (-(1 / n))) ∧
      (∀ r : ℝ, ∑ i, φ i * (r * A i ^ (-(1 / n))) =
        (∑ i, φ i) * (r * equivalentCoefficient φ A n ^ (-(1 / n)))) ∧
      ∀ r : ℝ, 0 ≤ r →
        norton (equivalentCoefficient φ A n) n (r * equivalentCoefficient φ A n ^ (-(1 / n))) =
          r ^ n := by
  have hΦ : 0 < ∑ i, φ i := Finset.sum_pos (fun i _ => hφ i) Finset.univ_nonempty
  have hm := meanStrength_pos (n := n) hφ hA
  have hstr := equivalentCoefficient_strength hφ hA hn
  have hsame : (∑ i, φ i) * meanStrength φ A n = ∑ i, φ i * A i ^ (-(1 / n)) := by
    unfold meanStrength
    field_simp
  refine ⟨by rw [hstr, hsame], fun r => ?_, fun r hr => ?_⟩
  · rw [hstr]
    have : ∀ i, φ i * (r * A i ^ (-(1 / n))) = r * (φ i * A i ^ (-(1 / n))) := fun i => by ring
    simp_rw [this, ← Finset.mul_sum, ← hsame]
    ring
  · rw [hstr, norton_of_nonneg (mul_nonneg hr hm.le), Real.mul_rpow hr hm.le]
    unfold equivalentCoefficient
    rw [Real.rpow_neg hm.le]
    have : 0 < meanStrength φ A n ^ n := Real.rpow_pos_of_pos hm _
    field_simp

/-- **G2 (what the uniform layer cannot give: the stress within the layer).** In the steady
state the stress of slice `i` is the stress of the equivalent uniform layer times
`κᵢ / mean κ`. Some slice is at or above the uniform stress: the strongest one is above it by
the ratio of the peak strength to the mean strength. -/
theorem slice_stress_over_uniform [Nonempty ι] {φ A : ι → ℝ} {n : ℝ} (hφ : ∀ i, 0 < φ i)
    (hA : ∀ i, 0 < A i) (hn : 0 < n) :
    (∀ (i : ι) (r : ℝ), r * A i ^ (-(1 / n)) =
        A i ^ (-(1 / n)) / meanStrength φ A n *
          (r * equivalentCoefficient φ A n ^ (-(1 / n)))) ∧
      ∃ i, meanStrength φ A n ≤ A i ^ (-(1 / n)) := by
  have hΦ : 0 < ∑ i, φ i := Finset.sum_pos (fun i _ => hφ i) Finset.univ_nonempty
  have hm := meanStrength_pos (n := n) hφ hA
  refine ⟨fun i r => ?_, ?_⟩
  · rw [equivalentCoefficient_strength hφ hA hn]
    field_simp
  · by_contra hcon
    push Not at hcon
    have hlt : ∑ i, φ i * A i ^ (-(1 / n)) < ∑ i, φ i * meanStrength φ A n :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
        mul_lt_mul_of_pos_left (hcon i) (hφ i)
    have hsame : ∑ i, φ i * meanStrength φ A n = ∑ i, φ i * A i ^ (-(1 / n)) := by
      rw [← Finset.sum_mul]
      unfold meanStrength
      field_simp
    linarith

/-- **G3 (averaging the creep coefficient makes the layer look weaker).** The uniform layer
whose coefficient is the area mean of the coefficients `Aᵢ` is never stronger than the
equivalent uniform layer, for any grading: its strength is at most the mean strength, and the
equivalent coefficient is at most the mean coefficient. -/
theorem mean_coefficient_understates [Nonempty ι] {φ A : ι → ℝ} {n : ℝ} (hφ : ∀ i, 0 < φ i)
    (hA : ∀ i, 0 < A i) (hn : 0 < n) :
    (((∑ i, φ i * A i) / ∑ i, φ i) ^ (-(1 / n)) ≤ meanStrength φ A n) ∧
      equivalentCoefficient φ A n ≤ (∑ i, φ i * A i) / ∑ i, φ i := by
  have hΦ : 0 < ∑ i, φ i := Finset.sum_pos (fun i _ => hφ i) Finset.univ_nonempty
  have hm := meanStrength_pos (n := n) hφ hA
  have hmean : 0 < (∑ i, φ i * A i) / ∑ i, φ i :=
    div_pos (Finset.sum_pos (fun i _ => mul_pos (hφ i) (hA i)) Finset.univ_nonempty) hΦ
  have hw : ∀ i, 0 < φ i / ∑ j, φ j := fun i => div_pos (hφ i) hΦ
  have hw' : ∑ i, φ i / ∑ j, φ j = 1 := by
    rw [← Finset.sum_div]
    exact div_self hΦ.ne'
  have hJ := rpow_neg_mean_le_mean_rpow_neg hw hw' hA (p := 1 / n) (by positivity)
  have hleft : ∑ i, (φ i / ∑ j, φ j) * A i = (∑ i, φ i * A i) / ∑ i, φ i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hright : ∑ i, (φ i / ∑ j, φ j) * A i ^ (-(1 / n)) = meanStrength φ A n := by
    unfold meanStrength
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hleft, hright] at hJ
  refine ⟨hJ, ?_⟩
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hmean _) hJ
    (by linarith : -n ≤ 0)
  have hback : (((∑ i, φ i * A i) / ∑ i, φ i) ^ (-(1 / n))) ^ (-n) =
      (∑ i, φ i * A i) / ∑ i, φ i := by
    rw [← Real.rpow_mul hmean.le]
    have : -(1 / n) * -n = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [hback] at hpow
  exact hpow

/-- **G4 (averaging the reduction of the creep rate makes the layer look stronger).** For an
exponent of at least one, the mean strength is at most the strength of the uniform layer
whose reduction of the creep rate, `1/A`, is the area mean of the reductions `1/Aᵢ`. With `G3`
this brackets the equivalent layer between the two other averages. -/
theorem mean_reduction_overstates [Nonempty ι] {φ A : ι → ℝ} {n : ℝ} (hφ : ∀ i, 0 < φ i)
    (hA : ∀ i, 0 < A i) (hn : 1 ≤ n) :
    meanStrength φ A n ≤ ((∑ i, φ i * (A i)⁻¹) / ∑ i, φ i) ^ (1 / n) := by
  have hn0 : 0 < n := by linarith
  have hΦ : 0 < ∑ i, φ i := Finset.sum_pos (fun i _ => hφ i) Finset.univ_nonempty
  have hw' : ∑ i, φ i / ∑ j, φ j = 1 := by
    rw [← Finset.sum_div]
    exact div_self hΦ.ne'
  have hmean := Real.arith_mean_le_rpow_mean Finset.univ (fun i => φ i / ∑ j, φ j)
    (fun i => A i ^ (-(1 / n))) (fun i _ => (div_pos (hφ i) hΦ).le) hw'
    (fun i _ => (Real.rpow_pos_of_pos (hA i) _).le) hn
  have hpow : ∀ i, (A i ^ (-(1 / n))) ^ n = (A i)⁻¹ := fun i => by
    rw [← Real.rpow_mul (hA i).le, neg_mul, one_div_mul_cancel hn0.ne', Real.rpow_neg_one]
  have hleft : ∑ i, (φ i / ∑ j, φ j) * A i ^ (-(1 / n)) = meanStrength φ A n := by
    unfold meanStrength
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hright : ∑ i, (φ i / ∑ j, φ j) * (A i ^ (-(1 / n))) ^ n =
      (∑ i, φ i * (A i)⁻¹) / ∑ i, φ i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [hpow i]; ring
  rw [hleft, hright] at hmean
  exact hmean

/-- **G5 (the uniform layer in the whole section).** Let a section consist of a graded layer
(slices with shares `φᵢ`, coefficients `Aᵢ`) and any number of other bars (`ψₖ`, `Bₖ`), under the
tensile load `P`. With `r = P/(Σ φᵢ·κᵢ + Σ ψₖ·κₖ)`, the stresses `r·κ` carry the load and every bar
creeps at the rate `rⁿ`: they are the steady state (`M4`, `M4a`). Put the uniform layer of `G1` in
the place of the slices. The stresses `r·κ`, with the same `r`, are the steady state again. So the
creep rate, the stress `r·κₖ` of every other bar and the load of the layer are unchanged. -/
theorem uniform_layer_in_section {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {φ A : ι → ℝ} {ψ B : κ → ℝ} {n P : ℝ} (hφ : ∀ i, 0 < φ i) (hA : ∀ i, 0 < A i)
    (hψ : ∀ k, 0 < ψ k) (hB : ∀ k, 0 < B k) (hn : 0 < n) (hP : 0 ≤ P) :
    let r := P / (∑ i, φ i * A i ^ (-(1 / n)) + ∑ k, ψ k * B k ^ (-(1 / n)))
    (∑ i, φ i * (r * A i ^ (-(1 / n))) + ∑ k, ψ k * (r * B k ^ (-(1 / n))) = P ∧
      ∀ i, norton (A i) n (r * A i ^ (-(1 / n))) = r ^ n) ∧
    ((∑ i, φ i) * (r * equivalentCoefficient φ A n ^ (-(1 / n))) +
        ∑ k, ψ k * (r * B k ^ (-(1 / n))) = P ∧
      norton (equivalentCoefficient φ A n) n (r * equivalentCoefficient φ A n ^ (-(1 / n))) =
        r ^ n) ∧
    ∀ k, norton (B k) n (r * B k ^ (-(1 / n))) = r ^ n := by
  intro r
  have hκ : 0 < ∑ i, φ i * A i ^ (-(1 / n)) :=
    Finset.sum_pos (fun i _ => mul_pos (hφ i) (Real.rpow_pos_of_pos (hA i) _))
      Finset.univ_nonempty
  have hκ' : 0 ≤ ∑ k, ψ k * B k ^ (-(1 / n)) :=
    Finset.sum_nonneg fun k _ => (mul_pos (hψ k) (Real.rpow_pos_of_pos (hB k) _)).le
  have hr : 0 ≤ r := div_nonneg hP (by positivity)
  obtain ⟨-, h2, h3⟩ := uniform_layer_equivalent hφ hA hn
  have hrate : ∀ a : ℝ, 0 < a → norton a n (r * a ^ (-(1 / n))) = r ^ n := fun a ha => by
    have hκa := Real.rpow_pos_of_pos ha (-(1 / n))
    have h1 : (a ^ (-(1 / n))) ^ n = a⁻¹ := by
      rw [← Real.rpow_mul ha.le, neg_mul, one_div_mul_cancel hn.ne', Real.rpow_neg_one]
    rw [norton_of_nonneg (mul_nonneg hr hκa.le), Real.mul_rpow hr hκa.le, h1]
    field_simp
  have hload : ∑ i, φ i * (r * A i ^ (-(1 / n))) + ∑ k, ψ k * (r * B k ^ (-(1 / n))) = P := by
    have h1 : ∀ (x y : ℝ), x * (r * y) = r * (x * y) := fun x y => by ring
    simp_rw [h1, ← Finset.mul_sum, ← mul_add]
    exact div_mul_cancel₀ _ (by positivity)
  exact ⟨⟨hload, fun i => hrate _ (hA i)⟩, ⟨by rw [← h2 r, hload], h3 r hr⟩,
    fun k => hrate _ (hB k)⟩

end Part2
