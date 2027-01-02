module

public import StatisticalInference.SimulatedLimit

/-!
# Exact test of one strength

The test needs no distribution of the strengths and of the other constants of the heats, and no
estimated constant. It compares sums of squares that remain after a fit. Two heats are fitted at a
time, so that the search for the smallest sum of squares has one unknown only.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace StatisticalInference

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

section Exact
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Sum of squares that remains after the best fit of `y` with a function of the space `L`: the
square of the smallest distance. -/
noncomputable def rest (L : Submodule ℝ V) (y : V) : ℝ := Metric.infDist y L ^ 2

lemma rest_nonneg (L : Submodule ℝ V) (y : V) : 0 ≤ rest L y := sq_nonneg _

lemma rest_mono {L L' : Submodule ℝ V} (h : L ≤ L') (y : V) : rest L' y ≤ rest L y := by
  unfold rest
  have := Metric.infDist_le_infDist_of_subset (x := y) (s := (L : Set V)) (t := (L' : Set V)) h
    L.nonempty
  have h0 := Metric.infDist_nonneg (x := y) (s := (L' : Set V))
  gcongr

open Pointwise in
/-- What a fit with `L` leaves of a function of `L` with scatter is what it leaves of the scatter.
-/
lemma rest_scatter {L : Submodule ℝ V} {μ : V} (hμ : μ ∈ L) {s : ℝ} (hs : s ≠ 0) (e : V) :
    rest L (μ + s • e) = s ^ 2 * rest L e := by
  have h1 : Metric.infDist (μ + s • e) (L : Set V) = Metric.infDist (s • e) (L : Set V) := by
    have iso : Isometry fun v : V => μ + v := isometry_add_left μ
    have h := Metric.infDist_image iso (x := s • e) (t := (L : Set V))
    have im : (fun v : V => μ + v) '' (L : Set V) = L := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩; exact L.add_mem hμ hu
      · intro hv; exact ⟨v - μ, L.sub_mem hv hμ, by simp⟩
    rwa [im] at h
  have h2 : Metric.infDist (s • e) (L : Set V) = ‖s‖ * Metric.infDist e (L : Set V) := by
    have h := infDist_smul₀ s (L : Set V) e
    have im : s • (L : Set V) = L := by
      ext v
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs]
      exact ⟨fun h => by simpa [smul_smul, hs] using L.smul_mem s h, fun h => L.smul_mem _ h⟩
    rwa [im] at h
  unfold rest
  rw [h1, h2, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The ratio of the test: a weighted sum over the parts `r j`, divided by what `W` leaves of all.
-/
noncomputable def partsRatio {J : Type*} (parts : Finset J) (w : J → ℝ) (r : J → V →L[ℝ] V)
    (C : J → Submodule ℝ V) (W : Submodule ℝ V) (e : V) : ℝ :=
  (∑ j ∈ parts, w j * rest (C j) (r j e)) / rest W e

lemma measurable_partsRatio [MeasurableSpace V] [BorelSpace V] {J : Type*} (parts : Finset J)
    (w : J → ℝ) (r : J → V →L[ℝ] V) (C : J → Submodule ℝ V) (W : Submodule ℝ V) :
    Measurable (partsRatio parts w r C W) := by
  have mr : ∀ L : Submodule ℝ V, Measurable (rest L) := fun L =>
    ((Metric.continuous_infDist_pt (L : Set V)).pow 2).measurable
  exact (Finset.measurable_fun_sum _ fun j _ =>
    ((mr (C j)).comp (r j).continuous.measurable).const_mul (w j)).div (mr W)

/-- **Test with bounds.** The observed values `y` are a function `μ` with scatter `s ε₀`. `ε₁` to
`ε_B` are drawn by the program from the distribution of `ε₀`. `r j` selects a part `j` of the
values, with the weight `w j ≥ 0`. For each part `μ` is a function of one of the spaces `L j m`.
Nothing else is assumed on the function, on `m` or on `s`. `C j` is contained in every `L j m`, and
`W` contains `μ`. `found j` is not above what any `L j m` leaves of the part, as the smallest value
over all `m` is.

Then the p value from the ratio `∑ w found / rest W` of the data and the ratios `∑ w rest C / rest
W` of the drawn scatter is at most `α` with a probability of at most `α`, for every number of draws.
The parts may overlap. -/
theorem testWithBounds [MeasurableSpace V] [BorelSpace V] {J M : Type*} {parts : Finset J} {B : ℕ}
    {w : J → ℝ} {r : J → V →L[ℝ] V} {L : J → M → Submodule ℝ V} {C : J → Submodule ℝ V}
    {W : Submodule ℝ V} {ε : Fin (B + 1) → Ω → V} {y : Ω → V} {found : Ω → J → ℝ}
    (hw : ∀ j ∈ parts, 0 ≤ w j) (hε : ∀ i, Measurable (ε i)) (independent : iIndepFun ε P)
    (sameLaw : ∀ i, P.map (ε i) = P.map (ε 0)) (hC : ∀ j ∈ parts, ∀ m, C j ≤ L j m)
    (null : ∀ ω, ∃ μ ∈ W, ∃ s : ℝ, s ≠ 0 ∧ y ω = μ + s • ε 0 ω ∧ ∀ j ∈ parts, ∃ m, r j μ ∈ L j m)
    (smallest : ∀ ω, ∀ j ∈ parts, ∀ m, found ω j ≤ rest (L j m) (r j (y ω))) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | pValue ((∑ j ∈ parts, w j * found ω j) / rest W (y ω))
      (fun b => partsRatio parts w r C W (ε b.succ ω)) ≤ α} ≤ α := by
  have test := rankTest P (T := fun i ω => partsRatio parts w r C W (ε i ω))
    (fun i => (measurable_partsRatio parts w r C W).comp (hε i))
    (independentExchange P hε (measurable_partsRatio parts w r C W) independent sameLaw) hα
  refine (measureReal_mono fun ω hω => ?_).trans test
  refine (pValue_mono ?_ fun b => le_rfl).trans hω
  obtain ⟨μ, hμ, s, hs, hy, hL⟩ := null ω
  have h1 : ∑ j ∈ parts, w j * found ω j ≤
      s ^ 2 * ∑ j ∈ parts, w j * rest (C j) (r j (ε 0 ω)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨m, hm⟩ := hL j hj
    have h := smallest ω j hj m
    rw [hy, map_add, map_smul, rest_scatter hm hs] at h
    have h3 := h.trans (mul_le_mul_of_nonneg_left (rest_mono (hC j hj m) _) (sq_nonneg s))
    exact (mul_le_mul_of_nonneg_left h3 (hw j hj)).trans_eq (mul_left_comm _ _ _)
  have h2 : rest W (y ω) = s ^ 2 * rest W (ε 0 ω) := by rw [hy, rest_scatter hμ hs]
  have h3 : partsRatio parts w r C W (ε 0 ω) = (s ^ 2 * ∑ j ∈ parts,
      w j * rest (C j) (r j (ε 0 ω))) /
      (s ^ 2 * rest W (ε 0 ω)) :=
    (mul_div_mul_left (∑ j ∈ parts, w j * rest (C j) (r j (ε 0 ω))) (rest W (ε 0 ω))
      (pow_ne_zero 2 hs)).symm
  rw [h2, h3]
  exact div_le_div_of_nonneg_right h1 (mul_nonneg (sq_nonneg s) (rest_nonneg W _))

/-! The spaces of the program. `i` runs over the tests, `s i` is the heat of test `i`, or the heat
and the temperature together. `x` is ln stress and `z` the temperature variable. A pair `(a, b)`
stands for the term `x ^ a * z ^ b`. -/

variable {I S : Type*}

/-- Terms with a constant for each heat. -/
def own [DecidableEq S] (s : I → S) (x z : I → ℝ) (terms : Finset (ℕ × ℕ)) :
    Submodule ℝ (EuclideanSpace ℝ I) :=
  Submodule.span ℝ {f | ∃ k, ∃ p ∈ terms,
    f = WithLp.toLp 2 fun i => if s i = k then x i ^ p.1 * z i ^ p.2 else 0}

/-- The tests of the two heats of a pair. The values of all other tests are replaced by zero. -/
noncomputable def select [DecidableEq S] [Fintype I] (s : I → S) (j : S × S) :
    EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun i => if s i = j.1 ∨ s i = j.2 then y i else 0
      map_add' := fun y y' => by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c y => by ext i; simp }

/-- One curve for the two heats of a pair, where the ln strength of the second heat is higher by
`δ`, and the terms `single` with constants of each of the two heats. -/
def together [DecidableEq S] (s : I → S) (x z : I → ℝ) (curve single : Finset (ℕ × ℕ)) (j : S × S)
    (δ : ℝ) : Submodule ℝ (EuclideanSpace ℝ I) :=
  Submodule.span ℝ {f | ∃ p ∈ curve, f = WithLp.toLp 2 fun i => if s i = j.1 ∨ s i = j.2 then
      (x i - if s i = j.1 then 0 else δ) ^ p.1 * z i ^ p.2 else 0} ⊔
    Submodule.span ℝ {f | ∃ k, (k = j.1 ∨ k = j.2) ∧ ∃ p ∈ single,
      f = WithLp.toLp 2 fun i => if s i = k then x i ^ p.1 * z i ^ p.2 else 0}

/-- The part of `together` that does not depend on `δ` and serves for the limit: the terms of the
curve without the stress, and the terms with constants of each heat. -/
def leastOf [DecidableEq S] (s : I → S) (x z : I → ℝ) (curve single : Finset (ℕ × ℕ)) (j : S × S) :
    Submodule ℝ (EuclideanSpace ℝ I) :=
  together s x z (curve.filter fun p => p.1 = 0) single j 0

lemma leastOf_le [DecidableEq S] {s : I → S} {x z : I → ℝ} {curve single : Finset (ℕ × ℕ)}
    {j : S × S} (δ : ℝ) : leastOf s x z curve single j ≤ together s x z curve single j δ := by
  refine sup_le_sup_right (Submodule.span_mono ?_) _
  rintro f ⟨p, hp, rfl⟩
  obtain ⟨hp, h0⟩ := Finset.mem_filter.1 hp
  exact ⟨p, hp, by simp [h0]⟩

/-- A polynomial of the reduced stress is, for one heat, a polynomial of the stress with constants
of this heat. -/
lemma reduced_mem_own [DecidableEq S] [Finite S] {s : I → S} {x z : I → ℝ} {terms : Finset (ℕ × ℕ)}
    (lower : ∀ p ∈ terms, ∀ a ≤ p.1, (a, p.2) ∈ terms) (γ : S → ℕ × ℕ → ℝ) (m : S → ℝ) :
    (WithLp.toLp 2 fun i => ∑ p ∈ terms, γ (s i) p * ((x i - m (s i)) ^ p.1 * z i ^ p.2) :
      EuclideanSpace ℝ I) ∈ own s x z terms := by
  have := Fintype.ofFinite S
  have h : (WithLp.toLp 2 fun i => ∑ p ∈ terms, γ (s i) p * ((x i - m (s i)) ^ p.1 * z i ^ p.2) :
      EuclideanSpace ℝ I) = ∑ k, ∑ p ∈ terms, ∑ a ∈ Finset.range (p.1 + 1),
        (γ k p * ((-m k) ^ (p.1 - a) * (p.1.choose a : ℝ))) •
        (WithLp.toLp 2 fun i => if s i = k then x i ^ a *
            z i ^ p.2 else 0 : EuclideanSpace ℝ I) := by
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_zero]
    rw [Finset.sum_eq_single (s i) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp only [ite_true, sub_eq_add_neg, add_pow, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun p hp => Submodule.sum_mem _
    fun a ha => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨k, (a, p.2), lower p hp a (by simpa [Nat.lt_succ_iff] using ha), rfl⟩

/-- For two heats with one curve only the difference of their ln strengths matters. -/
lemma reduced_mem_together [DecidableEq S] [Fintype I] {s : I → S} {x z : I → ℝ}
    {curve single : Finset (ℕ × ℕ)} (lower : ∀ p ∈ curve, ∀ a ≤ p.1, (a, p.2) ∈ curve)
    (γ : S → ℕ × ℕ → ℝ) (κ : S → ℕ × ℕ → ℝ) (m : S → ℝ) {j : S × S} (same : γ j.1 = γ j.2) :
    select s j (WithLp.toLp 2 fun i => ∑ p ∈ curve,
        γ (s i) p * ((x i - m (s i)) ^ p.1 * z i ^ p.2) +
      ∑ p ∈ single, κ (s i) p * (x i ^ p.1 * z i ^ p.2)) ∈
      together s x z curve single j (m j.2 - m j.1) := by
  have h : select s j (WithLp.toLp 2 fun i =>
        ∑ p ∈ curve, γ (s i) p * ((x i - m (s i)) ^ p.1 * z i ^ p.2) +
        ∑ p ∈ single, κ (s i) p * (x i ^ p.1 * z i ^ p.2)) =
      (∑ p ∈ curve, ∑ a ∈ Finset.range (p.1 + 1),
        (γ j.1 p * ((-m j.1) ^ (p.1 - a) * (p.1.choose a : ℝ))) •
        (WithLp.toLp 2 fun i => if s i = j.1 ∨ s i = j.2 then
          (x i - if s i = j.1 then 0 else m j.2 - m j.1) ^ a * z i ^ p.2 else 0 :
            EuclideanSpace ℝ I)) +
      ∑ k ∈ {j.1, j.2}, ∑ p ∈ single, κ k p •
        (WithLp.toLp 2 fun i => if s i = k then x i ^ p.1 *
            z i ^ p.2 else 0 : EuclideanSpace ℝ I) := by
    ext i
    simp only [select, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul,
      mul_ite, mul_zero]
    by_cases hi : s i = j.1 ∨ s i = j.2
    · simp only [hi, ite_true]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        have e : x i - m (s i) = (x i - if s i = j.1 then 0 else m j.2 - m j.1) + -m j.1 := by
          rcases hi with hi | hi
          · simp [hi, sub_eq_add_neg]
          · by_cases h1 : s i = j.1
            · simp [h1, sub_eq_add_neg]
            · simp only [h1, ite_false]; rw [hi]; ring
        have g : γ (s i) = γ j.1 := by rcases hi with hi | hi <;> rw [hi]; exact same.symm
        rw [e, g, add_pow, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      · rw [Finset.sum_eq_single (s i) (fun k _ hk => by simp [Ne.symm hk])
          (fun h => absurd (by simpa using hi) h)]
        simp
    · have h1 : ∀ k ∈ ({j.1, j.2} : Finset S), s i ≠ k := by
        intro k hk h; exact hi (by simpa [h] using hk)
      simp only [hi, ite_false, Finset.sum_const_zero, zero_add]
      exact (Finset.sum_eq_zero fun k hk => by simp [h1 k hk]).symm
  rw [h]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun a ha =>
    Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(a, p.2), lower p hp a (by simpa [Nat.lt_succ_iff] using ha), rfl⟩))
    (Submodule.sum_mem _ fun k hk => Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, by simpa using hk, p, hp, rfl⟩))

/-- **One strength is sufficient, exact test.** Every test `i` has the life of a heat with `d = 0`:
a polynomial of the reduced stress and the temperature with the terms `curve`, and the terms
`single` with constants of the heat. The polynomial is the same for all heats of a family `c`. The
program compares heats in pairs, and only within a family (`family`). The difference of the ln
strengths of the two heats of a pair belongs to the set `D`. All constants may have any values (`β`,
`κ`, `m`, `σ`, also random ones). The scatter `σ ε₀` has independent simulated counterparts `ε₁` to
`ε_B` with the same distribution. `found` is the smallest sum of squares of a pair over all
differences in `D`. The limit is calculated with a space `C` for each pair that every permitted fit
contains. The larger it is, the more often a wrong description is rejected.

Then the p value of the program is at most `α` with a probability of at most `α`.

Uses:
* `s` = heat, one family: one strength for each heat at all temperatures. `single` contains `(0,
  1)`, an activation energy for each heat;
* `s` = heat and temperature, `c` = temperature: each heat has its own strength at each temperature,
  and the curve may depend on the temperature in any way;
* factor on time: `D = {0}` and `single` contains `(0, 0)`. There is one permitted fit for each
  pair, and `C` is the space of this fit;
* factor on strength: `single` does not contain `(0, 0)`. Both factors: it does. `D` is an interval
  and `C` is `leastOf`, the terms without the stress (`leastOf_le`). -/
theorem oneStrengthExact [Fintype I] [DecidableEq S] [Finite S] {F : Type*} {B : ℕ} {s : I → S}
    {c : S → F} {x z : I → ℝ} {curve single : Finset (ℕ × ℕ)} {pairs : Finset (S × S)}
    {C : S × S → Submodule ℝ (EuclideanSpace ℝ I)} {w : S × S → ℝ} {D : Set ℝ}
    {ε : Fin (B + 1) → Ω → EuclideanSpace ℝ I}
    {y : Ω → EuclideanSpace ℝ I} {found : Ω → S × S → ℝ} {β : Ω → F → ℕ × ℕ → ℝ}
    {κ : Ω → S → ℕ × ℕ → ℝ} {m : Ω → S → ℝ} {σ : Ω → ℝ}
    (lower : ∀ p ∈ curve, ∀ a ≤ p.1, (a, p.2) ∈ curve) (part : single ⊆ curve)
    (family : ∀ j ∈ pairs, c j.1 = c j.2) (hw : ∀ j ∈ pairs, 0 ≤ w j)
    (least : ∀ j ∈ pairs, ∀ δ ∈ D, C j ≤ together s x z curve single j δ)
    (hε : ∀ i, Measurable (ε i)) (independent : iIndepFun ε P)
    (sameLaw : ∀ i, P.map (ε i) = P.map (ε 0)) (hm : ∀ ω, ∀ j ∈ pairs, m ω j.2 - m ω j.1 ∈ D)
    (hσ : ∀ ω, σ ω ≠ 0)
    (life : ∀ ω i, y ω i = lnLife (fun u => ∑ p ∈ curve, β ω (c (s i)) p * (u ^ p.1 * z i ^ p.2))
      (∑ p ∈ single, κ ω (s i) p * (x i ^ p.1 * z i ^ p.2)) (m ω (s i)) 0 (x i) + σ ω * ε 0 ω i)
    (smallest : ∀ ω, ∀ j ∈ pairs, ∀ δ ∈ D,
      found ω j ≤ rest (together s x z curve single j δ) (select s j (y ω)))
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | pValue ((∑ j ∈ pairs, w j * found ω j) / rest (own s x z curve) (y ω))
      (fun b => partsRatio pairs w (select s) C (own s x z curve) (ε b.succ ω)) ≤ α} ≤ α := by
  refine testWithBounds P (M := D) (L := fun j δ => together s x z curve single j δ)
    (r := select s) hw hε independent sameLaw (fun j hj δ => least j hj δ δ.property) (fun ω => ?_)
    (fun ω j hj δ => smallest ω j hj δ δ.property) hα
  have h1 := reduced_mem_own (x := x) (z := z) lower (fun k => β ω (c k)) (m ω) (s := s)
  have h2 := reduced_mem_own (x := x) (z := z) lower
    (fun k p => if p ∈ single then κ ω k p else 0) (fun _ => 0) (s := s)
  refine ⟨WithLp.toLp 2 fun i =>
    ∑ p ∈ curve, β ω (c (s i)) p * ((x i - m ω (s i)) ^ p.1 * z i ^ p.2) +
      ∑ p ∈ single, κ ω (s i) p * (x i ^ p.1 * z i ^ p.2), ?_, σ ω, hσ ω, ?_, fun j hj =>
    ⟨⟨_, hm ω j hj⟩, reduced_mem_together lower (fun k => β ω (c k)) (κ ω) (m ω)
      (congrArg (β ω) (family j hj))⟩⟩
  · convert Submodule.add_mem _ h1 h2 using 1
    ext i
    simp only [PiLp.add_apply, sub_zero, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 part]
  · ext i
    rw [life ω i]
    simp [lnLife]

end Exact

end StatisticalInference
