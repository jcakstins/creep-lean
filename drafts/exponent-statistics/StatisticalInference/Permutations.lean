module

public import Mathlib

/-!
# The permutation test

The probability that a test with random permutations declares an effect where there is none: for
permutations of all compositions, for permutations within the grades, and for several parameters,
variants, groups and quantities.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace StatisticalInference

/-- p value as the program computes it: the number of drawn values that are at least as large as the
observed one, plus one, divided by the number of draws plus one. -/
noncomputable def pValue {B : ℕ} (observed : ℝ) (drawn : Fin B → ℝ) : ℝ :=
  ((Finset.univ.filter fun b => observed ≤ drawn b).card + 1) / (B + 1)

/-- At most `c` of the numbers have at most `c` numbers (itself included) that are not smaller. -/
lemma fewLargest {N : ℕ} (t : Fin N → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ((Finset.univ.filter fun i =>
      ((Finset.univ.filter fun j => t i ≤ t j).card : ℝ) ≤ c).card : ℝ) ≤ c := by
  set S := Finset.univ.filter fun i =>
    ((Finset.univ.filter fun j => t i ≤ t j).card : ℝ) ≤ c with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simpa using hc
  · obtain ⟨i, hi, low⟩ := S.exists_min_image t h
    have h1 : S ⊆ Finset.univ.filter fun j => t i ≤ t j := fun j hj => by simpa using low j hj
    have h2 : (S.card : ℝ) ≤ (Finset.univ.filter fun j => t i ≤ t j).card := by
      exact_mod_cast Finset.card_le_card h1
    exact h2.trans (Finset.mem_filter.1 hi).2

/-- The statistic number 0 and the others: the p value of the program in terms of all of them. -/
lemma pValue_le_iff {B : ℕ} (t : Fin (B + 1) → ℝ) (α : ℝ) :
    pValue (t 0) (fun b => t b.succ) ≤ α ↔
      ((Finset.univ.filter fun j => t 0 ≤ t j).card : ℝ) ≤ α * (B + 1) := by
  have h : (Finset.univ.filter fun j => t 0 ≤ t j).card =
      (Finset.univ.filter fun b : Fin B => t 0 ≤ t b.succ).card + 1 := by
    rw [Fin.univ_succ, Finset.filter_cons, ite_eq_left le_rfl, Finset.card_cons, Finset.filter_map,
      Finset.card_map]
    rfl
  rw [pValue, div_le_iff₀ (by positivity), h]
  push_cast
  rfl

/-- A larger observed value and smaller drawn values give a smaller p value. -/
lemma pValue_mono {B : ℕ} {a a' : ℝ} {t t' : Fin B → ℝ} (ha : a ≤ a') (ht : ∀ b, t' b ≤ t b) :
    pValue a' t' ≤ pValue a t := by
  have : (Finset.univ.filter fun b => a' ≤ t' b) ⊆ Finset.univ.filter fun b => a ≤ t b := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (ha.trans hb).trans (ht b)
  have h := Finset.card_le_card this
  unfold pValue
  gcongr

lemma measurable_count {𝒳 J : Type*} [MeasurableSpace 𝒳] [Fintype J] {f g : J → 𝒳 → ℝ}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) :
    Measurable fun x => ((Finset.univ.filter fun j => f j x ≤ g j x).card : ℝ) := by
  have : (fun x => ((Finset.univ.filter fun j => f j x ≤ g j x).card : ℝ)) =
      fun x => ∑ j, if f j x ≤ g j x then (1 : ℝ) else 0 := by
    funext x; simp
  rw [this]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_le (hf j) (hg j)) measurable_const measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- If at most `c` of some events happen together, their probabilities add up to at most `c`. -/
lemma sumOfProbabilities {I : Type*} [Fintype I] {E : I → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    {c : ℝ} (few : ∀ ω, (∑ i, (E i).indicator (fun _ => (1 : ℝ)) ω) ≤ c) :
    ∑ i, P.real (E i) ≤ c := by
  have h1 : ∀ i, Integrable ((E i).indicator fun _ => (1 : ℝ)) P := fun i =>
    (integrable_const _).indicator (hE i)
  calc ∑ i, P.real (E i) = ∑ i, ∫ ω, (E i).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_indicator (hE i)]; simp
    _ = ∫ ω, ∑ i, (E i).indicator (fun _ => (1 : ℝ)) ω ∂P :=
        (integral_finsetSum _ fun i _ => h1 i).symm
    _ ≤ ∫ _, c ∂P := integral_mono (integrable_finsetSum _ fun i _ => h1 i)
        (integrable_const c) few
    _ = c := by simp

/-- The event that number `i` belongs to the largest. -/
def among {N : ℕ} (c : ℝ) (i : Fin N) : Set (Fin N → ℝ) :=
  {t | ((Finset.univ.filter fun j => t i ≤ t j).card : ℝ) ≤ c}

lemma measurableSet_among {N : ℕ} (c : ℝ) (i : Fin N) : MeasurableSet (among c i) :=
  measurableSet_le (measurable_count (fun _ => measurable_pi_apply i) fun j => measurable_pi_apply
      j)
    measurable_const

/-- The places may be numbered in any order. -/
lemma among_perm {N : ℕ} {c : ℝ} {i : Fin N} (σ : Equiv.Perm (Fin N)) (t : Fin N → ℝ) :
    (fun j => t (σ j)) ∈ among c i ↔ t ∈ among c (σ i) := by
  have : (Finset.univ.filter fun j => t (σ i) ≤ t (σ j)).card =
      (Finset.univ.filter fun j => t (σ i) ≤ t j).card := by
    rw [← Finset.card_map σ.toEmbedding]
    congr 1
    ext j
    simp [Finset.mem_map_equiv]
  change (((Finset.univ.filter fun j => t (σ i) ≤ t (σ j)).card : ℝ) ≤ c) ↔ _
  rw [this]
  rfl

lemma sum_among {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (t : Fin N → ℝ) :
    ∑ i, (among c i).indicator (fun _ => (1 : ℝ)) t ≤ c := by
  have : ∑ i, (among c i).indicator (fun _ => (1 : ℝ)) t = ((Finset.univ.filter fun i =>
      ((Finset.univ.filter fun j => t i ≤ t j).card : ℝ) ≤ c).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : t ∈ among c i
      · rw [indicator_of_mem h]; exact (ite_eq_left h).symm
      · rw [indicator_of_notMem h]; exact (ite_eq_right h).symm
  rw [this]
  exact fewLargest t hc

/-- **Place among equals.** `T 0` is the observed value and the others are drawn. If the order of
all of them can be exchanged without a change of their joint distribution, the p value is at most
`α` with a probability of at most `α`. This holds for every number of draws. -/
theorem rankTest {B : ℕ} {T : Fin (B + 1) → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    (exchangeable : ∀ σ : Equiv.Perm (Fin (B + 1)),
      P.map (fun ω i => T (σ i) ω) = P.map fun ω i => T i ω) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | pValue (T 0 ω) (fun b => T b.succ ω) ≤ α} ≤ α := by
  set c := α * (B + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have mT : Measurable fun ω i => T i ω := Measurable.of_eval hT
  have e0 : {ω | pValue (T 0 ω) (fun b => T b.succ ω) ≤ α} =
      (fun ω i => T i ω) ⁻¹' among c 0 := by
    ext ω; exact pValue_le_iff (fun i => T i ω) α
  have same : ∀ i, P.real ((fun ω i => T i ω) ⁻¹' among c i) =
      P.real ((fun ω i => T i ω) ⁻¹' among c 0) := fun i => by
    have h1 : (fun ω i => T i ω) ⁻¹' among c i =
        (fun ω j => T (Equiv.swap 0 i j) ω) ⁻¹' among c 0 := by
      ext ω
      have := among_perm (c := c) (i := 0) (Equiv.swap 0 i) fun j => T j ω
      rw [Equiv.swap_apply_left] at this
      exact this.symm
    have m' : Measurable fun ω j => T (Equiv.swap 0 i j) ω := Measurable.of_eval fun j => hT _
    rw [h1, ← map_measureReal_apply m' (measurableSet_among c 0),
      ← map_measureReal_apply mT (measurableSet_among c 0), exchangeable]
  have total := sumOfProbabilities P (E := fun i => (fun ω i => T i ω) ⁻¹' among c i)
    (fun i => mT (measurableSet_among c i)) (c := c) fun ω => sum_among hc0 fun i => T i ω
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  rw [e0]
  have pos : (0 : ℝ) < B + 1 := by positivity
  push_cast at total
  rw [hc, mul_comm] at total
  exact le_of_mul_le_mul_right total pos

/-- The draws are random: each list of draws is equally probable, whatever the data are. The
generator of random numbers is assumed to do this. -/
def DrawnAtRandom {𝒳 D : Type*} [MeasurableSpace 𝒳] [Fintype D] (X : Ω → 𝒳) (π : Ω → D) : Prop :=
  ∀ d, ∀ A, MeasurableSet A → P.real {ω | X ω ∈ A ∧ π ω = d} = P.real {ω | X ω ∈ A} / Fintype.card D

omit [IsProbabilityMeasure P] in
lemma DrawnAtRandom.part {𝒳 𝒴 D : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype D]
    {X : Ω → 𝒳} {π : Ω → D} (h : DrawnAtRandom P X π) {f : 𝒳 → 𝒴} (hf : Measurable f) :
    DrawnAtRandom P (fun ω => f (X ω)) π := fun d A hA => h d (f ⁻¹' A) (hf hA)

/-- **Random permutations.** `act g` permutes the data `X`. If no permutation changes the
distribution of the data, and the permutations are drawn at random, the p value of any statistic `T`
is at most `α` with a probability of at most `α`. The proof uses no property of the steels but this
one. It also covers the test of the yes-or-no outcome in `classification`. -/
theorem permutationTest {𝒳 G : Type*} [MeasurableSpace 𝒳] [Group G] [Fintype G] {B : ℕ}
    {X : Ω → 𝒳} {π : Ω → Fin B → G} {act : G → 𝒳 → 𝒳} {T : 𝒳 → ℝ} (hX : Measurable X)
    (hT : Measurable T) (hact : ∀ g, Measurable (act g))
    (act_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (invariant : ∀ g, P.map (fun ω => act g (X ω)) = P.map X) (draws : DrawnAtRandom P X π)
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | pValue (T (X ω)) (fun b => T (act (π ω b) (X ω))) ≤ α} ≤ α := by
  classical
  set c := α * (B + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  let t : (Fin (B + 1) → G) → 𝒳 → Fin (B + 1) → ℝ := fun f x i => T (act (f i) x)
  have mt : ∀ f, Measurable (t f) := fun f => Measurable.of_eval fun i => hT.comp (hact (f i))
  let q : (Fin (B + 1) → G) → Fin (B + 1) → ℝ := fun f i => P.real {ω | t f (X ω) ∈ among c i}
  have mq : ∀ f i, MeasurableSet {ω | t f (X ω) ∈ among c i} := fun f i =>
    hX (mt f (measurableSet_among c i))
  -- one list of permutations
  let E : (Fin B → G) → Set 𝒳 := fun g => {x | pValue (T x) (fun b => T (act (g b) x)) ≤ α}
  have mE : ∀ g, MeasurableSet (E g) := fun g => by
    have : E g = (fun x => Fin.cons (T x) fun b => T (act (g b) x) : 𝒳 → Fin (B + 1) → ℝ) ⁻¹'
        among c 0 := by
      ext x
      exact pValue_le_iff (Fin.cons (T x) fun b => T (act (g b) x)) α
    rw [this]
    refine Measurable.of_eval (fun i => ?_) (measurableSet_among c 0)
    refine Fin.cases ?_ (fun b => ?_) i
    · exact hT
    · exact hT.comp (hact (g b))
  -- the data may be permuted first
  have first : ∀ (g : Fin B → G) (h : G), P.real {ω | X ω ∈ E g} =
      q (Fin.cons h fun b => g b * h) 0 := fun g h => by
    have h1 : P.real {ω | X ω ∈ E g} = P.real {ω | act h (X ω) ∈ E g} := by
      have a := map_measureReal_apply (μ := P) hX (mE g)
      have b := map_measureReal_apply (μ := P) ((hact h).comp hX) (mE g)
      have e := invariant h
      change P.map (act h ∘ X) = _ at e
      rw [e] at b
      exact a.symm.trans b
    rw [h1]
    congr 1
    ext ω
    have := pValue_le_iff (t (Fin.cons h fun b => g b * h) (X ω)) α
    simp only [t, Fin.cons_zero, Fin.cons_succ, act_mul] at this
    exact this
  -- sum over all lists and all first permutations
  have all : (Fintype.card G : ℝ) * ∑ g, P.real {ω | X ω ∈ E g} = ∑ f, q f 0 := by
    have h1 : ∀ h : G, ∑ g, P.real {ω | X ω ∈ E g} = ∑ g : Fin B → G, q (Fin.cons h g) 0 :=
      fun h => by
        exact (Finset.sum_congr rfl fun g _ => first g h).trans
          (Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin B => Equiv.mulRight h)
            fun g => q (Fin.cons h g) 0)
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        Finset.sum_congr rfl fun h _ => h1 h,
      ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv fun _ => G) _ _ fun _ => rfl
  -- every place in the list is as good as the first
  have place : ∀ i, ∑ f, q f i = ∑ f, q f 0 := fun i => by
    rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl G)) fun f => q f i]
    refine Finset.sum_congr rfl fun f _ => ?_
    change P.real _ = P.real _
    congr 1
    ext ω
    have := among_perm (c := c) (i := i) (Equiv.swap 0 i) (t f (X ω))
    rw [Equiv.swap_apply_right] at this
    exact this
  have bound : (B + 1 : ℝ) * ∑ f, q f 0 ≤ c * (Fintype.card G : ℝ) ^ (B + 1) := by
    have h1 : (B + 1 : ℝ) * ∑ f, q f 0 = ∑ f, ∑ i, q f i := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => place i]
      simp
    rw [h1]
    calc ∑ f, ∑ i, q f i ≤ ∑ _f : Fin (B + 1) → G, c := Finset.sum_le_sum fun f _ =>
          sumOfProbabilities P (fun i => mq f i) fun ω => sum_among hc0 (t f (X ω))
      _ = c * (Fintype.card G : ℝ) ^ (B + 1) := by simp [mul_comm]
  have pG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have pB : (0 : ℝ) < B + 1 := by positivity
  have total : ∑ g, P.real {ω | X ω ∈ E g} ≤ α * (Fintype.card G : ℝ) ^ B := by
    rw [← all, hc] at bound
    refine le_of_mul_le_mul_left ?_ (mul_pos pB pG)
    calc _ = (B + 1 : ℝ) * (Fintype.card G * ∑ g, P.real {ω | X ω ∈ E g}) := by ring
      _ ≤ _ := bound
      _ = _ := by ring
  have cover : {ω | pValue (T (X ω)) (fun b => T (act (π ω b) (X ω))) ≤ α} ⊆
      ⋃ g, {ω | X ω ∈ E g ∧ π ω = g} := fun ω hω => mem_iUnion.2 ⟨π ω, hω, rfl⟩
  calc _ ≤ P.real (⋃ g, {ω | X ω ∈ E g ∧ π ω = g}) := measureReal_mono cover
    _ ≤ ∑ g, P.real {ω | X ω ∈ E g ∧ π ω = g} := measureReal_iUnion_fintype_le _
    _ = (∑ g, P.real {ω | X ω ∈ E g}) / (Fintype.card G : ℝ) ^ B := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [draws g _ (mE g)]
        simp
    _ ≤ α := by rw [div_le_iff₀ (by positivity)]; exact total

section Regression
variable {ι K : Type*} [Fintype ι]

/-! The index `h` runs over the compositions. `w` are weights, and `c` is one parameter. -/

/-- Weighted mean. -/
noncomputable def mean (w v : ι → ℝ) : ℝ := (∑ h, w h * v h) / ∑ h, w h

/-- Weighted covariance. -/
noncomputable def cov (w u v : ι → ℝ) : ℝ :=
  (∑ h, w h * ((u h - mean w u) * (v h - mean w v))) / ∑ h, w h

/-- Slope of the regression of `v` on the one parameter `c`, with an intercept. -/
noncomputable def slope (w c v : ι → ℝ) : ℝ := cov w c v / cov w c c

/-- t value of this slope, as in `tvalues`. -/
noncomputable def tValue (w c v : ι → ℝ) : ℝ :=
  slope w c v / √((∑ h, w h * (v h - mean w v - slope w c v * (c h - mean w c)) ^ 2) /
    (Fintype.card ι - 2) / ∑ h, w h * (c h - mean w c) ^ 2)

/-- Weight of a composition. `y h` is its value and the error of the value. `s y` is the standard
deviation between the compositions, estimated from all values and errors (`spread_of`). -/
noncomputable def weight (s : (ι → ℝ × ℝ) → ℝ) (y : ι → ℝ × ℝ) (h : ι) : ℝ :=
  1 / ((y h).2 ^ 2 + s y ^ 2)

/-- t value of one parameter from the values, their errors and the parameter. -/
noncomputable def effect (s : (ι → ℝ × ℝ) → ℝ) (y : ι → ℝ × ℝ) (c : ι → ℝ) : ℝ :=
  tValue (weight s y) c fun h => (y h).1

lemma mean_perm (σ : Equiv.Perm ι) (w v : ι → ℝ) :
    mean (fun h => w (σ h)) (fun h => v (σ h)) = mean w v := by
  unfold mean
  rw [Equiv.sum_comp σ w, Equiv.sum_comp σ fun h => w h * v h]

lemma cov_perm (σ : Equiv.Perm ι) (w u v : ι → ℝ) :
    cov (fun h => w (σ h)) (fun h => u (σ h)) (fun h => v (σ h)) = cov w u v := by
  unfold cov
  simp only [mean_perm]
  rw [Equiv.sum_comp σ w, Equiv.sum_comp σ fun h => w h * ((u h - mean w u) * (v h - mean w v))]

lemma tValue_perm (σ : Equiv.Perm ι) (w c v : ι → ℝ) :
    tValue (fun h => w (σ h)) (fun h => c (σ h)) (fun h => v (σ h)) = tValue w c v := by
  unfold tValue slope
  simp only [mean_perm, cov_perm]
  rw [Equiv.sum_comp σ fun h => w h * (c h - mean w c) ^ 2, Equiv.sum_comp σ fun h =>
    w h * (v h - mean w v - cov w c v / cov w c c * (c h - mean w c)) ^ 2]

lemma effect_perm {s : (ι → ℝ × ℝ) → ℝ} (hs : ∀ y (σ : Equiv.Perm ι), s (fun h => y (σ h)) = s y)
    (σ : Equiv.Perm ι) (y : ι → ℝ × ℝ) (c : ι → ℝ) :
    effect s (fun h => y (σ h)) (fun h => c (σ h)) = effect s y c := by
  have : weight s (fun h => y (σ h)) = fun h => weight s y (σ h) := by
    funext h; rw [weight, weight, hs]
  rw [effect, this]
  exact tValue_perm σ (weight s y) c fun h => (y h).1

lemma measurable_mean {𝒳 : Type*} [MeasurableSpace 𝒳] {w v : 𝒳 → ι → ℝ} (hw : Measurable w)
    (hv : Measurable v) : Measurable fun x => mean (w x) (v x) := by
  unfold mean; fun_prop

lemma measurable_cov {𝒳 : Type*} [MeasurableSpace 𝒳] {w u v : 𝒳 → ι → ℝ} (hw : Measurable w)
    (hu : Measurable u) (hv : Measurable v) : Measurable fun x => cov (w x) (u x) (v x) := by
  have h1 := measurable_mean hw hu
  have h2 := measurable_mean hw hv
  unfold cov; fun_prop

lemma measurable_effect {s : (ι → ℝ × ℝ) → ℝ} (hs : Measurable s) :
    Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => effect s x.1 x.2 := by
  have hw : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => weight s x.1 := by
    refine Measurable.of_eval fun h => ?_
    unfold weight; fun_prop
  have hv : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => fun h => (x.1 h).1 := by fun_prop
  have h1 := measurable_mean hw hv
  have h2 := measurable_mean hw (measurable_snd (α := ι → ℝ × ℝ) (β := ι → ℝ))
  have h3 := measurable_cov hw (measurable_snd (α := ι → ℝ × ℝ) (β := ι → ℝ)) hv
  have h4 := measurable_cov hw (measurable_snd (α := ι → ℝ × ℝ) (β := ι → ℝ)) measurable_snd
  unfold effect tValue slope
  fun_prop

/-- **Several parameters.** `Y` are the values of the compositions with their errors, `C` the
parameters, and `π` the drawn permutations. The program compares each `|t|` with the largest `|t|`
of all parameters after each permutation (`‖·‖` is the largest absolute value).

`N` is a set of parameters. Condition `noRelation`: a permutation of the values, each with its
error, between the compositions does not change their joint distribution with the parameters of `N`.
Then the probability that the program declares an effect of any parameter of `N` is at most `α`,
whatever the other parameters do.

With `N` = all parameters this is the case without any effect. In general the condition is not met
by a parameter that has no effect of its own but is correlated with one that has an effect
(`singleParameter`). It is not met either if the compositions of one grade have similar values for a
reason that is not among the parameters, because the parameters differ between the grades.
`withinGrades` covers this case. The text uses the test of this theorem as a description only. -/
theorem familyError [DecidableEq ι] [Fintype K] {B : ℕ} {Y : Ω → ι → ℝ × ℝ} {C : Ω → ι → K → ℝ}
    {π : Ω → Fin B → Equiv.Perm ι} {s : (ι → ℝ × ℝ) → ℝ} {N : Finset K} (hY : Measurable Y)
    (hC : Measurable C) (hs : Measurable s)
    (symmetric : ∀ y (σ : Equiv.Perm ι), s (fun h => y (σ h)) = s y)
    (noRelation : ∀ σ : Equiv.Perm ι,
      P.map (fun ω => (fun h => Y ω (σ h), fun h (k : N) => C ω h k)) =
        P.map fun ω => (Y ω, fun h (k : N) => C ω h k))
    (draws : DrawnAtRandom P (fun ω => (Y ω, C ω)) π) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | ∃ k ∈ N, pValue |effect s (Y ω) fun h => C ω h k|
      (fun b => ‖fun j => effect s (Y ω) fun h => C ω (π ω b h) j‖) ≤ α} ≤ α := by
  classical
  let T : (ι → ℝ × ℝ) × (ι → N → ℝ) → ℝ := fun x => ‖fun k => effect s x.1 fun h => x.2 h k‖
  let act : Equiv.Perm ι → (ι → ℝ × ℝ) × (ι → N → ℝ) → (ι → ℝ × ℝ) × (ι → N → ℝ) :=
    fun σ x => (fun h => x.1 (σ⁻¹ h), x.2)
  let X : Ω → (ι → ℝ × ℝ) × (ι → N → ℝ) := fun ω => (Y ω, fun h k => C ω h k)
  have mX : Measurable X := by fun_prop
  have mT : Measurable T := by
    refine measurable_norm.comp (Measurable.of_eval fun k => ?_)
    exact (measurable_effect hs).comp (f := fun x : (ι → ℝ × ℝ) × (ι → N → ℝ) =>
      (x.1, fun h => x.2 h k)) (by fun_prop)
  have mact : ∀ σ, Measurable (act σ) := fun σ => by fun_prop
  have move : ∀ ω b, T (act (π ω b) (X ω)) =
      ‖fun k : N => effect s (Y ω) fun h => C ω (π ω b h) k‖ := fun ω b => by
    change ‖fun k : N => effect s (fun h => Y ω ((π ω b)⁻¹ h)) fun h => C ω h k‖ = _
    congr 1
    funext k
    rw [← effect_perm symmetric (π ω b)]
    simp
  have test := permutationTest P (X := X) (π := π) (act := act) (T := T) mX mT mact
    (fun g h x => rfl) (fun σ => noRelation σ⁻¹)
    (draws.part P (f := fun x => (x.1, fun h (k : N) => x.2 h k)) (by fun_prop)) hα
  refine (measureReal_mono ?_).trans test
  rintro ω ⟨k, hk, h⟩
  refine (pValue_mono ?_ fun b => ?_).trans h
  · exact norm_le_pi_norm (fun k : N => effect s (Y ω) fun h => C ω h k) ⟨k, hk⟩
  · rw [move]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      norm_le_pi_norm (fun j : K => effect s (Y ω) fun h => C ω (π ω b h) j) j

end Regression

/-! ## Permutations within the grades

`g h` is the grade of the composition `h`. The program centres the values and the parameters on the
weighted mean of the grade, and it permutes the parameters only between compositions of one grade.
-/

section Grades
variable {ι J K : Type*} [Fintype ι] [DecidableEq J]

/-- The permutations that leave every composition in its grade. -/
def keeping (g : ι → J) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∀ h, g (σ h) = g h}
  mul_mem' := fun {a b} ha hb h => (ha (b h)).trans (hb h)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha h => by simpa using (ha (a⁻¹ h)).symm

instance (g : ι → J) : DecidablePred (· ∈ keeping g) := fun σ =>
  decidable_of_iff (∀ h, g (σ h) = g h) Iff.rfl

/-- Departure from the weighted mean of the grade (`centre`). -/
noncomputable def inGrade (g : ι → J) (w v : ι → ℝ) (h : ι) : ℝ :=
  v h - (∑ i, if g i = g h then w i * v i else 0) / ∑ i, if g i = g h then w i else 0

/-- Slope within the grades. -/
noncomputable def slopeWithin (g : ι → J) (w c v : ι → ℝ) : ℝ :=
  (∑ h, w h * inGrade g w c h * inGrade g w v h) / ∑ h, w h * inGrade g w c h ^ 2

/-- t value of this slope, as in `tvalues` with the grades. Each grade and the slope take one degree
of freedom. -/
noncomputable def tWithin (g : ι → J) (w c v : ι → ℝ) : ℝ :=
  slopeWithin g w c v / √((∑ h, w h * (inGrade g w v h - slopeWithin g w c v *
      inGrade g w c h) ^ 2) /
    (Fintype.card ι - (Finset.univ.image g).card - 1) / ∑ h, w h * inGrade g w c h ^ 2)

/-- t value within the grades from the values, their errors and one parameter. -/
noncomputable def effectWithin (g : ι → J) (s : (ι → ℝ × ℝ) → ℝ) (y : ι → ℝ × ℝ) (c : ι → ℝ) : ℝ :=
  tWithin g (weight s y) c fun h => (y h).1

lemma inGrade_perm {g : ι → J} {σ : Equiv.Perm ι} (hσ : σ ∈ keeping g) (w v : ι → ℝ) (h : ι) :
    inGrade g (fun h => w (σ h)) (fun h => v (σ h)) h = inGrade g w v (σ h) := by
  have hg : ∀ i, g (σ i) = g i := hσ
  unfold inGrade
  rw [← Equiv.sum_comp σ fun i => if g i = g (σ h) then w i * v i else 0,
    ← Equiv.sum_comp σ fun i => if g i = g (σ h) then w i else 0]
  simp only [hg]

lemma slopeWithin_perm {g : ι → J} {σ : Equiv.Perm ι} (hσ : σ ∈ keeping g) (w c v : ι → ℝ) :
    slopeWithin g (fun h => w (σ h)) (fun h => c (σ h)) (fun h => v (σ h)) =
        slopeWithin g w c v := by
  unfold slopeWithin
  simp only [inGrade_perm hσ]
  rw [Equiv.sum_comp σ fun h => w h * inGrade g w c h * inGrade g w v h,
    Equiv.sum_comp σ fun h => w h * inGrade g w c h ^ 2]

lemma tWithin_perm {g : ι → J} {σ : Equiv.Perm ι} (hσ : σ ∈ keeping g) (w c v : ι → ℝ) :
    tWithin g (fun h => w (σ h)) (fun h => c (σ h)) (fun h => v (σ h)) = tWithin g w c v := by
  unfold tWithin
  simp only [slopeWithin_perm hσ, inGrade_perm hσ]
  rw [Equiv.sum_comp σ fun h => w h * inGrade g w c h ^ 2, Equiv.sum_comp σ fun h =>
    w h * (inGrade g w v h - slopeWithin g w c v * inGrade g w c h) ^ 2]

lemma effectWithin_perm {g : ι → J} {s : (ι → ℝ × ℝ) → ℝ}
    (hs : ∀ y, ∀ σ ∈ keeping g, s (fun h => y (σ h)) = s y) {σ : Equiv.Perm ι} (hσ : σ ∈ keeping g)
    (y : ι → ℝ × ℝ) (c : ι → ℝ) :
    effectWithin g s (fun h => y (σ h)) (fun h => c (σ h)) = effectWithin g s y c := by
  have : weight s (fun h => y (σ h)) = fun h => weight s y (σ h) := by
    funext h; rw [weight, weight, hs y σ hσ]
  rw [effectWithin, this]
  exact tWithin_perm hσ (weight s y) c fun h => (y h).1

lemma measurable_inGrade {𝒳 : Type*} [MeasurableSpace 𝒳] {g : ι → J} {w v : 𝒳 → ι → ℝ}
    (hw : Measurable w) (hv : Measurable v) (h : ι) :
    Measurable fun x => inGrade g (w x) (v x) h := by
  have h1 : Measurable fun x => ∑ i, if g i = g h then w x i * v x i else 0 :=
    Finset.measurable_fun_sum _ fun i _ => by split_ifs <;> fun_prop
  have h2 : Measurable fun x => ∑ i, if g i = g h then w x i else 0 :=
    Finset.measurable_fun_sum _ fun i _ => by split_ifs <;> fun_prop
  unfold inGrade; fun_prop

lemma measurable_effectWithin {g : ι → J} {s : (ι → ℝ × ℝ) → ℝ} (hs : Measurable s) :
    Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => effectWithin g s x.1 x.2 := by
  have hw : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => weight s x.1 := by
    refine Measurable.of_eval fun h => ?_
    unfold weight; fun_prop
  have hv : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => fun h => (x.1 h).1 := by fun_prop
  have h1 := measurable_inGrade (g := g) hw hv
  have h2 := measurable_inGrade (g := g) hw (measurable_snd (α := ι → ℝ × ℝ) (β := ι → ℝ))
  have hw' : ∀ h, Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => weight s x.1 h := fun h =>
    (measurable_pi_apply h).comp hw
  have h3 : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) =>
      slopeWithin g (weight s x.1) x.2 fun h => (x.1 h).1 :=
    (Finset.measurable_fun_sum _ fun h _ => ((hw' h).mul (h2 h)).mul (h1 h)).div
      (Finset.measurable_fun_sum _ fun h _ => (hw' h).mul ((h2 h).pow_const 2))
  exact h3.div (Real.continuous_sqrt.measurable.comp
    (((Finset.measurable_fun_sum _ fun h _ => (hw' h).mul
      (((h1 h).sub (h3.mul (h2 h))).pow_const 2)).div_const _).div
      (Finset.measurable_fun_sum _ fun h _ => (hw' h).mul ((h2 h).pow_const 2))))

/-- **Effects within the grades.** `D` are the tests of the compositions, `C` the parameters and `π`
the drawn permutations, each of which leaves every composition in its grade. `E` is the estimate: it
turns the tests of all compositions into a value with its error for each of them. The estimates may
depend on all compositions, because they share the common curve, but not on the order in which the
compositions are numbered (condition `estimate`).

`N` is a set of parameters. Condition `noRelation`: if the tests are exchanged between compositions
of one grade, their joint distribution with the parameters of `N` does not change. The grades
themselves may differ in any way. Then the probability that the program declares an effect of any
parameter of `N` is at most `α`, for every number of draws. `familyError` has the same statement for
one grade only.

A declared parameter is therefore related with the values within the grades, or the compositions of
a grade fall into groups that differ for a reason that is not among the parameters. It need not be
the cause (`singleParameter`). -/
theorem withinGrades [DecidableEq ι] [Fintype K] {𝒟 : Type*} [MeasurableSpace 𝒟] {B : ℕ}
    {D : Ω → ι → 𝒟} {C : Ω → ι → K → ℝ} {g : ι → J} {π : Ω → Fin B → keeping g}
    {E : (ι → 𝒟) → ι → ℝ × ℝ} {s : (ι → ℝ × ℝ) → ℝ} {N : Finset K} (hD : Measurable D)
    (hC : Measurable C) (hE : Measurable E) (hs : Measurable s)
    (estimate : ∀ d, ∀ σ ∈ keeping g, E (fun h => d (σ h)) = fun h => E d (σ h))
    (symmetric : ∀ y, ∀ σ ∈ keeping g, s (fun h => y (σ h)) = s y)
    (noRelation : ∀ σ ∈ keeping g,
      P.map (fun ω => (fun h => D ω (σ h), fun h (k : N) => C ω h k)) =
        P.map fun ω => (D ω, fun h (k : N) => C ω h k))
    (draws : DrawnAtRandom P (fun ω => (D ω, C ω)) π) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | ∃ k ∈ N, pValue |effectWithin g s (E (D ω)) fun h => C ω h k|
      (fun b => ‖fun j => effectWithin g s (E (D ω)) fun h => C ω ((π ω b).val h) j‖) ≤ α} ≤ α := by
  classical
  let T : (ι → 𝒟) × (ι → N → ℝ) → ℝ := fun x => ‖fun k => effectWithin g s (E x.1) fun h => x.2 h k‖
  let act : keeping g → (ι → 𝒟) × (ι → N → ℝ) → (ι → 𝒟) × (ι → N → ℝ) :=
    fun σ x => (fun h => x.1 (σ.val⁻¹ h), x.2)
  let X : Ω → (ι → 𝒟) × (ι → N → ℝ) := fun ω => (D ω, fun h k => C ω h k)
  have mX : Measurable X := by fun_prop
  have mT : Measurable T := by
    refine measurable_norm.comp (Measurable.of_eval fun k => ?_)
    exact (measurable_effectWithin hs).comp (f := fun x : (ι → 𝒟) × (ι → N → ℝ) =>
      (E x.1, fun h => x.2 h k)) (by fun_prop)
  have mact : ∀ σ, Measurable (act σ) := fun σ => by fun_prop
  have move : ∀ ω b, T (act (π ω b) (X ω)) =
      ‖fun k : N => effectWithin g s (E (D ω)) fun h => C ω ((π ω b).val h) k‖ := fun ω b => by
    change ‖fun k : N => effectWithin g s (E fun h => D ω ((π ω b).val⁻¹ h)) fun h => C ω h k‖ = _
    congr 1
    funext k
    rw [estimate _ _ (inv_mem (π ω b).property), ← effectWithin_perm symmetric (π ω b).property]
    simp
  have test := permutationTest P (X := X) (π := π) (act := act) (T := T) mX mT mact
    (fun _ _ _ => rfl) (fun σ => noRelation σ.val⁻¹ (inv_mem σ.property))
    (draws.part P (f := fun x => (x.1, fun h (k : N) => x.2 h k)) (by fun_prop)) hα
  refine (measureReal_mono ?_).trans test
  rintro ω ⟨k, hk, h⟩
  refine (pValue_mono ?_ fun b => ?_).trans h
  · exact norm_le_pi_norm (fun k : N => effectWithin g s (E (D ω)) fun h => C ω h k) ⟨k, hk⟩
  · rw [move]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      norm_le_pi_norm (fun j : K => effectWithin g s (E (D ω)) fun h => C ω ((π ω b).val h) j) j

end Grades

/-- **Every variant and the further criterion.** An effect that has to be declared in every variant,
and has to reduce the error of prediction by 5 % as well, is not declared more often than in the
planned evaluation alone. -/
theorem everyVariant {V K : Type*} {declared : V → K → Ω → Prop} {gain : V → K → Ω → ℝ}
    {N : Finset K} {planned : V} {α : ℝ} (h : P.real {ω | ∃ k ∈ N, declared planned k ω} ≤ α) :
    P.real {ω | ∃ k ∈ N, ∀ v, declared v k ω ∧ 0.05 ≤ gain v k ω} ≤ α :=
  (measureReal_mono (by rintro ω ⟨k, hk, hv⟩; exact ⟨k, hk, (hv planned).1⟩)).trans h

omit [IsProbabilityMeasure P] in
/-- **Several families.** The level `α` holds for one group and one quantity. For several of
them the probability of any false declaration is at most the sum. -/
theorem severalFamilies {F : Type*} [Fintype F] {E : F → Set Ω} {α : ℝ}
    (h : ∀ f, P.real (E f) ≤ α) : P.real (⋃ f, E f) ≤ Fintype.card F * α := by
  refine (measureReal_iUnion_fintype_le E).trans ?_
  simpa using Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => h f

end StatisticalInference
