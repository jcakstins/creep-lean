module

public import Part7.Comparison

/-!
# Which structures two runs can bound

Let the creep strains of a structure be `c`, with no load. The structure takes up the strain that
fits together and is nearest to `c` in elastic energy: point `i` has the strain
`∑ j, R i j * c j`. The matrix `R` is the *redistribution matrix*. It is a projection (a strain
field that already fits is left alone) and it is symmetric in the elastic energy.

| Part | Content |
|---|---|
| C | if creep never unloads another point, the structure splits into one-displacement parts |

The matrix fact behind `C1`, the form of a non-negative idempotent matrix, is classical.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part7

/-- **A redistribution matrix**: a projection that is symmetric for the elastic energy. `W i` is
the stiffness of point `i`, its modulus times its share of the volume. -/
structure IsRedistribution {ι : Type*} [Fintype ι] (W : ι → ℝ) (R : ι → ι → ℝ) : Prop where
  pos : ∀ i, 0 < W i
  symm : ∀ i j, W i * R i j = W j * R j i
  idem : ∀ i j, ∑ k, R i k * R k j = R i j

section
variable {ι : Type*} [Fintype ι] {W : ι → ℝ} {R : ι → ι → ℝ}

theorem IsRedistribution.diag_eq (h : IsRedistribution W R) (i : ι) :
    W i * R i i = ∑ k, W k * R k i ^ 2 := by
  rw [← h.idem i i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, h.symm i k]
  ring

theorem IsRedistribution.diag_nonneg (h : IsRedistribution W R) (i : ι) : 0 ≤ R i i := by
  have h1 : 0 ≤ W i * R i i := by
    rw [h.diag_eq i]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h.pos k).le (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right h1 (h.pos i)

/-- A point that takes no strain from its own creep takes none from any other. -/
theorem IsRedistribution.eq_zero_of_diag (h : IsRedistribution W R) {i : ι} (h0 : R i i = 0)
    (k : ι) : R k i = 0 := by
  have e := h.diag_eq i
  rw [h0, mul_zero, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (h.pos k).le (sq_nonneg _)] at e
  have := e k (Finset.mem_univ k)
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (h.pos k).ne'
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 h1

theorem IsRedistribution.zero_symm (h : IsRedistribution W R) {i j : ι} (h0 : R i j ≠ 0) :
    R j i ≠ 0 := by
  intro h1
  have := h.symm i j
  rw [h1, mul_zero] at this
  exact h0 ((mul_eq_zero.1 this).resolve_left (h.pos i).ne')

/-- For a non-negative redistribution matrix, being coupled passes from neighbour to neighbour. -/
theorem IsRedistribution.pos_trans (h : IsRedistribution W R) (hR : ∀ i j, 0 ≤ R i j) {i j k : ι}
    (h1 : 0 < R i j) (h2 : 0 < R j k) : 0 < R i k := by
  rw [← h.idem i k]
  exact Finset.sum_pos' (fun l _ => mul_nonneg (hR i l) (hR l k))
    ⟨j, Finset.mem_univ j, mul_pos h1 h2⟩

/-- For a non-negative redistribution matrix, the columns of two coupled points are
proportional. -/
theorem IsRedistribution.column (h : IsRedistribution W R) (hR : ∀ i j, 0 ≤ R i j) {i j : ι}
    (hij : 0 < R i j) : ∃ m : ℝ, ∀ k, R k i = m * R k j := by
  classical
  have hji : 0 < R j i := lt_of_le_of_ne (hR j i) (Ne.symm (h.zero_symm hij.ne'))
  -- the points coupled to `j`, and the one where the ratio of the two columns is smallest
  let C := Finset.univ.filter fun k => 0 < R k j
  have hC : C.Nonempty := ⟨i, by simp [C, hij]⟩
  obtain ⟨k₀, hk₀, hmin⟩ := C.exists_min_image (fun k => R k i / R k j) hC
  have hk₀' : 0 < R k₀ j := by simpa [C] using hk₀
  refine ⟨R k₀ i / R k₀ j, ?_⟩
  set m := R k₀ i / R k₀ j with hm
  -- the difference of the columns is not negative, and it is zero at `k₀`
  have hd : ∀ k, 0 ≤ R k i - m * R k j := by
    intro k
    rcases (hR k j).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, sub_zero]
      exact hR k i
    · have := hmin k (by simp [C, h0])
      have := (le_div_iff₀ h0).1 this
      linarith
  have hz : ∑ l, R k₀ l * (R l i - m * R l j) = 0 := by
    have e : ∑ l, R k₀ l * (R l i - m * R l j) = R k₀ i - m * R k₀ j := by
      rw [← h.idem k₀ i, ← h.idem k₀ j, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, hm, div_mul_cancel₀ _ hk₀'.ne', sub_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (hR k₀ l) (hd l)] at hz
  intro k
  rcases (hR k j).eq_or_lt with h0 | h0
  · -- a point not coupled to `j` is not coupled to `i`
    rcases (hR k i).eq_or_lt with h1 | h1
    · rw [← h1, ← h0, mul_zero]
    · exact absurd (h.pos_trans hR h1 hij) (by rw [← h0]; exact lt_irrefl 0)
  · have hjk : 0 < R j k := lt_of_le_of_ne (hR j k) (Ne.symm (h.zero_symm h0.ne'))
    have := h.pos_trans hR hk₀' hjk
    have := (mul_eq_zero.1 (hz k (Finset.mem_univ k))).resolve_left this.ne'
    linarith

/-- **C1 (if creep never unloads, the structure splits).** Let `R` be a redistribution matrix, and
suppose that a positive direction `s i = ±1` can be chosen at each point so that creep at one
point never unloads another. Then the points fall into groups `g`, and there are numbers `b` such
that a point is strained only by its own group and in proportion to `b`:
`R i j = b i * (W j * b j)` inside a group and `0` between groups. Each group is a structure with
one displacement (`oneParameter_creepStrain`). -/
theorem splits_of_nonneg (h : IsRedistribution W R) {s : ι → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hsR : ∀ i j, i ≠ j → 0 ≤ s i * s j * R i j) :
    ∃ (g : ι → Set ι) (b : ι → ℝ), (∀ i, 0 ≤ s i * b i) ∧
      ∀ i j, (g i = g j → R i j = b i * (W j * b j)) ∧ (g i ≠ g j → R i j = 0) := by
  have hss : ∀ i, s i * s i = 1 := fun i => by rcases hs i with e | e <;> rw [e] <;> norm_num
  -- the matrix in the chosen directions
  let Q : ι → ι → ℝ := fun i j => s i * s j * R i j
  have hQR : ∀ i j, R i j = s i * s j * Q i j := fun i j => by
    have e : s i * s j * Q i j = (s i * s i) * (s j * s j) * R i j := by simp only [Q]; ring
    rw [e, hss, hss, one_mul, one_mul]
  have hQ : IsRedistribution W Q :=
    ⟨h.pos, fun i j => by
        have := h.symm i j
        simp only [Q]
        linear_combination (s i * s j) * this,
      fun i j => by
        have := h.idem i j
        simp only [Q]
        rw [← this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        linear_combination (s i * s j * R i k * R k j) * hss k⟩
  have hQ0 : ∀ i j, 0 ≤ Q i j := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact hQ.diag_nonneg i
    · exact hsR i j hij
  -- inside a group the matrix has rank one
  have hrank : ∀ i j, 0 < Q i j →
      Q i j = √(Q i i / W i) * (W j * √(Q j j / W j)) := by
    intro i j hij
    obtain ⟨m, hm⟩ := hQ.column hQ0 hij
    have hWi := h.pos i
    have hWj := h.pos j
    have e : Q i i * Q j j = Q i j * Q j i := by rw [hm i, hm j]; ring
    have e2 : Q j i = W i * Q i j / W j := by
      rw [eq_div_iff hWj.ne', mul_comm, ← hQ.symm i j]
    have e3 : Q i j ^ 2 = Q i i / W i * (W j ^ 2 * (Q j j / W j)) := by
      rw [e2] at e
      field_simp at e ⊢
      linear_combination -e
    have hpos : 0 ≤ √(Q i i / W i) * (W j * √(Q j j / W j)) := by positivity
    rw [← abs_of_nonneg hij.le, ← abs_of_nonneg hpos, ← sq_eq_sq_iff_abs_eq_abs, e3, mul_pow,
      mul_pow, Real.sq_sqrt (div_nonneg (hQ0 i i) hWi.le),
      Real.sq_sqrt (div_nonneg (hQ0 j j) hWj.le)]
  refine ⟨fun i => {k | Q i k ≠ 0}, fun i => s i * √(Q i i / W i), fun i => ?_, fun i j => ⟨?_, ?_⟩⟩
  · rw [← mul_assoc, hss, one_mul]
    exact Real.sqrt_nonneg _
  · intro hg
    rcases (hQ0 i j).eq_or_lt with h0 | h0
    · -- `j` is not in its own group, so it takes no strain at all
      have hj : j ∉ {k | Q i k ≠ 0} := by simp [← h0]
      have hj0 : Q j j = 0 := by
        have hg' : {k | Q i k ≠ 0} = {k | Q j k ≠ 0} := hg
        rw [hg'] at hj
        simpa using hj
      rw [hQR i j, ← h0]
      simp only [hj0]
      simp
    · rw [hQR i j, hrank i j h0]
      ring
  · intro hg
    by_contra hne
    have hij : 0 < Q i j := lt_of_le_of_ne (hQ0 i j) fun h0 => hne (by rw [hQR, ← h0, mul_zero])
    have hji : 0 < Q j i := lt_of_le_of_ne (hQ0 j i) (Ne.symm (hQ.zero_symm hij.ne'))
    refine hg (Set.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩)
    · exact (hQ.pos_trans hQ0 hji (lt_of_le_of_ne (hQ0 i k) (Ne.symm hk))).ne'
    · exact (hQ.pos_trans hQ0 hij (lt_of_le_of_ne (hQ0 j k) (Ne.symm hk))).ne'

end

end Part7
