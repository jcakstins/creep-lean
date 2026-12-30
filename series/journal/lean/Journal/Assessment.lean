import Part2.Bars

/-!
# Steps of the journal articles that no technical paper states

The article on a layer that is present before loading compares the creep strain of a slice with that
of the same section without a layer. The bound on the creep strain itself is `M1` of Part II
(`Part2.bars_creepStrain_bounds`). What is added here is the comparison.
-/

open Set

namespace Journal

open Part2

variable {ι : Type*} [Fintype ι] {E φ s m : ι → ℝ} {f : ι → ℝ → ℝ} {P T r g lo hi : ℝ}
  {ε : ℝ → ℝ} {σ c : ι → ℝ → ℝ}

/-- **The layered section is not faster.** Let the shares add to one. Let no slice creep faster at
the mean stress `P` than the bulk material, whose rate there is `g`. Then the rate `r` of the steady
state is at most `g`. -/
theorem steady_rate_le [Nonempty ι] (hφ : ∀ i, 0 < φ i) (h1 : ∑ i, φ i = 1)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (hg : ∀ i, f i P ≤ g) : r ≤ g := by
  by_contra hcon
  push Not at hcon
  have hgt : ∀ i, P < s i := fun i => by
    by_contra hle
    push Not at hle
    have := hf i hle
    rw [hr i] at this
    linarith [hg i]
  have hlt : ∑ i, φ i * P < ∑ i, φ i * s i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun j _ => mul_lt_mul_of_pos_left (hgt j) (hφ j)
  rw [← Finset.sum_mul, h1, one_mul, hs] at hlt
  exact lt_irrefl _ hlt

/-- **What the homogeneous assessment misses.** The creep strain of slice `i` exceeds the creep
strain `g * t` of the section without a layer by at most its own over-strain less the smallest one.
-/
theorem creepStrain_le_homogeneous [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (h1 : ∑ i, φ i = 1) (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P)
    (hr : ∀ i, f i (s i) = r) (hg : ∀ i, f i P ≤ g) (hlo : ∀ j, lo ≤ overStrain E s σ j)
    (h : IsBars E φ f P m T ε σ c) :
    ∀ i, ∀ t ∈ Icc 0 T, c i t ≤ g * t + (overStrain E s σ i - lo) := by
  intro i t ht
  obtain ⟨hi, hhi⟩ := (Set.finite_range (overStrain E s σ)).bddAbove
  have hbound := (bars_creepStrain_bounds hE hφ hf hs hr hlo
    (fun j => hhi (Set.mem_range_self j)) h i t ht).2
  have hrate := mul_le_mul_of_nonneg_right (steady_rate_le hφ h1 hf hs hr hg) ht.1
  linarith

/-- The same as damage: creep strain divided by the minimum ductility `d` of the layer. -/
theorem damage_le_homogeneous [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (h1 : ∑ i, φ i = 1) (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P)
    (hr : ∀ i, f i (s i) = r) (hg : ∀ i, f i P ≤ g) (hlo : ∀ j, lo ≤ overStrain E s σ j)
    (h : IsBars E φ f P m T ε σ c) {d : ℝ} (hd : 0 < d) :
    ∀ i, ∀ t ∈ Icc 0 T, c i t / d ≤ g * t / d + (overStrain E s σ i - lo) / d := by
  intro i t ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (creepStrain_le_homogeneous hE hφ h1 hf hs hr hg hlo h i t ht) hd.le

/-- **When the assessment is conservative at every time.** This holds for a slice whose over-strain
at the start is the smallest of all. -/
theorem homogeneous_conservative [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (h1 : ∑ i, φ i = 1) (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P)
    (hr : ∀ i, f i (s i) = r) (hg : ∀ i, f i P ≤ g) (h : IsBars E φ f P m T ε σ c) {i : ι}
    (hi : ∀ j, overStrain E s σ i ≤ overStrain E s σ j) : ∀ t ∈ Icc 0 T, c i t ≤ g * t := by
  intro t ht
  simpa using creepStrain_le_homogeneous hE hφ h1 hf hs hr hg hi h i t ht

/-- **When it becomes conservative.** Let the layered section be slower in the steady state. The
creep strain of slice `i` is at most that of the section without a layer as soon as the latter has
reached the over-strain less the smallest one, divided by `1 - r / g`. -/
theorem homogeneous_conservative_later [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (hg : 0 < g) (hrg : r < g) (hlo : ∀ j, lo ≤ overStrain E s σ j)
    (h : IsBars E φ f P m T ε σ c) (i : ι) :
    ∀ t ∈ Icc 0 T, (overStrain E s σ i - lo) / (1 - r / g) ≤ g * t → c i t ≤ g * t := by
  intro t ht hlate
  obtain ⟨hi, hhi⟩ := (Set.finite_range (overStrain E s σ)).bddAbove
  have hbound := (bars_creepStrain_bounds hE hφ hf hs hr hlo
    (fun j => hhi (Set.mem_range_self j)) h i t ht).2
  have hpos : 0 < 1 - r / g := by
    rw [sub_pos, div_lt_one hg]
    exact hrg
  rw [div_le_iff₀ hpos] at hlate
  have : g * t * (1 - r / g) = g * t - r * t := by
    field_simp
  linarith

/-- **The condition in terms of stress ratios.** Layer `L` and bulk `B` carry one load, at the start
with the stresses `L₀`, `B₀` and in the steady state with `Ls`, `Bs`. The bulk is in tension at both
times and the layer is not in compression in the steady state. If the ratio of the stresses at the
start is at most that of the steady state, the over-strain of the layer is at most that of the bulk.
-/
theorem overStrain_le_of_ratio {φL φB EL EB L₀ B₀ Ls Bs : ℝ} (hφL : 0 < φL) (hφB : 0 < φB)
    (hEL : 0 < EL) (hEB : 0 < EB) (hB₀ : 0 < B₀) (hBs : 0 < Bs) (hLs : 0 ≤ Ls)
    (hload : φL * L₀ + φB * B₀ = φL * Ls + φB * Bs) (hratio : L₀ / B₀ ≤ Ls / Bs) :
    (L₀ - Ls) / EL ≤ 0 ∧ 0 ≤ (B₀ - Bs) / EB := by
  rw [div_le_div_iff₀ hB₀ hBs] at hratio
  have hB : Bs ≤ B₀ := by
    by_contra hcon
    push Not at hcon
    have hL : Ls < L₀ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hcon.le hLs, mul_lt_mul_of_pos_right hL hBs]
  have hL : L₀ ≤ Ls := by nlinarith
  exact ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) hEL.le, div_nonneg (by linarith) hEB.le⟩

/-- **Closed form of the excess strain of a layer that is present before loading.** It is used in
the article on a layer that forms under load. The bound of Part VIII has the two terms on the left.
-/
theorem excess_closed_form {K σ₀ P s EL EB : ℝ} (hstart : K * (σ₀ - P) = P * (1 / EB - 1 / EL)) :
    K * (σ₀ - P) + (1 / EB - 1 / EL) * (s - P) = s * (1 / EB - 1 / EL) := by
  rw [hstart]
  ring

end Journal
