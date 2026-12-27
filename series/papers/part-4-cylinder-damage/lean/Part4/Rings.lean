module

public import Part4.Tube

/-!
# Rings, layers and the surface of a graded tube

Consequences of the steady state of `Tube.lean`.

* For a wall of rings `W` is a sum over the rings (`C6a`), and a layer of rings can be replaced
  by one uniform layer (`C6b`).
* Any factor of the stress ratios is one number at the free surface (`C4a`), and a factor that
  does not rise with the triaxiality is no lower inside the wall (`C4b`). The published factors
  are of that kind (`C4c`).
* The ratio of radial to von Mises stress in a layer is bounded by that of a plain wall (`C7a`).
* The time to a given damage of the surface, with and without a layer (`C8`).

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set MeasureTheory

open Part1 Part2 Part3

namespace Part4

/-- The share of a ring from `a` to `b`: `(n/2)·(a^(−2/n) − b^(−2/n))`. -/
noncomputable def ringShare (n a b : ℝ) : ℝ := n / 2 * (a ^ (-(2 / n)) - b ^ (-(2 / n)))

theorem ringShare_pos {n a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hab : a < b) :
    0 < ringShare n a b := by
  have : b ^ (-(2 / n)) < a ^ (-(2 / n)) :=
    Real.rpow_lt_rpow_of_neg ha hab (neg_neg_of_pos (by positivity))
  exact mul_pos (by positivity) (sub_pos.mpr this)

theorem monotone_edges {x : ℕ → ℝ} {N : ℕ} (hx : ∀ j < N, x j < x (j + 1)) :
    ∀ i j, i ≤ j → j ≤ N → x i ≤ x j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih => exact fun hj => (ih (by omega)).trans (hx j (by omega)).le

/-- **C6a (the wall as a sum over rings).** Let the edges `x 0 < x 1 < … < x N` cut the wall into
rings, with the strength `k j` between `x j` and `x (j+1)`; at an edge the strength may have any
value. Then `W` exists and is `Σ wⱼ·kⱼ` with the shares `wⱼ = (n/2)(xⱼ^(−2/n) − xⱼ₊₁^(−2/n))`. -/
theorem wallStrength_rings {n : ℝ} {x k : ℕ → ℝ} {N : ℕ} {κ : ℝ → ℝ} (hn : 0 < n)
    (h0 : 0 < x 0) (hx : ∀ j < N, x j < x (j + 1))
    (hκ : ∀ j < N, ∀ r ∈ Ioo (x j) (x (j + 1)), κ r = k j) :
    IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume (x 0) (x N) ∧
      wallStrength (x 0) (x N) n κ = ∑ j ∈ Finset.range N, ringShare n (x j) (x (j + 1)) * k j := by
  have hpos : ∀ j ≤ N, 0 < x j := fun j hj => h0.trans_le (monotone_edges hx 0 j j.zero_le hj)
  have hae : ∀ j < N, ∀ᵐ s ∂volume, s ∈ uIoc (x j) (x (j + 1)) →
      k j * s ^ (-(2 / n) - 1) = κ s * s ^ (-(2 / n) - 1) := by
    intro j hj
    filter_upwards [(countable_singleton (x (j + 1))).ae_notMem volume] with s hs hmem
    rw [uIoc_of_le (hx j hj).le] at hmem
    rw [hκ j hj s ⟨hmem.1, hmem.2.lt_of_ne hs⟩]
  have hint : ∀ j < N,
      IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume (x j) (x (j + 1)) := by
    intro j hj
    have h1 : IntervalIntegrable (fun s : ℝ => k j * s ^ (-(2 / n) - 1)) volume (x j)
        (x (j + 1)) := by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      rw [uIcc_of_le (hx j hj).le] at hs
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
        (Or.inl ((hpos j hj.le).trans_le hs.1).ne'))).continuousWithinAt
    exact h1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hae j hj))
  refine ⟨IntervalIntegrable.trans_iterate hint, ?_⟩
  unfold wallStrength
  rw [← intervalIntegral.sum_integral_adjacent_intervals hint]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [← intervalIntegral.integral_congr_ae (hae j hj'), intervalIntegral.integral_const_mul,
    ring_weight (hpos j hj'.le) (hx j hj').le hn, ringShare]
  ring

/-- The part of `W` up to a radius in ring `j`: the whole rings inside it and a part of ring `j`. -/
theorem strength_integral_rings {n r : ℝ} {x k : ℕ → ℝ} {N j : ℕ} {κ : ℝ → ℝ} (hn : 0 < n)
    (h0 : 0 < x 0) (hx : ∀ j < N, x j < x (j + 1)) (hj : j < N)
    (hκ : ∀ j < N, ∀ r ∈ Ioo (x j) (x (j + 1)), κ r = k j) (hr : r ∈ Ioo (x j) (x (j + 1))) :
    ∫ s in x 0..r, κ s * s ^ (-(2 / n) - 1) =
      ∑ i ∈ Finset.range j, ringShare n (x i) (x (i + 1)) * k i + ringShare n (x j) r * k j := by
  have h := (wallStrength_rings (x := fun i => if i ≤ j then x i else r) (k := k) (N := j + 1)
    (κ := κ) hn (by simpa using h0) (fun i hi => ?_) (fun i hi s hs => ?_)).2
  · simp only [wallStrength, zero_le, ite_true, show ¬ j + 1 ≤ j by omega, ite_false,
      Finset.sum_range_succ, le_refl] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp [this.le, Nat.succ_le_of_lt this]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using hx i (h.trans hj)
    · simpa using hr.1
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · simp only [h.le, ite_true, Nat.succ_le_of_lt h] at hs
      exact hκ i (h.trans hj) s hs
    · simp only [le_refl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false] at hs
      exact hκ i hj s ⟨hs.1, hs.2.trans hr.2⟩

section

variable {a b n P : ℝ} {κ σr σt σz v : ℝ → ℝ} {D : Set ℝ}

/-- **C6b (one uniform layer in place of a layer of rings).** Two tubes have the same edges and
carry the same pressure. The first has the ring strengths `k`; the second keeps the rings below
`m` and gives the rings from `m` on, the layer, the one strength `κ̄ = Σ wⱼkⱼ/Σ wⱼ`. Then the two
have the same `W`, the same equivalent creep rate at every radius and the same radial, hoop, axial
and von Mises stress in every ring below the layer. In ring `j` of the layer the first carries
`kⱼ/κ̄` times the von Mises stress of the second. -/
theorem uniform_layer_in_tube {x k : ℕ → ℝ} {N m : ℕ} {κ' σr' σt' σz' v' : ℝ → ℝ} {kbar : ℝ}
    (hn : 0 < n) (hP : 0 < P) (h0 : 0 < x 0) (hx : ∀ j < N, x j < x (j + 1)) (hm : m < N)
    (hk : ∀ j < N, 0 < k j)
    (hbar : kbar = (∑ j ∈ Finset.Ico m N, ringShare n (x j) (x (j + 1)) * k j) /
      ∑ j ∈ Finset.Ico m N, ringShare n (x j) (x (j + 1)))
    (hpos : ∀ r ∈ Icc (x 0) (x N), 0 < κ r) (hpos' : ∀ r ∈ Icc (x 0) (x N), 0 < κ' r)
    (hκ : ∀ j < N, ∀ r ∈ Ioo (x j) (x (j + 1)), κ r = k j)
    (hκ' : ∀ j < N, ∀ r ∈ Ioo (x j) (x (j + 1)), κ' r = if j < m then k j else kbar)
    (hD : D.Countable) (h : IsSteadyTube (x 0) (x N) n P κ D σr σt σz v)
    (h' : IsSteadyTube (x 0) (x N) n P κ' D σr' σt' σz' v') :
    wallStrength (x 0) (x N) n κ = wallStrength (x 0) (x N) n κ' ∧
      (∀ r ∈ Icc (x 0) (x N), (vonMises (σr r) (σt r) (σz r) / κ r) ^ n =
        (vonMises (σr' r) (σt' r) (σz' r) / κ' r) ^ n) ∧
      (∀ j < m, ∀ r ∈ Ioo (x j) (x (j + 1)),
        vonMises (σr r) (σt r) (σz r) = vonMises (σr' r) (σt' r) (σz' r) ∧
          σr r = σr' r ∧ σt r = σt' r ∧ σz r = σz' r) ∧
      ∀ j < N, m ≤ j → ∀ r ∈ Ioo (x j) (x (j + 1)),
        vonMises (σr r) (σt r) (σz r) =
          k j / kbar * vonMises (σr' r) (σt' r) (σz' r) := by
  have hedge := fun j (hj : j ≤ N) => h0.trans_le (monotone_edges hx 0 j j.zero_le hj)
  have hw : ∀ j < N, 0 < ringShare n (x j) (x (j + 1)) := fun j hj =>
    ringShare_pos hn (hedge j hj.le) (hx j hj)
  have hS : 0 < ∑ j ∈ Finset.Ico m N, ringShare n (x j) (x (j + 1)) :=
    Finset.sum_pos (fun j hj => hw j (Finset.mem_Ico.mp hj).2) ⟨m, by simp [hm]⟩
  have hkbar : 0 < kbar := by
    rw [hbar]
    exact div_pos (Finset.sum_pos (fun j hj => mul_pos (hw j (Finset.mem_Ico.mp hj).2)
      (hk j (Finset.mem_Ico.mp hj).2)) ⟨m, by simp [hm]⟩) hS
  obtain ⟨i1, w1⟩ := wallStrength_rings hn h0 hx hκ
  obtain ⟨i2, w2⟩ := wallStrength_rings hn h0 hx hκ'
  have hab : x 0 < x N :=
    (hx 0 (by omega)).trans_le (monotone_edges hx 1 N (by omega) le_rfl)
  have hWW : wallStrength (x 0) (x N) n κ = wallStrength (x 0) (x N) n κ' := by
    rw [w1, w2, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ m.zero_le hm.le,
      ← Finset.sum_Ico_consecutive (fun j => ringShare n (x j) (x (j + 1)) *
        if j < m then k j else kbar) m.zero_le hm.le]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_Ico.mp hj).2]
    · have : ∑ j ∈ Finset.Ico m N, ringShare n (x j) (x (j + 1)) * (if j < m then k j else kbar) =
          ∑ j ∈ Finset.Ico m N, ringShare n (x j) (x (j + 1)) * kbar :=
        Finset.sum_congr rfl fun j hj => by
          rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hj).1)]
      rw [this, ← Finset.sum_mul, hbar, mul_div_cancel₀ _ hS.ne']
  have s1 := h.solution h0 hab hn hP hpos hD i1
  have s2 := h'.solution h0 hab hn hP hpos' hD i2
  have hin : ∀ j < N, ∀ r ∈ Ioo (x j) (x (j + 1)), r ∈ Icc (x 0) (x N) := fun j hj r hr =>
    ⟨(monotone_edges hx 0 j j.zero_le hj.le).trans hr.1.le,
      hr.2.le.trans (monotone_edges hx (j + 1) N hj le_rfl)⟩
  refine ⟨hWW, fun r hr => ?_, fun j hj r hr => ?_, fun j hj hmj r hr => ?_⟩
  · rw [(s1 r hr).2.2.2.1, (s2 r hr).2.2.2.1, hWW]
  · have hr' := hin j (hj.trans hm) r hr
    have he : vonMises (σr r) (σt r) (σz r) = vonMises (σr' r) (σt' r) (σz' r) := by
      rw [(s1 r hr').2.2.1, (s2 r hr').2.2.1, hWW, hκ j (hj.trans hm) r hr,
        hκ' j (hj.trans hm) r hr, ite_eq_left hj]
    have hsr : σr r = σr' r := by
      rw [(s1 r hr').2.2.2.2, (s2 r hr').2.2.2.2, hWW,
        strength_integral_rings hn h0 hx (hj.trans hm) hκ hr,
        strength_integral_rings hn h0 hx (hj.trans hm) hκ' hr, ite_eq_left hj]
      congr 3
      exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_left ((Finset.mem_range.mp hi).trans hj)]
    obtain ⟨z1, l1, -⟩ := s1 r hr'
    obtain ⟨z2, l2, -⟩ := s2 r hr'
    have hst : σt r = σt' r := by
      rw [z1, z2, vonMises_planeStrain l1.le, vonMises_planeStrain l2.le] at he
      have h3 : (0 : ℝ) < √3 / 2 := by positivity
      have := mul_left_cancel₀ h3.ne' he
      linarith
    exact ⟨he, hsr, hst, by rw [z1, z2, hsr, hst]⟩
  · have hr' := hin j hj r hr
    rw [(s1 r hr').2.2.1, (s2 r hr').2.2.1, hWW, hκ j hj r hr, hκ' j hj r hr,
      ite_eq_right (not_lt.mpr hmj)]
    field_simp

/-- **C4a (every factor of the stress ratios at the free surface).** At the outer surface of the
steady tube the hoop stress is the largest principal stress, and any function `G` of the
triaxiality and of the largest principal stress over the von Mises stress has the value
`G(1/√3, 2/√3)`: nothing about the wall enters. -/
theorem IsSteadyTube.free_surface (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) :
    σr b ≤ σt b ∧ σz b ≤ σt b ∧ ∀ G : ℝ → ℝ → ℝ,
      G ((σr b + σt b + σz b) / 3 / vonMises (σr b) (σt b) (σz b))
        (σt b / vonMises (σr b) (σt b) (σz b)) = G (1 / √3) (2 / √3) := by
  obtain ⟨h1, h2, -⟩ := h.solution ha hab hn hP hκ hD hint b ⟨hab.le, le_rfl⟩
  obtain ⟨-, h4, h5⟩ := cylinder_triaxiality h2
  refine ⟨h2.le, by rw [h1]; linarith, fun G => ?_⟩
  rw [h1, h4, h5, h.outer, zero_div, add_zero, add_zero]

/-- **C4b (no such factor is lower inside the wall than at the free surface).** At every radius of
the steady tube the radial stress is not tensile and the hoop stress is the largest principal
stress. The triaxiality is `T = 1/√3 + σr/σe`, at most `1/√3`, and the hoop stress over the von
Mises stress is `T + 1/√3`, so any factor of these two ratios is a function `g` of `T` alone. If `g`
does not rise with the triaxiality on a set that holds `T` and `1/√3`, then `g(T)` is at least
`g(1/√3)`, its value at the free surface. -/
theorem IsSteadyTube.factor_ge_surface (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) {r T : ℝ} (hr : r ∈ Icc a b)
    (hT : T = (σr r + σt r + σz r) / 3 / vonMises (σr r) (σt r) (σz r)) :
    σr r ≤ 0 ∧ σr r < σt r ∧ σz r < σt r ∧
      T = 1 / √3 + σr r / vonMises (σr r) (σt r) (σz r) ∧ T ≤ 1 / √3 ∧
      σt r / vonMises (σr r) (σt r) (σz r) = T + 1 / √3 ∧
      ∀ (S : Set ℝ) (g : ℝ → ℝ), AntitoneOn g S → T ∈ S → 1 / √3 ∈ S → g (1 / √3) ≤ g T := by
  obtain ⟨h1, h2, -, -, h5⟩ := h.solution ha hab hn hP hκ hD hint r hr
  have hW := wallStrength_pos ha hab hκ hint
  have hle : ∫ s in a..r, κ s * s ^ (-(2 / n) - 1) ≤ wallStrength a b n κ := by
    refine intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 ?_ hint
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    exact mul_nonneg (hκ s (Ioc_subset_Icc_self hs)).le
      (Real.rpow_nonneg (ha.le.trans hs.1.le) _)
  have hsr : σr r ≤ 0 := by
    have : P / wallStrength a b n κ * ∫ s in a..r, κ s * s ^ (-(2 / n) - 1) ≤
        P / wallStrength a b n κ * wallStrength a b n κ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    rw [div_mul_cancel₀ _ hW.ne'] at this
    linarith
  obtain ⟨-, h7, h8⟩ := cylinder_triaxiality h2
  rw [← h1] at h7 h8
  rw [← hT] at h7
  have hT1 : T ≤ 1 / √3 := by
    have : σr r / vonMises (σr r) (σt r) (σz r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hsr (Real.sqrt_nonneg _)
    linarith
  exact ⟨hsr, h2, by rw [h1]; linarith, h7, hT1, by rw [h8, h7]; ring,
    fun S g hg hTS h0 => hg hTS h0 hT1⟩

/-- **C4c (the published factors fall with the triaxiality).** As functions of a positive
triaxiality `T`, with the largest principal stress over the von Mises stress `T + 1/√3` as in `C4b`,
none of the factors of Appendix A rises: that of Spindler for `p + 3q/2 ≥ 0`, which is that of Rice
and Tracey for `p = 0` and `q = 1`, that of Cocks and Ashby, the two of Manjoine, that of Wen and Tu
and that of Kim et al. Here `k > 0` is `(n − 1/2)/(n + 1/2)`. -/
theorem published_factors_antitone {p q k : ℝ} (hpq : 0 ≤ p + 3 * q / 2) (hk : 0 < k) :
    AntitoneOn (fun T => spindler p q (T + 1 / √3) T 1) (Ioi 0) ∧
      AntitoneOn (fun T => Real.sinh (2 * k / 3) / Real.sinh (2 * k * T)) (Ioi 0) ∧
      AntitoneOn (fun T : ℝ => 1 / (3 * T)) (Ioi 0) ∧
      AntitoneOn (fun T : ℝ => (2 : ℝ) ^ (1 - 3 * T)) (Ioi 0) ∧
      AntitoneOn (fun T => Real.exp (2 * k / 3 - 2 * k * T)) (Ioi 0) ∧
      AntitoneOn (fun T => 1.609 * Real.exp (-(3 / 2 * T)) + 0.162) (Ioi 0) := by
  refine ⟨fun T _ S _ hTS => ?_, fun T hT S _ hTS => ?_, fun T hT S _ hTS => ?_,
    fun T _ S _ hTS => ?_, fun T _ S _ hTS => ?_, fun T _ S _ hTS => ?_⟩
  · refine Real.exp_le_exp.mpr ?_
    simp only [div_one, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hTS hpq]
  · have hT0 : 0 < T := hT
    refine div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr (by positivity))
      (Real.sinh_pos_iff.mpr (by positivity)) (Real.sinh_le_sinh.mpr ?_)
    exact mul_le_mul_of_nonneg_left hTS (by positivity)
  · have hT0 : 0 < T := hT
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left hTS hk.le]
  · have := Real.exp_le_exp.mpr (show -(3 / 2 * S) ≤ -(3 / 2 * T) by linarith)
    simp only
    linarith

/-- **C7a (the stress ratio within a layer).** In the steady state let the strength not fall from
the radius `r` to the surface. Then

    σr(r)/σe(r) ≤ −(n/√3)·(1 − (r/b)^(2/n)),

with equality if the strength is uniform from `r` to the surface, and with `<` if `r` is inside the
wall and the strength is greater everywhere from `r` to the surface. -/
theorem IsSteadyTube.layer_ratio_le (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) {r : ℝ} (hr : r ∈ Icc a b) :
    ((∀ s ∈ Icc r b, κ r ≤ κ s) →
        σr r / vonMises (σr r) (σt r) (σz r) ≤ -(n / √3) * (1 - (r / b) ^ (2 / n))) ∧
      ((∀ s ∈ Icc r b, κ s = κ r) →
        σr r / vonMises (σr r) (σt r) (σz r) = -(n / √3) * (1 - (r / b) ^ (2 / n))) ∧
      (r < b → (∀ s ∈ Ioo r b, κ r < κ s) →
        σr r / vonMises (σr r) (σt r) (σz r) < -(n / √3) * (1 - (r / b) ^ (2 / n))) := by
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := ha.trans_le hr.1
  have hb0 : 0 < b := ha.trans hab
  have hW := wallStrength_pos ha hab hκ hint
  have hk := hκ r hr
  obtain ⟨-, -, he, -, hs⟩ := h.solution ha hab hn hP hκ hD hint r hr
  have hx : 0 < r ^ (-(2 / n)) := Real.rpow_pos_of_pos hr0 _
  have iL : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a r :=
    hint.mono_set (by
      rw [uIcc_of_le hr.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc_right hr.2)
  have iR : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume r b :=
    hint.mono_set (by
      rw [uIcc_of_le hr.2, uIcc_of_le hab.le]
      exact Icc_subset_Icc_left hr.1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals iL iR
  set J := ∫ s in r..b, κ s * s ^ (-(2 / n) - 1) with hJ
  have hratio : σr r / vonMises (σr r) (σt r) (σz r) =
      -(2 / √3) * (J / (κ r * r ^ (-(2 / n)))) := by
    have hs' : σr r = -(P / wallStrength a b n κ) * J := by
      rw [hs, eq_sub_of_add_eq hsplit]
      change -P + P / wallStrength a b n κ * (wallStrength a b n κ - J) = _
      field_simp
      ring
    rw [he, hs']
    field_simp
  have hplain : ∫ s in r..b, κ r * s ^ (-(2 / n) - 1) =
      κ r * (n / 2 * (r ^ (-(2 / n)) - b ^ (-(2 / n)))) := by
    rw [intervalIntegral.integral_const_mul, ring_weight hr0 hr.2 hn]
  have hval : -(2 / √3) * (κ r * (n / 2 * (r ^ (-(2 / n)) - b ^ (-(2 / n)))) /
      (κ r * r ^ (-(2 / n)))) = -(n / √3) * (1 - (r / b) ^ (2 / n)) := by
    have : (r / b) ^ (2 / n) = b ^ (-(2 / n)) / r ^ (-(2 / n)) := by
      rw [Real.div_rpow hr0.le hb0.le, Real.rpow_neg hb0.le, Real.rpow_neg hr0.le]
      field_simp
    rw [this]
    field_simp
  have iC : IntervalIntegrable (fun s => κ r * s ^ (-(2 / n) - 1)) volume r b := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    rw [uIcc_of_le hr.2] at hs
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
      (Or.inl (hr0.trans_le hs.1).ne'))).continuousWithinAt
  refine ⟨?_, ?_, ?_⟩
  · intro hup
    have hle : κ r * (n / 2 * (r ^ (-(2 / n)) - b ^ (-(2 / n)))) ≤ J := by
      rw [← hplain]
      exact intervalIntegral.integral_mono_on hr.2 iC iR fun s hs =>
        mul_le_mul_of_nonneg_right (hup s hs) (Real.rpow_nonneg (hr0.le.trans hs.1) _)
    rw [hratio, ← hval]
    exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hle (by positivity))
      (neg_nonpos.mpr (by positivity))
  · intro heq
    have hJ' : J = κ r * (n / 2 * (r ^ (-(2 / n)) - b ^ (-(2 / n)))) := by
      rw [← hplain, hJ]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hr.2] at hs
      simp only [heq s hs]
    rw [hratio, hJ', hval]
  · intro hrb hup
    have hlt : κ r * (n / 2 * (r ^ (-(2 / n)) - b ^ (-(2 / n)))) < J := by
      rw [← hplain, ← sub_pos, hJ, ← intervalIntegral.integral_sub iR iC]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (iR.sub iC) (fun s hs => ?_) hrb
      have := mul_lt_mul_of_pos_right (hup s hs)
        (Real.rpow_pos_of_pos (hr0.trans hs.1) (-(2 / n) - 1))
      linarith
    rw [hratio, ← hval]
    exact mul_lt_mul_of_neg_left (div_lt_div_of_pos_right hlt (by positivity))
      (neg_neg_of_pos (by positivity))

/-- The rate of creep damage at the outer surface: the equivalent creep rate over the uniaxial
ductility `d` times a factor `G` of the triaxiality and of the largest principal stress ratio. -/
noncomputable def surfaceDamageRate (b n d : ℝ) (G : ℝ → ℝ → ℝ) (κ σr σt σz : ℝ → ℝ) : ℝ :=
  (vonMises (σr b) (σt b) (σz b) / κ b) ^ n /
    (d * G ((σr b + σt b + σz b) / 3 / vonMises (σr b) (σt b) (σz b))
      (σt b / vonMises (σr b) (σt b) (σz b)))

/-- **C8 (damage at the surface, with and without a layer).** Two tubes have the same radii and
the same pressure. The first has the creep strength `κ` and the surface ductility `d`; the
second, without a layer, has `κ₀` and the ductility `f·d`. With any multiaxial factor `G` that is
positive at the free surface, the times to reach the damage `ω` at the surface in the steady
state are in the ratio `(1/f)·(W/W₀)ⁿ`. -/
theorem surface_damage_time_ratio {κ₀ σr₀ σt₀ σz₀ v₀ : ℝ → ℝ} {d f ω : ℝ} {G : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P) (hd : 0 < d) (hf : 0 < f) (hω : 0 < ω)
    (hG : 0 < G (1 / √3) (2 / √3)) (hκ : ∀ r ∈ Icc a b, 0 < κ r)
    (hκ₀ : ∀ r ∈ Icc a b, 0 < κ₀ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (hint₀ : IntervalIntegrable (fun s => κ₀ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v)
    (h₀ : IsSteadyTube a b n P κ₀ D σr₀ σt₀ σz₀ v₀) :
    ω / surfaceDamageRate b n d G κ σr σt σz /
        (ω / surfaceDamageRate b n (f * d) G κ₀ σr₀ σt₀ σz₀) =
      1 / f * (wallStrength a b n κ / wallStrength a b n κ₀) ^ n := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hb0 : 0 < b := ha.trans hab
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hW := wallStrength_pos ha hab hκ hint
  have hW₀ := wallStrength_pos ha hab hκ₀ hint₀
  unfold surfaceDamageRate
  rw [(h.free_surface ha hab hn hP hκ hD hint).2.2 G,
    (h₀.free_surface ha hab hn hP hκ₀ hD hint₀).2.2 G,
    (h.solution ha hab hn hP hκ hD hint b hb).2.2.2.1,
    (h₀.solution ha hab hn hP hκ₀ hD hint₀ b hb).2.2.2.1,
    Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) hW.le, Real.mul_rpow (by norm_num) hW₀.le,
    Real.div_rpow hW.le hW₀.le]
  have e1 := Real.rpow_pos_of_pos hW n
  have e2 := Real.rpow_pos_of_pos hW₀ n
  have e3 := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) n
  have e4 := Real.rpow_pos_of_pos (mul_pos h3 hP) n
  field_simp

end

end Part4
