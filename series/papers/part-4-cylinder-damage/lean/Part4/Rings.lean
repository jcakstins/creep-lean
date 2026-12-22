module

public import Part4.Tube

/-!
# Rings, layers and the surface of a graded tube

Consequences of the steady state of `Tube.lean`.

* For a wall of rings `W` is a sum over the rings (`C6a`), and a layer of rings can be replaced
  by one uniform layer (`C6b`).
* Any factor of the stress ratios is one number at the free surface (`C4a`), and the ratio of
  radial to von Mises stress in a layer is bounded by that of a plain wall (`C7a`).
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

section

variable {a b n P : ℝ} {κ σr σt σz v : ℝ → ℝ} {D : Set ℝ}

/-- **C6b (one uniform layer in place of a layer of rings).** Two tubes have the same edges and
carry the same pressure. The first has the ring strengths `k`; the second keeps the rings below
`m` and gives the rings from `m` on, the layer, the one strength `κ̄ = Σ wⱼkⱼ/Σ wⱼ`. Then the two
have the same `W`, the same equivalent creep rate at every radius and the same von Mises stress
in every ring below the layer. In ring `j` of the layer the first carries `kⱼ/κ̄` times the
stress of the second. -/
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
        vonMises (σr r) (σt r) (σz r) = vonMises (σr' r) (σt' r) (σz' r)) ∧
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
    rw [(s1 r hr').2.2.1, (s2 r hr').2.2.1, hWW, hκ j (hj.trans hm) r hr,
      hκ' j (hj.trans hm) r hr, ite_eq_left hj]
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

/-- **C7a (the stress ratio within a layer).** In the steady state let the strength not fall from
the radius `r` to the surface. Then

    σr(r)/σe(r) ≤ −(n/√3)·(1 − (r/b)^(2/n)),

with equality if the strength is uniform from `r` to the surface. -/
theorem IsSteadyTube.layer_ratio_le (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) {r : ℝ} (hr : r ∈ Icc a b) :
    ((∀ s ∈ Icc r b, κ r ≤ κ s) →
        σr r / vonMises (σr r) (σt r) (σz r) ≤ -(n / √3) * (1 - (r / b) ^ (2 / n))) ∧
      ((∀ s ∈ Icc r b, κ s = κ r) →
        σr r / vonMises (σr r) (σt r) (σz r) = -(n / √3) * (1 - (r / b) ^ (2 / n))) := by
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
  constructor
  · intro hup
    have hle : κ r * (n / 2 * (r ^ (-(2 / n)) - b ^ (-(2 / n)))) ≤ J := by
      rw [← hplain]
      refine intervalIntegral.integral_mono_on hr.2 ?_ iR fun s hs =>
        mul_le_mul_of_nonneg_right (hup s hs) (Real.rpow_nonneg (hr0.le.trans hs.1) _)
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      rw [uIcc_of_le hr.2] at hs
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
        (Or.inl (hr0.trans_le hs.1).ne'))).continuousWithinAt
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
