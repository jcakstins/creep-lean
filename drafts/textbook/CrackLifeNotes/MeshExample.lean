module

public import CrackLifeNotes.TwoValues

/-!
# Cases with numbers for a mesh

Each body consists of two triangles, and its exact stress is uniform or known.

* `square`, `square_power`: a square under uniform tension in plane stress.
* `Example.plate`, `Example.two_sides_plane_applied`: the same square in plane strain.
* `hoop`, `hoop_power`, `Example.two_sides_ring_applied`: a ring under tension along its axis.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-! ## Norms of the tensors in these cases -/

/-- The norm of a tensor without shear across the plane. -/
theorem norm_flat (m : Fin 2 → Fin 2 → ℝ) (z : ℝ) : ‖Mesh.flat m z‖
    = √(m 0 0 ^ 2 + m 0 1 ^ 2 + m 1 0 ^ 2 + m 1 1 ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, Mesh.flat]
  ring

/-- The deviator of a tensor without shear across the plane. -/
theorem dev_flat (m : Fin 2 → Fin 2 → ℝ) (z : ℝ) : dev (Mesh.flat m z)
    = Mesh.flat (fun d e => m d e - if d = e then (m 0 0 + m 1 1 + z) / 3 else 0)
      (z - (m 0 0 + m 1 1 + z) / 3) := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [dev, trace, Mesh.flat]

/-- The equivalent stress of the tension 1 with the stress `z` across the plane. -/
theorem mises_pull (z : ℝ) :
    mises (Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) z) = √(1 - z + z ^ 2) := by
  rw [mises, dev_flat, norm_flat, ← Real.sqrt_mul (by norm_num)]
  congr 1
  simp
  ring

/-- The norm of the strain rate of uniform stretching at the rate 1. -/
theorem norm_stretched :
    ‖Mesh.flat (fun d e => if d = e then ![-1 / 2, 1] d else 0) (-1 / 2)‖ = √(3 / 2) := by
  rw [norm_flat]
  congr 1
  simp
  norm_num

/-! ## A square under uniform tension -/

/-- The unit square in plane stress, cut into two triangles. The lower side is held in the
direction 1, and the traction 1 pulls on the upper side. -/
def square : Mesh (Fin 2) Empty where
  p := ![![![0, 0], ![1, 0], ![1, 1]], ![![0, 0], ![1, 1], ![0, 1]]]
  kind := .stress
  shared := {(0, 1), (1, 2)}
  mate h := if h = (0, 1) then (1, 2) else (0, 1)
  mate_shared := by decide
  mate_mate := by decide
  mate_ne := by decide
  state h d := if h = (0, 2) ∧ d = 1 then .held else .free
  given h d _ := if h = (1, 0) ∧ d = 1 then 1 else 0
  force := Empty.elim

/-- Uniform tension 1. -/
def pull : Mesh.Field (Fin 2) := fun _ d e _ => if d = 1 ∧ e = 1 then 1 else 0

/-- Uniform stretching at the rate 1, with the contraction that keeps the volume. -/
def pulling : square.Moves where
  V i d x := ![-1 / 2, 1] d * aff (fun k => square.p i k d) x
  u i d _ := ![-1 / 2, 1] d * (square.p i 1 d - square.p i 0 d)
  v i d _ := ![-1 / 2, 1] d * (square.p i 2 d - square.p i 0 d)
  speed := Empty.elim
  cont i d := (continuous_const.mul (aff_cont _)).continuousOn
  du _ _ x _ := (aff_fst _ x).const_mul _
  dv _ _ x _ := (aff_snd _ x).const_mul _
  iu _ _ := continuousOn_const.integrableOn_compact simplex_compact
  iv _ _ := continuousOn_const.integrableOn_compact simplex_compact
  joined h hh d t _ := by
    simp only [square, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;> simp [square, pt, aff]
  held h hh d hs t _ := by
    by_cases c : h = (0, 2) ∧ d = 1
    · obtain ⟨rfl, rfl⟩ := c
      simp [square, pt, aff]
    · simp [square, c] at hs
  tied _ _ _ g := g.elim

theorem pull_balanced : square.Balanced pull where
  symm _ _ := by simp [pull]
  first _ i := by simp [Mesh.source, pull]
  second i := by simp [Mesh.source, pull]
  across h hh d t _ := by
    simp only [square, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;>
      simp [Mesh.traction, Mesh.normal, square, pull, pt, aff, Fin.sum_univ_two]
  given h hh d hs t _ := by
    obtain ⟨i, k⟩ := h
    fin_cases i <;> fin_cases k <;> fin_cases d <;>
      simp [Mesh.traction, Mesh.normal, Mesh.turn, square, pull, pt, aff, Fin.sum_univ_two]
        at hh hs ⊢
  force g := g.elim

/-- For `A = 1` and `n = 3` both values of the square are `1/4`, which is the exact creep power. -/
theorem square_power : creepPower square.vol (norton 1 3) square.motions = 1 / 4 := by
  have det : ∀ i, square.det i = 1 := fun i => by fin_cases i <;> simp [Mesh.det, square]
  have h := Mesh.two_sides_plane (M := square) (A := 1) (n := 3) one_pos (by norm_num)
    (by simp [square]) pull_balanced
    (fun i => by
      rw [det]
      exact one_pos)
    (subset_refl _) (m := pulling.motion fun _ => -1 / 2) ⟨pulling, _, rfl⟩
    (e := fun _ _ => Mesh.flat (fun d e => if d = e then ![-1 / 2, 1] d else 0) (-1 / 2))
    (fun i x _ => by
      rw [← Finset.sum_smul, share_sum, one_smul]
      simp only [Mesh.Moves.motion, Mesh.Moves.grad, det]
      congr 1
      funext d e
      fin_cases i <;> fin_cases d <;> fin_cases e <;> simp [pulling, square, Mesh.normal])
    (fun _ _ => by
      simp [trace, Mesh.flat]
      norm_num)
  have load : (pulling.motion fun _ => -1 / 2).load = 1 := by
    change pulling.load = 1
    unfold Mesh.Moves.load
    rw [show square.sharedᶜ = {(0, 0), (0, 2), (1, 0), (1, 1)} by decide]
    simp [Fin.sum_univ_two, square, pulling, pt, aff]
  have d : dissipation 1 3 (Mesh.flat (fun d e => if d = e then ![-1 / 2, 1] d else 0) (-1 / 2))
      = 3 / 4 := by
    rw [dissipation, norm_stretched, ← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num]
    norm_num
  have s : ∀ i k, norton 1 3 (square.stressAt pull (i, corner k)) = 1 / 4 := fun i k => by
    have e : square.stressAt pull (i, corner k)
        = Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) 0 := by
      simp only [Mesh.stressAt, Mesh.radius, aff_corner]
      congr 1
      funext d e
      simp [pull, Mesh.rad, square]
    rw [e, norton, mises_pull]
    norm_num
  simp only [load, d, s, det] at h
  norm_num at h
  exact le_antisymm h.2 h.1

/-! ## The same square in plane strain -/

/-- The square of `square_power` in plane strain: the strain in the third direction is prevented. -/
def Example.plate : Mesh (Fin 2) Empty := { square with kind := .strain }

/-- Uniform stretching of this square at the rate `e`. The contraction that keeps the volume is all
in the first direction. -/
def Example.stretching (e : ℝ) : Example.plate.Moves where
  V i d x := ![-e, e] d * aff (fun k => square.p i k d) x
  u i d _ := ![-e, e] d * (square.p i 1 d - square.p i 0 d)
  v i d _ := ![-e, e] d * (square.p i 2 d - square.p i 0 d)
  speed := Empty.elim
  cont i d := (continuous_const.mul (aff_cont _)).continuousOn
  du _ _ x _ := (aff_fst _ x).const_mul _
  dv _ _ x _ := (aff_snd _ x).const_mul _
  iu _ _ := continuousOn_const.integrableOn_compact simplex_compact
  iv _ _ := continuousOn_const.integrableOn_compact simplex_compact
  joined h hh d t _ := by
    simp only [Example.plate, square, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;> simp [Example.plate, square, pt, aff]
  held h hh d hs t _ := by
    by_cases c : h = (0, 2) ∧ d = 1
    · obtain ⟨rfl, rfl⟩ := c
      simp [square, pt, aff]
    · simp [Example.plate, square, c] at hs
  tied _ _ _ g := g.elim

theorem Example.plate_balanced : Example.plate.Balanced pull where
  symm _ _ := by simp [pull]
  first _ i := by simp [Mesh.source, pull]
  second i := by simp [Mesh.source, pull]
  across := pull_balanced.across
  given h hh d hs t ht :=
    (congrArg (· * _) (rfl : Example.plate.turn = square.turn)).trans
      (pull_balanced.given h hh d hs t ht)
  force g := g.elim

/-- The unit square under the tension 1 in plane strain, with `A = 1` and `n = 3`. The stress across
the plane is 1/2. Both values are 9/64, which is the exact creep power and 9/16 of that in plane
stress. -/
theorem Example.two_sides_plane_applied :
    creepPower Example.plate.vol (norton 1 3) Example.plate.motions = 9 / 64 := by
  have det : ∀ i, Example.plate.det i = 1 := fun i => by
    fin_cases i <;> simp [Mesh.det, Example.plate, square]
  have h := Mesh.two_sides_plane (M := Example.plate) (A := 1) (n := 3) one_pos (by norm_num)
    (by simp [Example.plate]) Example.plate_balanced
    (fun i => by
      rw [det]
      exact one_pos)
    (subset_refl _) (m := (Example.stretching (9 / 16)).motion fun _ => 0) ⟨_, _, rfl⟩
    (e := fun _ _ => Mesh.flat (fun d e => if d = e then ![-(9 / 16), 9 / 16] d else 0) 0)
    (fun i x _ => by
      rw [← Finset.sum_smul, share_sum, one_smul]
      simp only [Mesh.Moves.motion, Mesh.Moves.grad, det]
      congr 1
      funext d e
      fin_cases i <;> fin_cases d <;> fin_cases e <;>
        simp [Example.stretching, Example.plate, square, Mesh.normal])
    (fun _ _ => by simp [trace, Mesh.flat])
  have load : ((Example.stretching (9 / 16)).motion fun _ => 0).load = 9 / 16 := by
    change (Example.stretching (9 / 16)).load = 9 / 16
    unfold Mesh.Moves.load
    rw [show Example.plate.sharedᶜ = {(0, 0), (0, 2), (1, 0), (1, 1)} by decide]
    simp [Fin.sum_univ_two, Example.plate, square, Example.stretching, pt, aff]
  have s4 : √3 ^ 4 = 9 := by
    rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_three]
    norm_num
  have d : dissipation 1 3 (Mesh.flat (fun d e => if d = e then ![-(9 / 16), 9 / 16] d else 0) 0)
      = 27 / 64 := by
    -- the equivalent strain rate is the third power of `√3 / 2`
    have q : √(2 / 3)
        * ‖Mesh.flat (fun d e => if d = e then ![-(9 / 16), 9 / 16] d else 0) 0‖
          = (√3 / 2) ^ 3 := by
      rw [norm_flat, ← Real.sqrt_mul (by norm_num),
        ← Real.sqrt_sq (by positivity : 0 ≤ (√3 / 2) ^ 3)]
      congr 1
      rw [show ((√3 / 2) ^ 3) ^ 2 = √3 ^ 4 * √3 ^ 2 / 64 by ring, s4, Real.sq_sqrt zero_le_three]
      simp
      norm_num
    rw [dissipation, q, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * ((3 + 1) / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
      s4]
    norm_num
  have s : ∀ i k, norton 1 3 (Example.plate.stressAt pull (i, corner k)) = 9 / 64 := fun i k => by
    have e : Example.plate.stressAt pull (i, corner k)
        = Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) (1 / 2) := by
      simp only [Mesh.stressAt, Mesh.radius, aff_corner]
      congr 1
      · funext d e
        simp [pull, Mesh.rad, Example.plate]
      · simp [pull, Mesh.rad, Example.plate]
    rw [e, norton, mises_pull, show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast,
      show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [load, d, s, det] at h
  norm_num at h
  exact le_antisymm h.2 h.1

/-! ## A ring under tension along its axis -/

/-- A ring with the inner radius 3, the outer radius 4 and the height 1, whose section is cut into
two triangles. The lower face is held in the direction of the axis, and the traction 1 pulls on the
upper face. -/
def hoop : Mesh (Fin 2) Empty where
  p := ![![![3, 0], ![4, 0], ![4, 1]], ![![3, 0], ![4, 1], ![3, 1]]]
  kind := .round
  shared := {(0, 1), (1, 2)}
  mate h := if h = (0, 1) then (1, 2) else (0, 1)
  mate_shared := by decide
  mate_mate := by decide
  mate_ne := by decide
  state h d := if h = (0, 2) ∧ d = 1 then .held else .free
  given h d t := if h = (1, 0) ∧ d = 1 then 2 * Real.pi * (4 - t) else 0
  force := Empty.elim

/-- Uniform tension 1 along the axis, times the radius. -/
def draw : Mesh.Field (Fin 2) := fun i d e k => if d = 1 ∧ e = 1 then hoop.p i k 0 else 0

/-- Uniform stretching along the axis at the rate 1, with the contraction that keeps the volume. -/
def drawing : hoop.Moves where
  V i d x := ![-1 / 2, 1] d * aff (fun k => hoop.p i k d) x
  u i d _ := ![-1 / 2, 1] d * (hoop.p i 1 d - hoop.p i 0 d)
  v i d _ := ![-1 / 2, 1] d * (hoop.p i 2 d - hoop.p i 0 d)
  speed := Empty.elim
  cont i d := (continuous_const.mul (aff_cont _)).continuousOn
  du _ _ x _ := (aff_fst _ x).const_mul _
  dv _ _ x _ := (aff_snd _ x).const_mul _
  iu _ _ := continuousOn_const.integrableOn_compact simplex_compact
  iv _ _ := continuousOn_const.integrableOn_compact simplex_compact
  joined h hh d t _ := by
    simp only [hoop, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;> simp [hoop, pt, aff]
  held h hh d hs t _ := by
    by_cases c : h = (0, 2) ∧ d = 1
    · obtain ⟨rfl, rfl⟩ := c
      simp [hoop, pt, aff]
    · simp [hoop, c] at hs
  tied _ _ _ g := g.elim

theorem draw_balanced : hoop.Balanced draw where
  symm _ _ := by simp [draw]
  first h := (h rfl).elim
  second i := by
    fin_cases i
    · simp [Mesh.source, Mesh.normal, draw, hoop, Fin.sum_univ_two]
      norm_num
    · simp [Mesh.source, Mesh.normal, draw, hoop, Fin.sum_univ_two]
  across h hh d t _ := by
    simp only [hoop, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;>
      simp [Mesh.traction, Mesh.normal, hoop, draw, pt, aff, Fin.sum_univ_two] <;> ring
  given h hh d hs t _ := by
    obtain ⟨i, k⟩ := h
    fin_cases i <;> fin_cases k <;> fin_cases d <;>
      simp [Mesh.traction, Mesh.normal, Mesh.turn, hoop, draw, pt, aff, Fin.sum_univ_two]
        at hh hs ⊢
    ring
  force g := g.elim

/-- For `A = 1` and `n = 1` the upper value of the ring is `7π/2`, and the lower one is above
`3π`. -/
theorem hoop_power : 3 * Real.pi ≤ creepPower hoop.vol (norton 1 1) hoop.motions ∧
    creepPower hoop.vol (norton 1 1) hoop.motions ≤ 7 / 2 * Real.pi := by
  have det : ∀ i, hoop.det i = 1 := fun i => by
    fin_cases i <;> simp [Mesh.det, hoop] <;> norm_num
  have rad : ∀ i k, hoop.rad i k = hoop.p i k 0 := fun i k => rfl
  have pos : ∀ i k, 0 < hoop.rad i k := fun i k => by
    rw [rad]
    fin_cases i <;> fin_cases k <;> simp [hoop]
  -- the strain rate is the same everywhere
  set e := Mesh.flat (fun d e => if d = e then ![-1 / 2, 1] d else 0) (-1 / 2) with he
  have rate : ∀ i, ∀ x ∈ simplex, (drawing.motion fun _ => 0).rate (i, x) = e := fun i x hx => by
    have R := Mesh.radius_pos pos i hx
    simp only [Mesh.Moves.motion, Mesh.Moves.grad, det]
    rw [he]
    congr 1
    · funext d e
      fin_cases i <;> fin_cases d <;> fin_cases e <;> simp [drawing, hoop, Mesh.normal] <;>
        norm_num
    · change -1 / 2 * aff (hoop.rad i) x / hoop.radius i x = -1 / 2
      rw [← Mesh.radius]
      field_simp
  have h := Mesh.two_sides_ring (M := hoop) (A := 1) (n := 1) one_pos one_pos draw_balanced
    (fun i => by
      rw [det]
      exact one_pos)
    pos (subset_refl _) (m := drawing.motion fun _ => 0) ⟨drawing, _, rfl⟩
    (c := fun i a b => (hoop.rad i a * hoop.rad i b) • e)
    (fun i x hx => by
      have R : 0 < aff (hoop.rad i) x := Mesh.radius_pos pos i hx
      have : ∑ a, ∑ b, (share a x * share b x) • (hoop.rad i a * hoop.rad i b) • e
          = aff (hoop.rad i) x ^ 2 • e := by
        simp only [smul_smul, ← Finset.sum_smul]
        congr 1
        simp only [aff_share, Fin.sum_univ_three]
        ring
      rw [rate i x hx, this, smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul])
    (fun i x hx => by
      rw [rate i x hx]
      simp [he, trace, Mesh.flat]
      norm_num)
  have load : (drawing.motion fun _ => 0).load = 7 * Real.pi := by
    change drawing.load = _
    unfold Mesh.Moves.load
    rw [show hoop.sharedᶜ = {(0, 0), (0, 2), (1, 0), (1, 1)} by decide]
    have pull : ∫ t in (0 : ℝ)..1, (4 - t) = 7 / 2 := by
      rw [intervalIntegral.integral_sub (by simp) (by simp)]
      simp
      ring
    simp [Fin.sum_univ_two, hoop, drawing, pt, aff, pull]
    ring
  have d : ∀ s : ℝ, 0 ≤ s → dissipation 1 1 (s • e) = s ^ 2 / 2 := fun s hs => by
    rw [dissipation, norm_smul, he, norm_stretched, Real.norm_of_nonneg hs, mul_left_comm,
      ← Real.sqrt_mul (by norm_num), show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.sqrt_one,
      mul_one, show ((1 : ℝ) + 1) / 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
    ring
  have s : ∀ i k, norton 1 1 (hoop.stressAt draw (i, corner k)) = 1 / 2 := fun i k => by
    have p := pos i k
    have e : hoop.stressAt draw (i, corner k)
        = Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) 0 := by
      simp only [Mesh.stressAt, Mesh.radius, aff_corner]
      congr 1
      · funext d e
        by_cases c : d = 1 ∧ e = 1
        · simp only [draw, c, and_self, ite_true]
          rw [← rad]
          field_simp
        · simp [draw, c]
      · simp [hoop, Mesh.source, draw]
    rw [e, norton, mises_pull]
    norm_num
  have w : ∀ i k, hoop.rad i k ^ (-(((1 : ℝ) + 2) / 1)) = (hoop.p i k 0 ^ 3)⁻¹ := fun i k => by
    rw [Real.rpow_neg (pos i k).le, show ((1 : ℝ) + 2) / 1 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, rad]
  have tu : hoop.turn = 2 * Real.pi := rfl
  have di : ∀ i a b, dissipation 1 1 ((hoop.rad i a * hoop.rad i b) • e)
      = (hoop.p i a 0 * hoop.p i b 0) ^ 2 / 2 := fun i a b => by
    rw [d _ (mul_pos (pos i a) (pos i b)).le, rad, rad]
  simp only [load, s, det, di, w, integral_shares, tu] at h
  simp only [rad] at h
  have pi := Real.pi_pos
  constructor
  · refine le_trans ?_ h.1
    simp [Fin.sum_univ_three, Fin.sum_univ_two, hoop]
    nlinarith
  · refine h.2.trans (le_of_eq ?_)
    simp [Fin.sum_univ_three, Fin.sum_univ_two, hoop]
    ring

/-- The ring of `hoop_power` under the tension 1 with `A = 1` and `n = 1`: the two values enclose
the creep power. It is `13π/4` up to `π/4`, which is 8 %. -/
theorem Example.two_sides_ring_applied :
    |creepPower hoop.vol (norton 1 1) hoop.motions - 13 / 4 * Real.pi| ≤ Real.pi / 4 := by
  obtain ⟨a, b⟩ := hoop_power
  rw [abs_le]
  constructor <;> linarith

end CrackLifeNotes
