module

public import CrackLife.CreepPower
public import CrackLifeNotes.Triangle

/-!
# A mesh of triangles and a stress in equilibrium

The program for the bounds of the creep power gives a stress that is linear in each triangle. This
file proves that such a stress is in equilibrium in the sense of `Balances`, if it meets
the conditions that the program checks.

* `Mesh`, `Side`, `Kind`: a mesh in plane strain, in plane stress or of a body of revolution.
* `Mesh.Moves`, `Mesh.motions`: the velocities that the supports and the cracks allow.
* `Mesh.Balanced`, `Mesh.stressAt`: the conditions of the program, and its stress.
* `Mesh.balances`: the power of this stress is that of the loads in every motion.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-! ## The mesh -/

/-- The points on the three sides of a triangle, counterclockwise. Side `k` is opposite to
corner `k`. -/
def pt : Fin 3 → ℝ → ℝ × ℝ
  | 0, t => (1 - t, t)
  | 1, t => (0, 1 - t)
  | 2, t => (t, 0)

theorem pt_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pt k t ∈ simplex := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases k <;> refine ⟨?_, ?_, ?_⟩ <;> simp [pt] <;> linarith

theorem pt_cont (k : Fin 3) : Continuous (pt k) := by
  fin_cases k
  · exact (continuous_const.sub continuous_id).prodMk continuous_id
  · exact continuous_const.prodMk (continuous_const.sub continuous_id)
  · exact continuous_id.prodMk continuous_const

/-- What acts on a side of the outer boundary in one of the two directions: a given traction, a
support, or a grip that moves as one. `G` are the grips. -/
inductive Side (G : Type*)
  /-- a given traction acts on the side, which can be zero -/
  | free
  /-- a support holds the side -/
  | held
  /-- the side moves with the grip `g` -/
  | tied (g : G)
deriving DecidableEq

/-- Plane strain, plane stress, or a body of revolution, whose first coordinate is the radius. -/
inductive Kind
  /-- plane strain -/
  | strain
  /-- plane stress -/
  | stress
  /-- a body of revolution -/
  | round

/-- A mesh: triangles `i`, and how their sides are joined, held and loaded. A side is a pair of a
triangle and the number of the opposite corner. -/
structure Mesh (I G : Type*) where
  /-- coordinates of the corners: triangle, corner, direction -/
  p : I → Fin 3 → Fin 2 → ℝ
  /-- plane strain, plane stress or a body of revolution -/
  kind : Kind
  /-- the sides that two triangles share, and the other triangle's name for the same side -/
  shared : Finset (I × Fin 3)
  /-- the other triangle's name for a shared side. It has no sense for a side that is not shared -/
  mate : I × Fin 3 → I × Fin 3
  /-- the other name is that of a shared side too -/
  mate_shared : ∀ h ∈ shared, mate h ∈ shared
  /-- a shared side has two names -/
  mate_mate : ∀ h ∈ shared, mate (mate h) = h
  /-- the two names differ -/
  mate_ne : ∀ h ∈ shared, mate h ≠ h
  /-- what acts on the outer sides in each direction -/
  state : I × Fin 3 → Fin 2 → Side G
  /-- a given traction times the length of the side, and times the circumference in a body of
  revolution -/
  given : I × Fin 3 → Fin 2 → ℝ → ℝ
  /-- the force on each grip -/
  force : G → ℝ

namespace Mesh
variable {I G : Type*} (M : Mesh I G)

/-- The outward normal of side `k` of triangle `i`, as long as the side. -/
def normal (i : I) (k : Fin 3) : Fin 2 → ℝ :=
  ![M.p i (k + 2) 1 - M.p i (k + 1) 1, -(M.p i (k + 2) 0 - M.p i (k + 1) 0)]

/-- Twice the area of triangle `i`, positive if its corners are counterclockwise. -/
def det (i : I) : ℝ := (M.p i 1 0 - M.p i 0 0) * (M.p i 2 1 - M.p i 0 1)
  - (M.p i 1 1 - M.p i 0 1) * (M.p i 2 0 - M.p i 0 0)

/-- The radius at a corner, and 1 in a plane body. -/
def rad (i : I) (k : Fin 3) : ℝ := match M.kind with | .round => M.p i k 0 | _ => 1

/-- The radius as a function of the place, and 1 in a plane body. -/
def radius (i : I) (x : ℝ × ℝ) : ℝ := aff (M.rad i) x

/-- The circumference for the radius 1, or the thickness 1 of a plane body. -/
def turn : ℝ := match M.kind with | .round => 2 * Real.pi | _ => 1

/-- The volume of the body. A point is a triangle and a place in it. A triangle with its corners in
the clockwise order has no volume here. -/
def vol [Fintype I] [MeasurableSpace I] : Measure (I × (ℝ × ℝ)) :=
  ∑ i, ((volume.restrict simplex).withDensity
    fun x => ((M.det i * (M.turn * M.radius i x)).toNNReal : ENNReal)).map (Prod.mk i)

/-- A stress or a strain rate with the parts `m` in the plane and the part `z` in the third
direction. -/
def flat (m : Fin 2 → Fin 2 → ℝ) (z : ℝ) : Tensor := WithLp.toLp 2 fun i =>
  ![![m 0 0, m 0 1, 0], ![m 1 0, m 1 1, 0], ![0, 0, z]] i.1 i.2

/-! ## The motions -/

/-- Velocities of the body. They are continuous and, inside each triangle, differentiable. Their
derivatives `u` and `v` along two sides of the triangle may be unbounded at a corner, as at a crack
tip, if they can be integrated. -/
structure Moves where
  /-- the velocity: triangle, direction, place in the triangle -/
  V : I → Fin 2 → ℝ × ℝ → ℝ
  /-- its derivative along the side from corner 0 to corner 1 -/
  u : I → Fin 2 → ℝ × ℝ → ℝ
  /-- its derivative along the side from corner 0 to corner 2 -/
  v : I → Fin 2 → ℝ × ℝ → ℝ
  /-- the speed of each grip in its direction -/
  speed : G → ℝ
  /-- the velocity is continuous in each triangle -/
  cont : ∀ i d, ContinuousOn (V i d) simplex
  /-- `u` is the derivative inside each triangle -/
  du : ∀ i d, ∀ x ∈ inside, HasDerivAt (fun s => V i d (s, x.2)) (u i d x) x.1
  /-- `v` is the derivative inside each triangle -/
  dv : ∀ i d, ∀ x ∈ inside, HasDerivAt (fun s => V i d (x.1, s)) (v i d x) x.2
  /-- `u` can be integrated -/
  iu : ∀ i d, IntegrableOn (u i d) simplex
  /-- `v` can be integrated -/
  iv : ∀ i d, IntegrableOn (v i d) simplex
  /-- two triangles move alike on a side that they share -/
  joined : ∀ h ∈ M.shared, ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
    V (M.mate h).1 d (pt (M.mate h).2 (1 - t)) = V h.1 d (pt h.2 t)
  /-- a side on a support does not move -/
  held : ∀ h ∉ M.shared, ∀ d, M.state h d = .held → ∀ t ∈ Icc (0 : ℝ) 1, V h.1 d (pt h.2 t) = 0
  /-- a side on a grip moves with the grip -/
  tied : ∀ h ∉ M.shared, ∀ d g, M.state h d = .tied g →
    ∀ t ∈ Icc (0 : ℝ) 1, V h.1 d (pt h.2 t) = speed g

variable {M}

/-- The derivative of the velocity `d` along the direction `e` of space. It is 0 in a triangle
without an area. -/
def Moves.grad (W : M.Moves) (i : I) (x : ℝ × ℝ) (d e : Fin 2) : ℝ :=
  -(W.u i d x * M.normal i 1 e + W.v i d x * M.normal i 2 e) / M.det i

/-- The strain rate in the third direction: none in plane strain, any in plane stress, and that of
the circumference in a body of revolution. -/
def Moves.third (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ) (x : I × (ℝ × ℝ)) : ℝ :=
  match M.kind with
  | .strain => 0
  | .stress => free x
  | .round => W.V x.1 0 x.2 / M.radius x.1 x.2

section Motions
variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- The power of the loads. -/
def Moves.load (W : M.Moves) : ℝ :=
  (∑ d, ∑ h ∈ M.sharedᶜ, if M.state h d = .free then
    ∫ t in (0 : ℝ)..1, M.given h d t * W.V h.1 d (pt h.2 t) else 0) + ∑ g, M.force g * W.speed g

/-- Strain rates and power of the loads of a velocity field. -/
def Moves.motion (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ) : Motion (I × (ℝ × ℝ)) Tensor where
  rate x := flat (fun d e => (W.grad x.1 x.2 d e + W.grad x.1 x.2 e d) / 2) (W.third free x)
  load := W.load

end Motions

variable (M) in
/-- All motions that the supports and the cracks allow. -/
def motions [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] :
    Set (Motion (I × (ℝ × ℝ)) Tensor) :=
  {m | ∃ (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ), m = W.motion free}

/-! ## The stress of the program -/

/-- A stress that is linear in each triangle, by its values `P i d e k` at the corners `k`. In a
body of revolution `P` is the stress times the radius. -/
abbrev Field (I : Type*) := I → Fin 2 → Fin 2 → Fin 3 → ℝ

/-- Traction times length of the side. -/
def traction (M : Mesh I G) (P : Field I) (h : I × Fin 3) (d : Fin 2) (t : ℝ) : ℝ :=
  ∑ e, aff (P h.1 d e) (pt h.2 t) * M.normal h.1 h.2 e

/-- The divergence of `P`, times twice the area. -/
def source (M : Mesh I G) (P : Field I) (i : I) (d : Fin 2) : ℝ :=
  -∑ e, (M.normal i 1 e * (P i d e 1 - P i d e 0) + M.normal i 2 e * (P i d e 2 - P i d e 0))

/-- **Equilibrium as the program checks it.** No force is missing inside a triangle, tractions are
opposite on the two sides of a shared side, and the loads are met on the outer sides. In a body of
revolution the first equation inside a triangle gives the hoop stress instead. -/
structure Balanced [Fintype I] [DecidableEq I] [DecidableEq G] (M : Mesh I G) (P : Field I) :
    Prop where
  /-- the shear stresses are equal -/
  symm : ∀ i k, P i 0 1 k = P i 1 0 k
  /-- equilibrium inside a triangle in the direction 0, except in a body of revolution -/
  first : M.kind ≠ .round → ∀ i, M.source P i 0 = 0
  /-- equilibrium inside a triangle in the direction 1 -/
  second : ∀ i, M.source P i 1 = 0
  /-- equal and opposite tractions on a shared side -/
  across : ∀ h ∈ M.shared, ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
    M.traction P (M.mate h) d (1 - t) = -M.traction P h d t
  /-- the given traction on a free side -/
  given : ∀ h ∉ M.shared, ∀ d, M.state h d = .free →
    ∀ t ∈ Icc (0 : ℝ) 1, M.turn * M.traction P h d t = M.given h d t
  /-- the tractions on the sides of a grip add up to its force -/
  force : ∀ g, ∑ d, ∑ h ∈ M.sharedᶜ with M.state h d = .tied g,
    ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t = M.force g

/-- The stress of the field `P`. In plane strain the third part is the mean of the other two, which
gives the lowest creep power. In a body of revolution it is the hoop stress. -/
def stressAt (M : Mesh I G) (P : Field I) (x : I × (ℝ × ℝ)) : Tensor :=
  flat (fun d e => aff (P x.1 d e) x.2 / M.radius x.1 x.2)
    (match M.kind with
      | .strain => (aff (P x.1 0 0) x.2 + aff (P x.1 1 1) x.2) / 2 / M.radius x.1 x.2
      | .stress => 0
      | .round => M.source P x.1 0 / M.det x.1)

theorem inner_flat (s e : Fin 2 → Fin 2 → ℝ) (a b : ℝ) :
    inner ℝ (flat s a) (flat e b)
      = s 0 0 * e 0 0 + s 0 1 * e 0 1 + s 1 0 * e 1 0 + s 1 1 * e 1 1 + a * b := by
  simp [PiLp.inner_apply, flat, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

/-- The normals of the three sides add up to zero. -/
theorem normal_sum (i : I) (e : Fin 2) :
    M.normal i 0 e = -(M.normal i 1 e) + -(M.normal i 2 e) := by
  fin_cases e <;> simp [normal]

theorem radius_pos (hr : ∀ i k, 0 < M.rad i k) (i : I) {x : ℝ × ℝ} (hx : x ∈ simplex) :
    0 < M.radius i x := aff_pos (hr i) hx

theorem radius_cont (i : I) : Continuous (M.radius i) := aff_cont _

theorem turn_pos : 0 < M.turn := by
  unfold turn
  split <;> positivity

/-! ## Integrals over the body -/

theorem density_cont (i : I) : Continuous fun x => M.det i * (M.turn * M.radius i x) :=
  continuous_const.mul (continuous_const.mul (radius_cont i))

/-- An integral over the body is the sum of those over the triangles. -/
theorem integral_vol [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) {f : I × (ℝ × ℝ) → ℝ}
    (hf : ∀ i, IntegrableOn (fun x => M.det i * (M.turn * M.radius i x) * f (i, x)) simplex) :
    Integrable f M.vol ∧
      ∫ x, f x ∂M.vol = ∑ i, ∫ x in simplex, M.det i * (M.turn * M.radius i x) * f (i, x) := by
  have m : ∀ i, Measurable fun x => (M.det i * (M.turn * M.radius i x)).toNNReal := fun i =>
    (density_cont i).measurable.real_toNNReal
  have e : ∀ i, EqOn (fun x => (M.det i * (M.turn * M.radius i x)).toNNReal • f (i, x))
      (fun x => M.det i * (M.turn * M.radius i x) * f (i, x)) simplex := fun i x hx => by
    have := radius_pos hr i hx
    have := hd i
    have := turn_pos (M := M)
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [Real.coe_toNNReal _ (by positivity)]
  have each : ∀ i, Integrable f (((volume.restrict simplex).withDensity
      fun x => ((M.det i * (M.turn * M.radius i x)).toNNReal : ENNReal)).map (Prod.mk i)) :=
    fun i => by
      rw [(measurableEmbedding_prodMk_left i).integrable_map_iff,
        integrable_withDensity_iff_integrable_smul (m i)]
      exact (hf i).congr_fun (e i).symm simplex_closed.measurableSet
  constructor
  · rw [vol, integrable_finsetSum_measure]
    exact fun i _ => each i
  · rw [vol, integral_finsetSum_measure fun i _ => each i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(measurableEmbedding_prodMk_left i).integral_map,
      integral_withDensity_eq_integral_smul (m i)]
    exact setIntegral_congr_fun simplex_closed.measurableSet (e i)

/-! ## The power of the stress -/

theorem traction_cont (P : Field I) (h : I × Fin 3) (d : Fin 2) :
    Continuous (M.traction P h d) := by
  unfold traction
  exact continuous_finsetSum _ fun e _ => ((aff_cont _).comp (pt_cont _)).mul continuous_const

theorem side_cont (W : M.Moves) (h : I × Fin 3) (d : Fin 2) :
    ContinuousOn (fun t => W.V h.1 d (pt h.2 t)) (Icc 0 1) :=
  (W.cont h.1 d).comp (pt_cont _).continuousOn fun _ ht => pt_mem _ ht

section Power
variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- At each point inside a triangle the power of the stress is a sum over the two directions. -/
theorem power_point {P : Field I} (hP : M.Balanced P) (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ)
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) (i : I) {x : ℝ × ℝ} (hx : x ∈ simplex) :
    M.det i * (M.turn * M.radius i x)
        * inner ℝ (M.stressAt P (i, x)) ((W.motion free).rate (i, x))
      = ∑ d, M.turn * (aff (fun k => -∑ e, P i d e k * M.normal i 1 e) x * W.u i d x
          + aff (fun k => -∑ e, P i d e k * M.normal i 2 e) x * W.v i d x
          + M.source P i d * W.V i d x) := by
  have R := radius_pos hr i hx
  have D := hd i
  have s : aff (P i 0 1) x = aff (P i 1 0) x := by simp only [aff, hP.symm]
  -- the third direction takes up what is missing in the direction 0 of a body of revolution
  have third : M.det i * M.radius i x * ((match M.kind with
      | .strain => (aff (P i 0 0) x + aff (P i 1 1) x) / 2 / M.radius i x
      | .stress => 0
      | .round => M.source P i 0 / M.det i) * W.third free (i, x))
        = M.source P i 0 * W.V i 0 x := by
    rcases hk : M.kind
    · simp [Moves.third, hk, hP.first (by simp [hk]) i]
    · simp [hP.first (by simp [hk]) i]
    · simp only [Moves.third, hk]
      field_simp
  have a : ∀ j d, aff (fun k => -∑ e, P i d e k * M.normal i j e) x
      = -(aff (P i d 0) x * M.normal i j 0 + aff (P i d 1) x * M.normal i j 1) := fun j d => by
    simp only [aff, Fin.sum_univ_two]
    ring
  have e : ∀ S z y : ℝ, M.det i * (M.turn * M.radius i x) * (S + z * y)
      = M.turn * (M.det i * M.radius i x * S + M.det i * M.radius i x * (z * y)) := by
    intros
    ring
  rw [stressAt, Moves.motion, inner_flat, e, third]
  simp only [a]
  simp only [Fin.sum_univ_two, Moves.grad, hP.second i, s]
  field_simp
  ring

/-- The power of the stress in one triangle is that of the tractions on its three sides. -/
theorem power_triangle {P : Field I} (hP : M.Balanced P) (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ)
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) (i : I) :
    IntegrableOn (fun x => M.det i * (M.turn * M.radius i x)
        * inner ℝ (M.stressAt P (i, x)) ((W.motion free).rate (i, x))) simplex ∧
      ∫ x in simplex, M.det i * (M.turn * M.radius i x)
          * inner ℝ (M.stressAt P (i, x)) ((W.motion free).rate (i, x))
        = ∑ d, ∑ k, ∫ t in (0 : ℝ)..1,
          M.turn * M.traction P (i, k) d t * W.V i d (pt k t) := by
  have pw : EqOn (fun x => M.det i * (M.turn * M.radius i x)
      * inner ℝ (M.stressAt P (i, x)) ((W.motion free).rate (i, x))) _ simplex :=
    fun x hx => power_point hP W free hd hr i hx
  have tri := fun d => triangle_work (W.cont i d) (W.du i d) (W.dv i d) (W.iu i d) (W.iv i d)
    (fun k => -∑ e, P i d e k * M.normal i 1 e) (fun k => -∑ e, P i d e k * M.normal i 2 e)
  have src : ∀ d, (-∑ e, P i d e 1 * M.normal i 1 e - -∑ e, P i d e 0 * M.normal i 1 e)
      + (-∑ e, P i d e 2 * M.normal i 2 e - -∑ e, P i d e 0 * M.normal i 2 e)
        = M.source P i d := fun d => by
    simp only [source, Fin.sum_univ_two]
    ring
  simp only [src] at tri
  have int := fun (d : Fin 2) (_ : d ∈ Finset.univ) => (tri d).1.const_mul M.turn
  have tot : IntegrableOn _ simplex := integrable_finsetSum _ int
  refine ⟨tot.congr_fun (fun x hx => (pw hx).symm) simplex_closed.measurableSet, ?_⟩
  rw [setIntegral_congr_fun simplex_closed.measurableSet pw, integral_finsetSum _ int]
  refine Finset.sum_congr rfl fun d _ => ?_
  have a : ∀ (k : Fin 3) (g : ℝ → ℝ),
      (∀ t, g t = M.traction P (i, k) d t * W.V i d (pt k t)) → M.turn * ∫ t in (0 : ℝ)..1, g t
        = ∫ t in (0 : ℝ)..1, M.turn * M.traction P (i, k) d t * W.V i d (pt k t) := by
    intro k g hg
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [hg]
      ring
  rw [integral_const_mul, (tri d).2, Fin.sum_univ_three, mul_add, mul_add]
  congr 1
  · congr 1
    · refine a 0 _ fun t => ?_
      simp only [traction, pt, aff, Fin.sum_univ_two, normal_sum]
      ring
    · refine a 1 _ fun t => ?_
      simp only [traction, pt, aff, Fin.sum_univ_two]
      ring
  · refine a 2 _ fun t => ?_
    simp only [traction, pt, aff, Fin.sum_univ_two]
    ring

omit [Fintype G] in
/-- The power of the tractions on the shared sides is zero. -/
theorem shared_power {P : Field I} (hP : M.Balanced P) (W : M.Moves) (d : Fin 2) :
    ∑ h ∈ M.shared, ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t * W.V h.1 d (pt h.2 t)
      = 0 := by
  refine Finset.sum_involution (fun h _ => M.mate h) (fun h hh => ?_)
    (fun h hh _ => M.mate_ne h hh) (fun h hh => M.mate_shared h hh) fun h hh => M.mate_mate h hh
  have s := intervalIntegral.integral_comp_sub_left
    (fun t => M.turn * M.traction P (M.mate h) d t * W.V (M.mate h).1 d (pt (M.mate h).2 t))
    (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at s
  rw [← s, add_comm, ← eq_neg_iff_add_eq_zero, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [W.joined h hh d t ht, hP.across h hh d t ht]
  ring

/-- On an outer side the traction is given, or the velocity is known. -/
theorem outer_power {P : Field I} (hP : M.Balanced P) (W : M.Moves) (d : Fin 2) {h : I × Fin 3}
    (hh : h ∉ M.shared) :
    ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t * W.V h.1 d (pt h.2 t)
      = (if M.state h d = .free then
          ∫ t in (0 : ℝ)..1, M.given h d t * W.V h.1 d (pt h.2 t) else 0)
        + ∑ g, if M.state h d = .tied g then
          W.speed g * ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t else 0 := by
  have on : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rcases hs : M.state h d with _ | _ | g
  · simp only [ite_true, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [hP.given h hh d hs t (on ▸ ht)]
  · simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
    · simp
    · simp only [W.held h hh d hs t (on ▸ ht), mul_zero]
  · simp only [reduceCtorEq, ite_false, zero_add, Side.tied.injEq, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [W.tied h hh d g hs t (on ▸ ht)]
    ring

/-- **The field that the program computes is in equilibrium** in the sense of `Balances`: in every
motion of the body its power is that of the loads. Nothing is asked of the size or the shape of the
triangles. -/
theorem balances [MeasurableSpace I] [MeasurableSingletonClass I] {P : Field I}
    (hP : M.Balanced P) (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) :
    Balances M.vol M.motions (M.stressAt P) := by
  rintro m ⟨W, free, rfl⟩
  have tri := power_triangle hP W free hd hr
  have all := integral_vol hd hr (f := fun x => inner ℝ (M.stressAt P x) ((W.motion free).rate x))
    fun i => (tri i).1
  refine ⟨all.1, all.2.trans ?_⟩
  rw [Finset.sum_congr rfl fun i _ => (tri i).2, Finset.sum_comm]
  -- only the outer sides are left
  have outer : ∀ d, ∑ i, ∑ k, ∫ t in (0 : ℝ)..1,
      M.turn * M.traction P (i, k) d t * W.V i d (pt k t) = _ := fun d => by
    rw [← Fintype.sum_prod_type (f := fun h : I × Fin 3 => ∫ t in (0 : ℝ)..1,
      M.turn * M.traction P h d t * W.V h.1 d (pt h.2 t)), ← Finset.sum_add_sum_compl M.shared,
      shared_power hP W d, zero_add,
      Finset.sum_congr rfl fun h hh => outer_power hP W d (Finset.mem_compl.1 hh),
      Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun d _ => outer d, Finset.sum_add_distrib]
  change _ = W.load
  unfold Moves.load
  congr 1
  -- the forces of the grips
  have f : ∀ g, M.force g * W.speed g = ∑ d, ∑ h ∈ M.sharedᶜ, if M.state h d = .tied g then
      W.speed g * ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t else 0 := fun g => by
    rw [mul_comm, ← hP.force g]
    simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl fun g _ => f g]
  exact (Finset.sum_congr rfl fun (d : Fin 2) _ => Finset.sum_comm).trans Finset.sum_comm

end Power

end Mesh

end CrackLifeNotes
