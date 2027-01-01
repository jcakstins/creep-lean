module

public import CrackLifeNotes.CornerRules
public import CrackLifeNotes.Mesh

/-!
# The two values of the creep power on a mesh

The program divides the body into triangles and computes a stress field and a velocity field. Its
two sums lie on the two sides of the creep power, for every mesh and for every pair of fields that
meets the conditions. Rounding and the code of the program are not part of the proof.

* `Mesh.upper_value`, `Mesh.lower_value`: one value from a stress, one from a motion.
* `Mesh.two_sides_plane`: both values for a plane body.
* `Mesh.two_sides_ring`: both values for a body of revolution with a hole.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

namespace Mesh
variable {I G : Type*} {M : Mesh I G}

/-- What holds in every triangle holds almost everywhere in the body. -/
theorem ae_vol [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {p : I × (ℝ × ℝ) → Prop} (h : ∀ i, ∀ x ∈ simplex, p (i, x)) : ∀ᵐ z ∂M.vol, p z := by
  rw [vol, ae_finsetSum_measure_iff]
  intro i _
  rw [(measurableEmbedding_prodMk_left i).ae_map_iff]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_of_forall_mem simplex_closed.measurableSet (h i))

theorem flat_sum (w : Fin 3 → ℝ) (m : Fin 3 → Fin 2 → Fin 2 → ℝ) (z : Fin 3 → ℝ) :
    flat (fun d e => ∑ k, w k * m k d e) (∑ k, w k * z k) = ∑ k, w k • flat (m k) (z k) := by
  ext ⟨a, b⟩
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, flat]
  fin_cases a <;> fin_cases b <;> simp

/-- The stress of the program in a triangle, by its values at the corners. -/
theorem stress_lin (P : Field I) (hr : ∀ i k, 0 < M.rad i k) (i : I) {x : ℝ × ℝ}
    (hx : x ∈ simplex) : M.stressAt P (i, x)
      = ∑ k, (share k x * M.rad i k / aff (M.rad i) x) • M.stressAt P (i, corner k) := by
  have R := aff_pos (hr i) hx
  have rc : ∀ k, M.radius i (corner k) = M.rad i k := fun k => aff_corner _ k
  have a : ∀ c : Fin 3 → ℝ, aff c x / aff (M.rad i) x
      = ∑ k, share k x * M.rad i k / aff (M.rad i) x * (c k / M.rad i k) := fun c => by
    rw [aff_share c, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hr i k
    field_simp
  simp only [stressAt, rc, aff_corner]
  rw [← flat_sum]
  congr 1
  · funext d e
    exact a _
  · rcases M.kind
    · have := a fun k => (P i 0 0 k + P i 1 1 k) / 2
      rw [← this]
      simp only [radius, aff]
      ring
    · simp
    · simp only
      rw [← Finset.sum_mul, ← Finset.sum_div, ← aff_share, div_self R.ne', one_mul]

/-- An integral over the body is at most the sum of bounds for the triangles. -/
theorem integral_le [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) {f : I × (ℝ × ℝ) → ℝ} {D : I → ℝ}
    (rule : ∀ i, IntegrableOn (fun x => aff (M.rad i) x * f (i, x)) simplex ∧
      ∫ x in simplex, aff (M.rad i) x * f (i, x) ≤ D i) :
    Integrable f M.vol ∧ ∫ x, f x ∂M.vol ≤ ∑ i, M.det i * M.turn * D i := by
  have e : ∀ i x, M.det i * (M.turn * M.radius i x) * f (i, x)
      = M.det i * M.turn * (aff (M.rad i) x * f (i, x)) := fun i x => by
    simp only [radius]
    ring
  have all := integral_vol hd hr (f := f) fun i => by
    simp only [e]
    exact (rule i).1.const_mul _
  refine ⟨all.1, ?_⟩
  rw [all.2]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [e]
  rw [integral_const_mul]
  have := (hd i).le
  have := (turn_pos (M := M)).le
  exact mul_le_mul_of_nonneg_left (rule i).2 (by positivity)

section Values
variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] [MeasurableSpace I]
  [MeasurableSingletonClass I]

/-- **The upper value.** The corner rule for the stress of the program is not below the creep power,
for every mesh and wherever the search for the stress stops. `det i / 6` is a third of the area. -/
theorem upper_value {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) {P : Field I} (hP : M.Balanced P)
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k)
    {K : Set (Motion (I × (ℝ × ℝ)) Tensor)} (hK : K ⊆ M.motions) :
    Integrable (fun x => norton A n (M.stressAt P x)) M.vol ∧ creepPower M.vol (norton A n) K
      ≤ ∑ i, M.det i * M.turn * ∑ k, M.rad i k * norton A n (M.stressAt P (i, corner k)) / 6 := by
  have all := integral_le hd hr (f := fun x => norton A n (M.stressAt P x)) fun i =>
    corner_rule (norton_convex hA hn) (norton_cont (A := A) hn) (hr i) fun x hx =>
      stress_lin P hr i hx
  have b : Balances M.vol K (M.stressAt P) := fun m hm => balances hP hd hr m (hK hm)
  exact ⟨all.1, (creepPower_le (norton_nonneg hA hn.le) b all.1).trans all.2⟩

/-- A lower value from any motion, if `D i` is not below the dissipation in triangle `i`. -/
theorem lower_value {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {P : Field I} (hP : M.Balanced P)
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k)
    {K : Set (Motion (I × (ℝ × ℝ)) Tensor)} (hK : K ⊆ M.motions)
    {m : Motion (I × (ℝ × ℝ)) Tensor} (hm : m ∈ K)
    (keep : ∀ i, ∀ x ∈ simplex, trace (m.rate (i, x)) = 0) {D : I → ℝ}
    (rule : ∀ i,
      IntegrableOn (fun x => aff (M.rad i) x * dissipation A n (m.rate (i, x))) simplex ∧
      ∫ x in simplex, aff (M.rad i) x * dissipation A n (m.rate (i, x)) ≤ D i) :
    m.load - ∑ i, M.det i * M.turn * D i ≤ creepPower M.vol (norton A n) K := by
  have all := integral_le hd hr (f := fun x => dissipation A n (m.rate x)) rule
  have b : Balances M.vol K (M.stressAt P) := fun m hm => balances hP hd hr m (hK hm)
  exact (sub_le_sub_left all.2 _).trans (velocity_bound_ae hA hn hm (ae_vol keep) all.1
    ⟨_, _, b, (upper_value hA.le hn hP hd hr hK).1, rfl⟩)

/-- **The two values for a plane body.** The stress is the field `P` of the program. The velocity is
quadratic in each triangle, so that the strain rates are linear, with the values `e i k` at the
corners. Both values hold for every mesh and for every field that meets the conditions, not only for
the best one. -/
theorem two_sides_plane {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (plane : M.kind ≠ .round)
    {P : Field I} (hP : M.Balanced P) (hd : ∀ i, 0 < M.det i)
    {K : Set (Motion (I × (ℝ × ℝ)) Tensor)} (hK : K ⊆ M.motions)
    {m : Motion (I × (ℝ × ℝ)) Tensor} (hm : m ∈ K) {e : I → Fin 3 → Tensor}
    (lin : ∀ i, ∀ x ∈ simplex, m.rate (i, x) = ∑ k, share k x • e i k)
    (keep : ∀ i k, trace (e i k) = 0) :
    m.load - ∑ i, M.det i * ∑ k, dissipation A n (e i k) / 6 ≤ creepPower M.vol (norton A n) K ∧
      creepPower M.vol (norton A n) K
        ≤ ∑ i, M.det i * ∑ k, norton A n (M.stressAt P (i, corner k)) / 6 := by
  have r1 : ∀ i k, M.rad i k = 1 := fun i k => by
    unfold rad
    rcases h : M.kind <;> first | rfl | exact absurd h plane
  have t1 : M.turn = 1 := by
    unfold turn
    rcases h : M.kind <;> first | rfl | exact absurd h plane
  have hr : ∀ i k, 0 < M.rad i k := fun i k => by
    rw [r1]
    exact one_pos
  have a1 : ∀ i x, aff (M.rad i) x = 1 := fun i x => by
    simp only [aff, r1]
    ring
  constructor
  · have v := lower_value (D := fun i => ∑ k, dissipation A n (e i k) / 6) hA hn hP hd hr hK hm
      (fun i x hx => by
        have h0 := keep i 0
        have h1 := keep i 1
        have h2 := keep i 2
        rw [lin i x hx, Fin.sum_univ_three]
        simp only [trace, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
        linear_combination share 0 x * h0 + share 1 x * h1 + share 2 x * h2)
      fun i => by
        have := corner_rule (dissipation_convex hA hn) (dissipation_cont (A := A) hn) (hr i)
          (s := e i) (F := fun x => m.rate (i, x)) fun x hx => by
            simp only [a1, r1, mul_one, div_one]
            exact lin i x hx
        simpa only [r1, one_mul] using this
    simpa only [t1, mul_one] using v
  · have := (upper_value hA.le hn hP hd hr hK).2
    simpa only [t1, r1, mul_one, one_mul] using this

/-- **The two values for a body of revolution** with a hole, so that the radius is above zero. The
velocity is a quadratic function divided by the radius, so that the strain rates times the square of
the radius are quadratic, with the control values `c i a b`. -/
theorem two_sides_ring {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {P : Field I} (hP : M.Balanced P)
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k)
    {K : Set (Motion (I × (ℝ × ℝ)) Tensor)} (hK : K ⊆ M.motions)
    {m : Motion (I × (ℝ × ℝ)) Tensor} (hm : m ∈ K) {c : I → Fin 3 → Fin 3 → Tensor}
    (quad : ∀ i, ∀ x ∈ simplex,
      m.rate (i, x) = (1 / aff (M.rad i) x ^ 2) • ∑ a, ∑ b, (share a x * share b x) • c i a b)
    (keep : ∀ i, ∀ x ∈ simplex, trace (m.rate (i, x)) = 0) :
    m.load - ∑ i, M.det i * M.turn * (∑ a, ∑ b, ∑ k, dissipation A n (c i a b)
        * M.rad i k ^ (-((n + 2) / n)) * ∫ x in simplex, share a x * share b x * share k x)
      ≤ creepPower M.vol (norton A n) K ∧
      creepPower M.vol (norton A n) K
        ≤ ∑ i, M.det i * M.turn * ∑ k, M.rad i k * norton A n (M.stressAt P (i, corner k)) / 6 :=
  ⟨lower_value hA hn hP hd hr hK hm keep fun i => ring_rule hA hn (hr i) (quad i),
    (upper_value hA.le hn hP hd hr hK).2⟩

end Values

end Mesh

end CrackLifeNotes
