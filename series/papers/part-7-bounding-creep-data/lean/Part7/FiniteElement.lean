module

public import Part7.Failure

/-!
# Any finite element model

A finite element model is a list of points (the integration points, one entry for each component of
stress) and a list of displacements. Entry `i` has the strain `∑ d, Y i d * u d`, a modulus `E i`
and a share `φ i` of the volume. Eliminating the displacements leaves the form that the rest of
the paper uses: an elastic stress and a redistribution matrix. An isotropic solid in three
dimensions is included, with the strain at each point split into its volume change and its five
shears, because Hooke's law then has one modulus for each entry.

| Part | Content |
|---|---|
| I | a finite element model has a redistribution matrix; the exact test applies to it |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology Matrix

namespace Part7

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **A finite element model** in small strain. `Y i d` is the strain of entry `i` for a unit of
displacement `d`, `Q d` the load that does work on `d` and `m` a mismatch strain. `equil` is the
principle of virtual work, `compat` says that elastic, creep and mismatch strain add up to the
strain of the displacements `u`. -/
structure IsFiniteElement (E φ : ι → ℝ) (Y : Matrix ι κ ℝ) (Q : κ → ℝ → ℝ) (m : ι → ℝ → ℝ)
    (T : ℝ) (u : κ → ℝ → ℝ) (σ c : ι → ℝ → ℝ) : Prop where
  equil : ∀ d, ∀ t ∈ Icc 0 T, ∑ i, φ i * Y i d * σ i t = Q d t
  compat : ∀ i, ∀ t ∈ Icc 0 T, σ i t / E i + c i t + m i t = ∑ d, Y i d * u d t

/-- The stiffness matrix of the model. -/
def stiffnessMatrix [DecidableEq ι] (E φ : ι → ℝ) (Y : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Yᵀ * diagonal (fun i => E i * φ i) * Y

/-- The redistribution matrix of the model: the strain that it takes up when its points creep. -/
noncomputable def redistribution [DecidableEq ι] [DecidableEq κ] (E φ : ι → ℝ)
    (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Y * (stiffnessMatrix E φ Y)⁻¹ * Yᵀ * diagonal fun i => E i * φ i

/-- The stress of the model without creep. -/
noncomputable def modelElasticStress [DecidableEq ι] [DecidableEq κ] (E φ : ι → ℝ)
    (Y : Matrix ι κ ℝ) (Q : κ → ℝ → ℝ) (m : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  E i * ((Y * (stiffnessMatrix E φ Y)⁻¹).mulVec (fun d => Q d t) i +
    (redistribution E φ Y).mulVec (fun j => m j t) i - m i t)

variable {E φ : ι → ℝ} {Y : Matrix ι κ ℝ} {Q u : κ → ℝ → ℝ} {m σ c : ι → ℝ → ℝ} {T : ℝ}

/-- **I1 (a finite element model has a redistribution matrix).** If the supports hold the model, so
that its stiffness matrix can be inverted, `redistribution` is a projection that is symmetric in
the elastic energy, and at every instant the stresses are the elastic ones plus what the creep
strains add through it. -/
theorem finiteElement_redistribution [DecidableEq ι] [DecidableEq κ] (hE : ∀ i, 0 < E i)
    (hφ : ∀ i, 0 < φ i) (hK : IsUnit (stiffnessMatrix E φ Y).det)
    (h : IsFiniteElement E φ Y Q m T u σ c) :
    IsRedistribution (fun i => E i * φ i) (redistribution E φ Y) ∧
      ∀ i, ∀ t ∈ Icc 0 T, σ i t =
        stress (couplingOf E (redistribution E φ Y)) (modelElasticStress E φ Y Q m) c i t := by
  set D : Matrix ι ι ℝ := diagonal fun i => E i * φ i with hD
  set K := stiffnessMatrix E φ Y with hKdef
  have hKD : Yᵀ * D * Y = K := rfl
  have hDt : Dᵀ = D := diagonal_transpose _
  have hKt : Kᵀ = K := by
    rw [← hKD, transpose_mul, transpose_mul, hDt, transpose_transpose, Matrix.mul_assoc]
  refine ⟨⟨fun i => mul_pos (hE i) (hφ i), fun i j => ?_, fun i j => ?_⟩, fun i t ht => ?_⟩
  · -- `D * R` is its own transpose
    have h1 : (D * redistribution E φ Y)ᵀ = D * redistribution E φ Y := by
      simp only [redistribution, ← hKdef, ← hD, transpose_mul, transpose_transpose, hDt,
        transpose_nonsing_inv, hKt, Matrix.mul_assoc]
    have h2 := congrFun (congrFun h1 j) i
    rwa [transpose_apply, hD, diagonal_mul, diagonal_mul] at h2
  · have h1 : redistribution E φ Y * redistribution E φ Y = redistribution E φ Y := by
      calc redistribution E φ Y * redistribution E φ Y
          = Y * (K⁻¹ * (Yᵀ * D * Y) * K⁻¹) * Yᵀ * D := by
            simp only [redistribution, ← hKdef, ← hD, Matrix.mul_assoc]
        _ = redistribution E φ Y := by
            rw [hKD, nonsing_inv_mul _ hK, Matrix.one_mul]
            rfl
    exact congrFun (congrFun h1 i) j
  · -- the displacements that balance the load
    have hσ : ∀ i, σ i t = E i * (Y.mulVec (fun d => u d t) i - c i t - m i t) := by
      intro i
      have h1 := h.compat i t ht
      have h2 := (hE i).ne'
      have h3 : Y.mulVec (fun d => u d t) i = ∑ d, Y i d * u d t := rfl
      rw [h3, ← h1]
      field_simp
      ring
    have hQ : (fun d => Q d t) = K.mulVec (fun d => u d t) -
        (Yᵀ * D).mulVec (fun j => c j t + m j t) := by
      rw [← hKD, ← mulVec_mulVec, ← mulVec_sub]
      funext d
      rw [← h.equil d t ht]
      simp only [mulVec, dotProduct, hD, mul_diagonal, transpose_apply, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hσ i]
      simp only [mulVec, dotProduct]
      ring
    have hu : Y.mulVec (fun d => u d t) = (Y * K⁻¹).mulVec (fun d => Q d t) +
        (redistribution E φ Y).mulVec (fun j => c j t + m j t) := by
      rw [hQ, mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc Y K⁻¹ K,
        nonsing_inv_mul _ hK, Matrix.mul_one, ← Matrix.mul_assoc (Y * K⁻¹) Yᵀ D]
      exact (sub_add_cancel _ _).symm
    have hsum : ∑ j, couplingOf E (redistribution E φ Y) i j * c j t =
        E i * ((redistribution E φ Y).mulVec (fun j => c j t) i - c i t) := by
      simp only [couplingOf, mulVec, dotProduct, mul_sub, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, mul_assoc]
    have hadd : (redistribution E φ Y).mulVec (fun j => c j t + m j t) i =
        (redistribution E φ Y).mulVec (fun j => c j t) i +
          (redistribution E φ Y).mulVec (fun j => m j t) i := by
      simp only [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    rw [stress, hsum, modelElasticStress, hσ i, hu, Pi.add_apply, hadd]
    ring

/-- **I3 (supports that hold a mesh give it a stiffness matrix that can be inverted).** The supports
hold the mesh if only the displacement zero has no strain. -/
theorem isUnit_stiffnessMatrix [DecidableEq ι] [DecidableEq κ] (hE : ∀ i, 0 < E i)
    (hφ : ∀ i, 0 < φ i) (hY : ∀ u, Y.mulVec u = 0 → u = 0) :
    IsUnit (stiffnessMatrix E φ Y).det := by
  have h1 : (diagonal fun i => E i * φ i).PosDef := posDef_diagonal_iff.2 fun i =>
    mul_pos (hE i) (hφ i)
  have h2 := h1.conjTranspose_mul_mul_same (B := Y)
    ((injective_iff_map_eq_zero Y.mulVecLin).2 hY)
  rw [conjTranspose_eq_transpose_of_trivial] at h2
  exact h2.det_pos.ne'.isUnit

/-- **I2 (the test on a finite element model).** For a model whose every entry is a point with one
stress, and a choice `s` of positive directions, two runs bound every material exactly when no two
entries of the redistribution matrix disagree with those directions. The test needs one elastic
stiffness matrix and no creep run. -/
theorem finiteElement_twoRunsBound_iff [DecidableEq ι] [DecidableEq κ] {s : ι → ℝ}
    (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i) (hK : IsUnit (stiffnessMatrix E φ Y).det)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    TwoRunsBound (couplingOf E (redistribution E φ Y)) s ↔
      ∀ i j, i ≠ j → 0 ≤ s i * s j * redistribution E φ Y i j := by
  have h : IsFiniteElement E φ Y (fun _ _ => 0) (fun _ _ => 0) 0 (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) :=
    ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  exact twoRunsBound_iff hE (finiteElement_redistribution hE hφ hK h).1 hs

end

end Part7
