module

public import Part7.OneRun
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Stress tensors, Hooke's law and von Mises creep in any finite element

`J1` asks of a structure only what it needs: strains that are linear in the displacements, a
compliance and positive weights. Here a real finite element model is shown to meet that. The stress
is a tensor with `d × d` components, `d = 1, 2, 3`, whose product is the power `∑ σ_ij ε_ij`.

| Part | Content |
|---|---|
| K | Hooke's law, the answer of a supported mesh to a load, and the gap of von Mises creep |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set Module
open scoped InnerProductSpace

namespace Part7

variable {d : ℕ}

/-- A second-order tensor in `d` dimensions. Its inner product is the double contraction
`∑ i j, a (i, j) * b (i, j)`, the power of a stress on a strain rate. -/
abbrev Tensor (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

/-- The unit tensor. -/
noncomputable def Tensor.one : Tensor d := WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0

/-- The trace: three times the mean stress in three dimensions. -/
noncomputable def Tensor.trace : Tensor d →ₗ[ℝ] ℝ where
  toFun a := ∑ i, a (i, i)
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' k a := by simp [Finset.mul_sum]

theorem Tensor.inner_eq (a b : Tensor d) : ⟪a, b⟫_ℝ = ∑ i, ∑ j, a (i, j) * b (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [mul_comm]

theorem Tensor.inner_one (a : Tensor d) : ⟪a, one⟫_ℝ = trace a := by
  simp [inner_eq, one, trace]

/-- The mean stress is limited by the size of the stress. -/
theorem Tensor.sq_trace_le (a : Tensor d) : trace a ^ 2 ≤ d * ‖a‖ ^ 2 := by
  have h1 : ‖(one : Tensor d)‖ ^ 2 = d := by
    rw [← real_inner_self_eq_norm_sq, inner_one]
    simp [one, trace]
  have h2 := abs_real_inner_le_norm a one
  rw [inner_one] at h2
  calc trace a ^ 2 = |trace a| ^ 2 := (sq_abs _).symm
    _ ≤ (‖a‖ * ‖(one : Tensor d)‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = d * ‖a‖ ^ 2 := by rw [mul_pow, h1, mul_comm]

/-- **Hooke's law** for an isotropic material with the modulus `E` and Poisson's ratio `ν`: the
elastic strain `((1 + ν) σ - ν tr(σ) 1) / E`. With `d = 1` it is a bar, with `d = 2` plane stress
and with `d = 3` a solid. Plane strain and axial symmetry are solids whose meshes have fewer
displacements. -/
noncomputable def Tensor.hooke (E ν : ℝ) : Tensor d →ₗ[ℝ] Tensor d :=
  ((1 + ν) / E) • LinearMap.id - (ν / E) • trace.smulRight one

theorem Tensor.hooke_apply (E ν : ℝ) (a : Tensor d) :
    hooke E ν a = ((1 + ν) / E) • a - (ν / E) • trace a • one := by
  simp [hooke]

/-- **K1 (Hooke's law fits).** The isotropic compliance is symmetric, and it is positive when `E >
0`, `ν > -1` and `(d - 1) ν < 1`: any `ν > -1` in a bar, `ν < 1` in plane stress and `ν < 1/2` in a
solid. These are the known limits on Poisson's ratio. -/
theorem Tensor.hooke_symm_coercive {E ν : ℝ} (hE : 0 < E) (hν : -1 < ν) (hd : (d - 1 : ℝ) * ν < 1) :
    (∀ a b : Tensor d, ⟪hooke E ν a, b⟫_ℝ = ⟪a, hooke E ν b⟫_ℝ) ∧
      0 < min (1 + ν) (1 - (d - 1) * ν) / E ∧
      ∀ a : Tensor d, min (1 + ν) (1 - (d - 1) * ν) / E * ‖a‖ ^ 2 ≤ ⟪hooke E ν a, a⟫_ℝ := by
  refine ⟨fun a b => ?_, div_pos (lt_min (by linarith) (by linarith)) hE, fun a => ?_⟩
  · have h1 : ⟪one, b⟫_ℝ = trace b := by rw [real_inner_comm, inner_one]
    simp only [hooke_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_one, h1]
    ring
  · have h1 : ⟪one, a⟫_ℝ = trace a := by rw [real_inner_comm, inner_one]
    simp only [hooke_apply, inner_sub_left, real_inner_smul_left, h1, real_inner_self_eq_norm_sq]
    have h2 := sq_trace_le a
    have h3 : min (1 + ν) (1 - (d - 1) * ν) * ‖a‖ ^ 2 ≤ (1 + ν) * ‖a‖ ^ 2 - ν * trace a ^ 2 := by
      rcases le_total 0 ν with h | h
      · nlinarith [mul_le_mul_of_nonneg_right (min_le_right (1 + ν) (1 - (d - 1) * ν))
          (sq_nonneg ‖a‖), mul_le_mul_of_nonneg_left h2 h]
      · nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 + ν) (1 - (d - 1) * ν))
          (sq_nonneg ‖a‖), mul_nonneg (neg_nonneg.2 h) (sq_nonneg (trace a))]
    calc _ = min (1 + ν) (1 - (d - 1) * ν) * ‖a‖ ^ 2 / E := by ring
      _ ≤ ((1 + ν) * ‖a‖ ^ 2 - ν * trace a ^ 2) / E := div_le_div_of_nonneg_right h3 hE.le
      _ = _ := by ring

/-- The deviator of a stress in three dimensions: the part that makes metals creep. -/
noncomputable def Tensor.dev (a : Tensor 3) : Tensor 3 := a - (trace a / 3) • one

/-- A rate without change of volume does no work on the mean stress. -/
theorem Tensor.inner_dev {a r : Tensor 3} (hr : trace r = 0) : ⟪dev a, r⟫_ℝ = ⟪a, r⟫_ℝ := by
  have h1 : ⟪one, r⟫_ℝ = 0 := by rw [real_inner_comm, inner_one, hr]
  rw [dev, inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero]

theorem Tensor.dev_sub (a b : Tensor 3) : dev (a - b) = dev a - dev b := by
  simp only [dev, map_sub]
  module

theorem Tensor.trace_dev (a : Tensor 3) : trace (dev a) = 0 := by
  have h1 : trace (one : Tensor 3) = 3 := by simp [one, trace]
  rw [dev, map_sub, map_smul, h1, smul_eq_mul]
  ring

/-- The deviator is no larger than the stress. -/
theorem Tensor.norm_dev_le (a : Tensor 3) : ‖dev a‖ ≤ ‖a‖ := by
  have h1 := (inner_dev (a := a) (trace_dev a)).symm ▸ real_inner_le_norm a (dev a)
  rw [real_inner_self_eq_norm_sq, sq] at h1
  rcases (norm_nonneg (dev a)).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg a
  · exact le_of_mul_le_mul_right h1 h

/-- The deviator of a tensor without a trace is the tensor itself. -/
theorem Tensor.dev_of_trace {a : Tensor 3} (h : trace a = 0) : dev a = a := by simp [dev, h]

/-- **A band of von Mises materials.** The creep rate `q` changes no volume, has the direction of
the deviator of the stress `x`, and has a size that the material may choose between `lo` and `hi`
of the size of the deviator. `‖dev x‖` is `√(2/3)` times the von Mises stress, and `‖q‖` is
`√(3/2)` times the equivalent creep rate. -/
def Tensor.misesBand (lo hi : ℝ → ℝ) : Set (Tensor 3 × Tensor 3) :=
  {p | trace p.2 = 0 ∧ ‖p.2‖ ∈ Icc (lo ‖dev p.1‖) (hi ‖dev p.1‖) ∧
    ‖p.2‖ • dev p.1 = ‖dev p.1‖ • p.2}

/-- The gap to one pair of the band, seen through the sizes of its deviator and its creep rate. -/
theorem Tensor.inner_sub_le {σ r x q : Tensor 3} (hr : trace r = 0) (hq : trace q = 0)
    (hdir : ‖q‖ • dev x = ‖dev x‖ • q) : ⟪σ - x, q - r⟫_ℝ ≤
      ‖‖q‖ • dev σ + ‖dev x‖ • r‖ - ‖dev x‖ * ‖q‖ - ⟪σ, r⟫_ℝ := by
  have h2 : ⟪dev x, q⟫_ℝ = ‖dev x‖ * ‖q‖ := inner_eq_norm_mul_iff_real.2 hdir
  have h3 : ⟪σ - x, q - r⟫_ℝ = ⟪dev σ, q⟫_ℝ + ⟪dev x, r⟫_ℝ - ⟪dev x, q⟫_ℝ - ⟪σ, r⟫_ℝ := by
    rw [inner_dev hq, inner_dev hr, inner_dev hq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have h4 : ⟪dev σ, q⟫_ℝ + ⟪dev x, r⟫_ℝ ≤ ‖‖q‖ • dev σ + ‖dev x‖ • r‖ := by
    rcases (norm_nonneg (dev x)).eq_or_lt with h0 | hpos
    · have h5 : dev x = 0 := norm_eq_zero.1 h0.symm
      rw [h5, inner_zero_left, norm_zero, zero_smul, add_zero, add_zero, norm_smul, norm_norm,
        mul_comm]
      exact real_inner_le_norm _ _
    · have h5 := real_inner_le_norm (‖q‖ • dev σ + ‖dev x‖ • r) (dev x)
      have h6 : ‖q‖ * ⟪dev σ, dev x⟫_ℝ = ‖dev x‖ * ⟪dev σ, q⟫_ℝ := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, hdir]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h6,
        real_inner_comm (dev x) r, ← mul_add, mul_comm] at h5
      exact le_of_mul_le_mul_right h5 hpos
  rw [h3, h2]
  linarith

/-- **K3 (the gap of von Mises creep needs two numbers).** For a trial with the stress `σ` and a
creep rate `r` without change of volume, the gap over all tensors is found by trying only the size
`p` of a deviator and the size `y` of a creep rate. -/
theorem Tensor.gapLE_mises {lo hi : ℝ → ℝ} {σ r : Tensor 3} (hr : trace r = 0) {Φ : ℝ}
    (h : ∀ p, 0 ≤ p → ∀ y, 0 ≤ y → y ∈ Icc (lo p) (hi p) →
      ‖y • dev σ + p • r‖ - p * y - ⟪σ, r⟫_ℝ ≤ Φ) :
    GapLE (misesBand lo hi) σ r Φ := by
  rintro ⟨x, q⟩ ⟨hq, hy, hdir⟩
  simp only at hq hy hdir ⊢
  exact (inner_sub_le hr hq hdir).trans (h _ (norm_nonneg _) _ (norm_nonneg _) hy)

/-- **K6 (the same for damage).** If the harm depends on the size of the deviator and the size of
the creep rate, as creep damage by ductility exhaustion does, these two numbers are again enough. -/
theorem Tensor.harmGapLE_mises {lo hi : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {σ r : Tensor 3} (hr : trace r = 0)
    {Φ : ℝ} (h : ∀ p, 0 ≤ p → ∀ y, 0 ≤ y → y ∈ Icc (lo p) (hi p) →
      ‖y • dev σ + p • r‖ - p * y - ⟪σ, r⟫_ℝ + g p y ≤ Φ) :
    HarmGapLE (misesBand lo hi) (fun x y => g ‖dev x‖ ‖y‖) σ r Φ := by
  rintro ⟨x, q⟩ ⟨hq, hy, hdir⟩
  simp only at hq hy hdir ⊢
  have h1 := inner_sub_le (σ := σ) hr hq hdir
  have h2 := h _ (norm_nonneg (dev x)) _ (norm_nonneg q) hy
  linarith

/-- **K7 (two numbers give the gap itself).** The number that `K3` and `K6` find is not only a
bound: each pair of sizes that the band allows is reached by a stress and a creep rate of the band,
along the sum of the two tensors. So the gap over all tensors is at most `Φ` exactly when the search
over the two sizes gives at most `Φ`. -/
theorem Tensor.harmGapLE_mises_iff {lo hi : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {σ r : Tensor 3}
    (hr : trace r = 0) {Φ : ℝ} :
    HarmGapLE (misesBand lo hi) (fun x y => g ‖dev x‖ ‖y‖) σ r Φ ↔
      ∀ p, 0 ≤ p → ∀ y, 0 ≤ y → y ∈ Icc (lo p) (hi p) →
        ‖y • dev σ + p • r‖ - p * y - ⟪σ, r⟫_ℝ + g p y ≤ Φ := by
  refine ⟨fun h p hp y hy hyp => ?_, harmGapLE_mises hr⟩
  set z := y • dev σ + p • r with hz
  have hztr : trace z = 0 := by rw [hz, map_add, map_smul, map_smul, trace_dev, hr]; simp
  -- a unit deviator along `z`, or any unit deviator if `z` is zero
  obtain ⟨n, hn, hntr, hzn⟩ : ∃ n : Tensor 3, ‖n‖ = 1 ∧ trace n = 0 ∧ ⟪z, n⟫_ℝ = ‖z‖ := by
    rcases eq_or_ne z 0 with h0 | h0
    · refine ⟨EuclideanSpace.single (0, 1) 1, by simp, ?_, by simp [h0]⟩
      simp [trace, Fin.sum_univ_three]
    · have h1 := norm_ne_zero_iff.2 h0
      refine ⟨‖z‖⁻¹ • z, ?_, by rw [map_smul, hztr, smul_zero], ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
  have htr : ∀ k : ℝ, trace (k • n) = 0 := fun k => by rw [map_smul, hntr, smul_zero]
  have hsize : ∀ k : ℝ, 0 ≤ k → ‖k • n‖ = k := fun k hk => by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hk]
  have h1 := h (p • n, y • n) ⟨htr y, by rwa [dev_of_trace (htr p), hsize p hp, hsize y hy], by
    rw [dev_of_trace (htr p), hsize p hp, hsize y hy, smul_comm]⟩
  simp only [dev_of_trace (htr p), hsize p hp, hsize y hy] at h1
  have h2 : ⟪σ - p • n, y • n - r⟫_ℝ = ‖z‖ - p * y - ⟪σ, r⟫_ℝ := by
    rw [← hzn, hz]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, inner_dev hntr, real_inner_self_eq_norm_sq, hn, real_inner_comm n r]
    ring
  rwa [h2] at h1

/-- **K8 (one curve of von Mises creep has no gap).** Let the band be a single curve `f` of the size
of the deviator that does not decrease. Its pairs never creep against an increase of stress, so a
trial that follows the curve has no gap (`J2`). -/
theorem Tensor.gapLE_mises_curve {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) {σ r : Tensor 3}
    (h : (σ, r) ∈ misesBand f f) : GapLE (misesBand f f) σ r 0 := by
  refine gapLE_zero_of_monotone ?_ h
  rintro ⟨x, a⟩ ⟨ha, hya, hda⟩ ⟨z, e⟩ ⟨he, hye, hde⟩
  simp only [Icc_self, mem_singleton_iff] at ha hya hda he hye hde ⊢
  have h1 : ⟪dev x, a⟫_ℝ = ‖dev x‖ * ‖a‖ := inner_eq_norm_mul_iff_real.2 hda
  have h2 : ⟪dev z, e⟫_ℝ = ‖dev z‖ * ‖e‖ := inner_eq_norm_mul_iff_real.2 hde
  have h3 := real_inner_le_norm (dev z) a
  have h4 := real_inner_le_norm (dev x) e
  have h5 : 0 ≤ (‖dev x‖ - ‖dev z‖) * (‖a‖ - ‖e‖) := by
    rw [hya, hye]
    rcases le_total ‖dev x‖ ‖dev z‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (hf (norm_nonneg _) (norm_nonneg _) h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hf (norm_nonneg _) (norm_nonneg _) h))
  simp only [inner_sub_left, inner_sub_right]
  rw [← inner_dev (a := x) ha, ← inner_dev (a := x) he, ← inner_dev (a := z) ha,
    ← inner_dev (a := z) he, h1, h2]
  linarith

/-- **K4 (bars, beams, shells and plane stress).** Where an element sets some stress components to
zero, let `J` put its stress into the full tensor. Its creep rates are the full ones seen through
the adjoint of `J`, and a gap found in three dimensions holds for it unchanged. -/
theorem gapLE_reduced {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {M : Set (V × V)} (J : W →ₗ[ℝ] V)
    (J' : V →ₗ[ℝ] W) (hJ : ∀ w v, ⟪J w, v⟫_ℝ = ⟪w, J' v⟫_ℝ) {σ : W} {r : V} {Φ : ℝ}
    (h : GapLE M (J σ) r Φ) :
    GapLE {p : W × W | ∃ q, (J p.1, q) ∈ M ∧ p.2 = J' q} σ (J' r) Φ := by
  rintro ⟨x, _⟩ ⟨q, hq, rfl⟩
  simp only at hq ⊢
  rw [← map_sub, ← hJ, map_sub]
  exact h _ hq

/-- **K4a (the same with harm).** The harm `g` belongs to the full stress and the full creep rate
`q`, of which the element keeps the part `J' q`. Let `g'` be a harm of the stress and the creep rate
of the element that is nowhere more than `g`. A gap with the harm `g` that is found in three
dimensions holds for the element with the harm `g'`. -/
theorem harmGapLE_reduced {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {M : Set (V × V)} {g : V → V → ℝ}
    {g' : W → W → ℝ} (J : W →ₗ[ℝ] V) (J' : V →ₗ[ℝ] W) (hJ : ∀ w v, ⟪J w, v⟫_ℝ = ⟪w, J' v⟫_ℝ)
    (hg : ∀ x q, (J x, q) ∈ M → g' x (J' q) ≤ g (J x) q) {σ : W} {r : V} {Φ : ℝ}
    (h : HarmGapLE M g (J σ) r Φ) :
    HarmGapLE {p : W × W | ∃ q, (J p.1, q) ∈ M ∧ p.2 = J' q} g' σ (J' r) Φ := by
  rintro ⟨x, _⟩ ⟨q, hq, rfl⟩
  simp only at hq ⊢
  rw [← map_sub, ← hJ, map_sub]
  exact (add_le_add_right (hg x q hq) _).trans (h _ hq)

/-- **K2 (a supported mesh answers any load and any creep strain).** If no displacement but zero
leaves every integration point unstrained, then every load has displacements and stresses that
balance it, whatever strain `e` the points have on their own. So everything that `J1` asks for
exists, in any mesh of any elements. -/
theorem Solid.exists_state {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (B : Solid ι U V) (hB : ∀ u, (∀ i, B.Y i u = 0) → u = 0) (Q : U →ₗ[ℝ] ℝ) (e : ι → V) :
    ∃ (σ : ι → V) (u : U), B.Balances σ Q ∧ ∀ i, B.S i (σ i) + e i = B.Y i u := by
  -- the compliance can be inverted at every point
  have hinj : ∀ i, Function.Injective (B.S i) := fun i => by
    refine (injective_iff_map_eq_zero (B.S i)).2 fun a ha => ?_
    have h1 := B.coercive i a
    rw [ha, inner_zero_left] at h1
    have h2 : ‖a‖ ^ 2 ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.2 (mul_pos (B.s_pos i) (not_le.1 h3)))
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
  let C : ι → V ≃ₗ[ℝ] V := fun i => LinearEquiv.ofInjectiveEndo (B.S i) (hinj i)
  have hC : ∀ i x, B.S i ((C i).symm x) = x := fun i x => (C i).apply_symm_apply x
  -- the stiffness, as a map from displacements to loads
  let K : U →ₗ[ℝ] Dual ℝ U :=
    ∑ i, B.φ i • ((innerₛₗ ℝ).compl₁₂ ((C i).symm.toLinearMap ∘ₗ B.Y i) (B.Y i))
  have hK : ∀ u v, K u v = ∑ i, B.φ i * ⟪(C i).symm (B.Y i u), B.Y i v⟫_ℝ := fun u v => by
    simp [K, LinearMap.sum_apply]
    rfl
  have hKinj : Function.Injective K := by
    refine (injective_iff_map_eq_zero K).2 fun u hu => hB u fun i => ?_
    have h1 : ∑ i, B.φ i * ⟪(C i).symm (B.Y i u), B.Y i u⟫_ℝ = 0 := by rw [← hK, hu]; rfl
    have h2 : ∀ i, B.s i * ‖(C i).symm (B.Y i u)‖ ^ 2 ≤ ⟪(C i).symm (B.Y i u), B.Y i u⟫_ℝ :=
      fun i => by
        have h3 := B.coercive i ((C i).symm (B.Y i u))
        rwa [hC, real_inner_comm] at h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (B.φ_pos i).le
      ((mul_nonneg (B.s_pos i).le (sq_nonneg _)).trans (h2 i))).1 h1 i (Finset.mem_univ i)
    have h5 := (mul_eq_zero.1 h4).resolve_left (B.φ_pos i).ne'
    have h6 : ‖(C i).symm (B.Y i u)‖ ^ 2 = 0 := by
      have h7 := h2 i
      rw [h5] at h7
      exact le_antisymm (nonpos_of_mul_nonpos_right h7 (B.s_pos i)) (sq_nonneg _)
    have h8 : (C i).symm (B.Y i u) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
    exact (LinearEquiv.map_eq_zero_iff _).1 h8
  have hKsurj : Function.Surjective K :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := U)).symm).1 hKinj
  -- the load that would hold the creep strain back is carried by the displacements
  obtain ⟨u, hu⟩ := hKsurj
    (Q + ∑ i, B.φ i • (innerₛₗ ℝ ((C i).symm (e i))).comp (B.Y i))
  refine ⟨fun i => (C i).symm (B.Y i u - e i), u, fun v => ?_, fun i => by rw [hC]; abel⟩
  have h1 := hK u v
  rw [hu] at h1
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    innerₛₗ_apply_apply, smul_eq_mul] at h1
  simp only [map_sub, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- The elastic answer of a supported mesh to a load. -/
theorem Solid.exists_answer {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (B : Solid ι U V) (hB : ∀ u, (∀ i, B.Y i u = 0) → u = 0) (Q : U →ₗ[ℝ] ℝ) :
    ∃ (σ : ι → V) (u : U), B.Balances σ Q ∧ ∀ i, B.S i (σ i) = B.Y i u := by
  simpa using B.exists_state hB Q fun _ => 0

/-- Every creep strain leaves a residual stress in a supported mesh. -/
theorem Solid.exists_residual {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (B : Solid ι U V) (hB : ∀ u, (∀ i, B.Y i u = 0) → u = 0) (e : ι → V) :
    ∃ ρ, B.IsResidual ρ e := by
  obtain ⟨ρ, w, hρ, hw⟩ := B.exists_state hB 0 e
  exact ⟨ρ, hρ, w, hw⟩

/-- **A finite element model.** Integration point `i` has the weight `φ i` (times the volume of its
element), the modulus `E i`, Poisson's ratio `ν i` and the strain-displacement matrix `Y i`. The
shape functions, the number of nodes and the kind of element only enter through `Y i`. -/
noncomputable def mesh {ι U : Type*} [AddCommGroup U] [Module ℝ U] {d : ℕ} (φ E ν : ι → ℝ)
    (Y : ι → U →ₗ[ℝ] Tensor d) (hφ : ∀ i, 0 < φ i) (hE : ∀ i, 0 < E i) (hν : ∀ i, -1 < ν i)
    (hd : ∀ i, (d - 1 : ℝ) * ν i < 1) : Solid ι U (Tensor d) where
  φ := φ
  S i := Tensor.hooke (E i) (ν i)
  Y := Y
  s i := min (1 + ν i) (1 - (d - 1) * ν i) / E i
  φ_pos := hφ
  s_pos i := (Tensor.hooke_symm_coercive (hE i) (hν i) (hd i)).2.1
  symm i := (Tensor.hooke_symm_coercive (hE i) (hν i) (hd i)).1
  coercive i := (Tensor.hooke_symm_coercive (hE i) (hν i) (hd i)).2.2

open MeasureTheory in
/-- **K5 (one run bounds every material in any finite element model).** Take a mesh of any elements
in one, two or three dimensions, with Hooke's law, supports that hold it, any load history and any
band. The displacement `P` has an elastic stress `σP` and a shape `uP` under its own unit load, and
its value `P uP` there is not negative. Every creep strain leaves a residual stress. For every trial
run with the extra load `k • P`, from any creep strain, and every material in the band, the
displacement at the end is at most the bound of `J1`. -/
theorem mesh_oneRun_bounds {ι U : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {d : ℕ} {φ E ν : ι → ℝ} {Y : ι → U →ₗ[ℝ] Tensor d}
    (hφ : ∀ i, 0 < φ i) (hE : ∀ i, 0 < E i) (hν : ∀ i, -1 < ν i)
    (hd : ∀ i, (d - 1 : ℝ) * ν i < 1) (hY : ∀ u, (∀ i, Y i u = 0) → u = 0) (P : U →ₗ[ℝ] ℝ) :
    ∃ (uP : U) (σP : ι → Tensor d), (mesh φ E ν Y hφ hE hν hd).Balances σP P ∧
      (∀ i, Tensor.hooke (E i) (ν i) (σP i) = Y i uP) ∧ 0 ≤ P uP ∧
      ∀ {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → Tensor d} {T k : ℝ}
      {u u' : ℝ → U} {σ c r σ' c' r' : ι → ℝ → Tensor d}
      {M : ι → ℝ → Set (Tensor d × Tensor d)} {Φ : ι → ℝ → ℝ}, 0 ≤ T → 0 < k →
      (mesh φ E ν Y hφ hE hν hd).IsHistory Q m T u σ c r →
      (∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t) →
      (mesh φ E ν Y hφ hE hν hd).IsRun (fun t => Q t + k • P) m T u' σ' c' r' →
      (∀ i, ∀ t ∈ Ioo 0 T, GapLE (M i t) (σ' i t) (r' i t) (Φ i t)) →
      IntegrableOn (fun t => ∑ i, φ i * Φ i t) (Icc 0 T) →
      ∃ ρ, (mesh φ E ν Y hφ hE hν hd).IsResidual ρ (fun i => c' i 0) ∧
        P (u T) ≤ P (u' T) - k * P uP + (∫ t in 0..T, ∑ i, φ i * Φ i t) / k +
          ((mesh φ E ν Y hφ hE hν hd).energy ρ / k - ∑ i, φ i * ⟪σP i, c' i 0⟫_ℝ) := by
  obtain ⟨σP, uP, hP, hPc⟩ := (mesh φ E ν Y hφ hE hν hd).exists_answer hY P
  refine ⟨uP, σP, hP, hPc, ?_, fun hT hk h hM h' hΦ hint => ?_⟩
  · have h1 := (mesh φ E ν Y hφ hE hν hd).energy_nonneg σP
    have h2 := hP uP
    simp only [Solid.energy, hPc] at h1
    simp only [real_inner_comm] at h1 h2
    linarith
  · obtain ⟨ρ, hρ⟩ := (mesh φ E ν Y hφ hE hν hd).exists_residual hY _
    exact ⟨ρ, hρ, oneRun_bounds hT hk hP hPc h hM h' hρ hΦ hint⟩

open MeasureTheory in
/-- **K9 (the damage in any finite element model).** The statement of `J4` for the mesh of `K5`:
every creep strain leaves a residual stress, and for every trial run under the load itself and
every material in the band the harm is at most the total gap plus the energy of that stress,
over `k`. -/
theorem mesh_oneRun_damage {ι U : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {d : ℕ} {φ E ν : ι → ℝ} {Y : ι → U →ₗ[ℝ] Tensor d}
    (hφ : ∀ i, 0 < φ i) (hE : ∀ i, 0 < E i) (hν : ∀ i, -1 < ν i)
    (hd : ∀ i, (d - 1 : ℝ) * ν i < 1) (hY : ∀ u, (∀ i, Y i u = 0) → u = 0)
    {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → Tensor d} {T k : ℝ} {u u' : ℝ → U}
    {σ c r σ' c' r' : ι → ℝ → Tensor d} {M : ι → ℝ → Set (Tensor d × Tensor d)}
    {g : ι → ℝ → Tensor d → Tensor d → ℝ} {Φ : ι → ℝ → ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (h : (mesh φ E ν Y hφ hE hν hd).IsHistory Q m T u σ c r)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (h' : (mesh φ E ν Y hφ hE hν hd).IsRun Q m T u' σ' c' r')
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun x y => k * g i t x y) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, φ i * Φ i t) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, φ i * g i t (σ i t) (r i t)) (Icc 0 T)) :
    ∃ ρ, (mesh φ E ν Y hφ hE hν hd).IsResidual ρ (fun i => c' i 0) ∧
      ∫ t in 0..T, ∑ i, φ i * g i t (σ i t) (r i t) ≤
        ((∫ t in 0..T, ∑ i, φ i * Φ i t) + (mesh φ E ν Y hφ hE hν hd).energy ρ) / k := by
  obtain ⟨ρ, hρ⟩ := (mesh φ E ν Y hφ hE hν hd).exists_residual hY fun i => c' i 0
  exact ⟨ρ, hρ, oneRun_damage hT hk h hM h' hρ hΦ hint hg⟩

end Part7
