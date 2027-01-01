module

public import Part7.FiniteElement
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One run bounds every material

Two runs bound every material only in structures with one displacement (`D4`). Here one run bounds
a displacement of **any** structure, for every material in a band. The stress at a point is a
vector in an inner product space, so solids in three dimensions are included. The run carries a
small extra load on the displacement in question, and its material is free: it need not lie in the
band and need not follow a creep law. How far its stress and creep rate are from the band is
measured at each point by a gap, the Fitzpatrick function of the band less the power `⟪σ, r⟫`.

| Part | Content |
|---|---|
| J | one run and its gap bound a displacement, or the creep damage, of any structure for every
material in the band |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Part7

variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- **An elastic structure of points.** Point `i` has the share `φ i` of the volume, the elastic
compliance `S i` and the strain `Y i u` under the displacements `u`. The compliance is symmetric and
no smaller than `s i > 0`. -/
structure Solid (ι U V : Type*) [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  /-- The share of a point in the volume. -/
  φ : ι → ℝ
  /-- The elastic compliance: the elastic strain that a stress causes. -/
  S : ι → V →ₗ[ℝ] V
  /-- The strain of a point under given displacements. -/
  Y : ι → U →ₗ[ℝ] V
  /-- A positive lower bound of the compliance. -/
  s : ι → ℝ
  φ_pos : ∀ i, 0 < φ i
  s_pos : ∀ i, 0 < s i
  symm : ∀ i x y, ⟪S i x, y⟫_ℝ = ⟪x, S i y⟫_ℝ
  coercive : ∀ i x, s i * ‖x‖ ^ 2 ≤ ⟪S i x, x⟫_ℝ

/-- The stresses `σ` balance the load `Q`: the principle of virtual work. -/
def Solid.Balances (B : Solid ι U V) (σ : ι → V) (Q : U →ₗ[ℝ] ℝ) : Prop :=
  ∀ v, ∑ i, B.φ i * ⟪σ i, B.Y i v⟫_ℝ = Q v

/-- **A run** of the structure under the load `Q` and the mismatch strain `m`. The creep strain `c`
is continuous and has the rate `r` from the right, so the rate may jump. Nothing is said about
where the rate comes from, nor about the creep strain at time 0. -/
structure Solid.IsRun (B : Solid ι U V) (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ι → ℝ → V) (T : ℝ)
    (u : ℝ → U) (σ c r : ι → ℝ → V) : Prop where
  equil : ∀ t ∈ Icc 0 T, B.Balances (fun i => σ i t) (Q t)
  compat : ∀ i, ∀ t ∈ Icc 0 T, B.S i (σ i t) + c i t + m i t = B.Y i (u t)
  cont : ∀ i, ContinuousOn (c i) (Icc 0 T)
  rate : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (c i) (r i t) (Ioi t) t

/-- **A creep history**: a run from no creep strain at time 0. -/
structure Solid.IsHistory (B : Solid ι U V) (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ι → ℝ → V) (T : ℝ)
    (u : ℝ → U) (σ c r : ι → ℝ → V) : Prop extends B.IsRun Q m T u σ c r where
  start : ∀ i, c i 0 = 0

/-- `ρ` is the residual stress that the creep strain `e` leaves in the structure without load. -/
def Solid.IsResidual (B : Solid ι U V) (ρ e : ι → V) : Prop :=
  B.Balances ρ 0 ∧ ∃ w, ∀ i, B.S i (ρ i) + e i = B.Y i w

/-- `Φ` bounds the gap between the band `M` and the stress `σ` with the creep rate `r`: the most
that `⟪σ - x, y - r⟫` can be for a stress `x` and a rate `y` that the band allows together. -/
def GapLE (M : Set (V × V)) (σ r : V) (Φ : ℝ) : Prop :=
  ∀ p ∈ M, ⟪σ - p.1, p.2 - r⟫_ℝ ≤ Φ

/-- `Φ` bounds the gap when harm `g x y` counts too: the most that `⟪σ - x, y - r⟫ + g x y` can be
for a stress `x` and a rate `y` that the band allows together. -/
def HarmGapLE (M : Set (V × V)) (g : V → V → ℝ) (σ r : V) (Φ : ℝ) : Prop :=
  ∀ p ∈ M, ⟪σ - p.1, p.2 - r⟫_ℝ + g p.1 p.2 ≤ Φ

/-- The elastic energy of the stresses `x`. -/
noncomputable def Solid.energy (B : Solid ι U V) (x : ι → V) : ℝ :=
  (∑ i, B.φ i * ⟪B.S i (x i), x i⟫_ℝ) / 2

variable {B : Solid ι U V} {P : U →ₗ[ℝ] ℝ}

/-- Two states whose stresses balance the same load: the change of elastic energy and of the work of
the load is the work of the mean stress on the change of creep strain, with the sign turned. -/
theorem Solid.energy_sub {x x' e e' : ι → V} {v v' : U} {k : ℝ} (hx : B.Balances x (k • P))
    (hx' : B.Balances x' (k • P)) (hv : ∀ i, B.S i (x i) + e i = B.Y i v)
    (hv' : ∀ i, B.S i (x' i) + e' i = B.Y i v') :
    (B.energy x' - k * P v') - (B.energy x - k * P v) =
      -(∑ i, B.φ i * ⟪x' i + x i, e' i - e i⟫_ℝ) / 2 := by
  have h1 := hx (v' - v)
  have h2 := hx' (v' - v)
  have h3 : ∀ i, ⟪B.S i (x' i), x' i⟫_ℝ - ⟪B.S i (x i), x i⟫_ℝ =
      ⟪x i, B.Y i (v' - v)⟫_ℝ + ⟪x' i, B.Y i (v' - v)⟫_ℝ - ⟪x' i + x i, e' i - e i⟫_ℝ := by
    intro i
    rw [map_sub, ← hv i, ← hv' i]
    have h4 := B.symm i (x i) (x' i)
    have h5 := B.symm i (x i) (x i)
    have h6 := B.symm i (x' i) (x' i)
    have h7 : ⟪B.S i (x i), x' i⟫_ℝ = ⟪x' i, B.S i (x i)⟫_ℝ := real_inner_comm _ _
    simp only [inner_sub_right, inner_add_right, inner_add_left]
    linarith
  have h8 : ∑ i, B.φ i * ⟪B.S i (x' i), x' i⟫_ℝ - ∑ i, B.φ i * ⟪B.S i (x i), x i⟫_ℝ =
      ∑ i, B.φ i * ⟪x i, B.Y i (v' - v)⟫_ℝ + ∑ i, B.φ i * ⟪x' i, B.Y i (v' - v)⟫_ℝ -
        ∑ i, B.φ i * ⟪x' i + x i, e' i - e i⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination B.φ i * h3 i
  rw [h1, h2] at h8
  simp only [LinearMap.smul_apply, smul_eq_mul, map_sub P] at h8
  simp only [Solid.energy]
  linear_combination h8 / 2

/-- The energy is never negative. -/
theorem Solid.energy_nonneg (B : Solid ι U V) (x : ι → V) : 0 ≤ B.energy x := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (B.φ_pos i).le ?_) (by norm_num)
  exact (mul_nonneg (B.s_pos i).le (sq_nonneg _)).trans (B.coercive i _)

/-- Stresses that balance `k` times the load `P` store at least the energy of the elastic stresses
under that load. -/
theorem Solid.energy_ge {x σP : ι → V} {uP : U} {k : ℝ} (hx : B.Balances x (k • P))
    (hP : B.Balances σP P) (hPc : ∀ i, B.S i (σP i) = B.Y i uP) :
    k ^ 2 * P uP / 2 ≤ B.energy x := by
  have h0 := B.energy_nonneg fun i => x i - k • σP i
  have h1 := hx uP
  have h2 := hP uP
  have h3 : ∀ i, ⟪B.S i (x i - k • σP i), x i - k • σP i⟫_ℝ =
      ⟪B.S i (x i), x i⟫_ℝ - 2 * k * ⟪x i, B.Y i uP⟫_ℝ + k ^ 2 * ⟪σP i, B.Y i uP⟫_ℝ := by
    intro i
    have h4 := B.symm i (x i) (σP i)
    have h5 : ⟪B.S i (σP i), x i⟫_ℝ = ⟪x i, B.S i (σP i)⟫_ℝ := real_inner_comm _ _
    have h6 : ⟪B.S i (σP i), σP i⟫_ℝ = ⟪σP i, B.S i (σP i)⟫_ℝ := real_inner_comm _ _
    simp only [← hPc, map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h4, h5, h6]
    ring
  simp only [Solid.energy, h3] at h0 ⊢
  have h7 : ∑ i, B.φ i * (⟪B.S i (x i), x i⟫_ℝ - 2 * k * ⟪x i, B.Y i uP⟫_ℝ +
      k ^ 2 * ⟪σP i, B.Y i uP⟫_ℝ) = ∑ i, B.φ i * ⟪B.S i (x i), x i⟫_ℝ -
        2 * k * ∑ i, B.φ i * ⟪x i, B.Y i uP⟫_ℝ + k ^ 2 * ∑ i, B.φ i * ⟪σP i, B.Y i uP⟫_ℝ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h7, h1, h2] at h0
  simp only [LinearMap.smul_apply, smul_eq_mul] at h0
  linarith

/-- The energy of the difference at the start, less the work of the extra load, for a trial that
starts with the creep strain `e` and its residual stress `ρ`. -/
theorem Solid.energy_start {x e ρ σP : ι → V} {v uP : U} {k : ℝ} (hx : B.Balances x (k • P))
    (hv : ∀ i, B.S i (x i) + e i = B.Y i v) (hρ : B.IsResidual ρ e)
    (hP : B.Balances σP P) (hPc : ∀ i, B.S i (σP i) = B.Y i uP) :
    B.energy x - k * P v ≤
      B.energy ρ - k * (∑ i, B.φ i * ⟪σP i, e i⟫_ℝ) - k ^ 2 * P uP / 2 := by
  obtain ⟨hρ0, w, hw⟩ := hρ
  -- without the residual stress the start is elastic
  have hz : B.Balances (fun i => x i - ρ i) (k • P) := fun a => by
    have h1 := hx a
    have h2 := hρ0 a
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib, h1, h2]
    simp
  have hzc : ∀ i, B.S i (x i - ρ i) = B.Y i (v - w) := fun i => by
    rw [map_sub, map_sub, ← hv i, ← hw i]
    abel
  have h1 : 2 * B.energy (fun i => x i - ρ i) = k * P (v - w) := by
    have h2 := hz (v - w)
    have h3 : ∀ i, ⟪B.S i (x i - ρ i), x i - ρ i⟫_ℝ = ⟪x i - ρ i, B.Y i (v - w)⟫_ℝ := fun i => by
      rw [← hzc i, real_inner_comm]
    simp only [Solid.energy, h3, h2, LinearMap.smul_apply, smul_eq_mul]
    ring
  -- the two parts share no energy
  have h2 : B.energy x = B.energy (fun i => x i - ρ i) + B.energy ρ := by
    have h3 := hρ0 (v - w)
    have h4 : ∀ i, ⟪B.S i (x i), x i⟫_ℝ = ⟪B.S i (x i - ρ i), x i - ρ i⟫_ℝ +
        ⟪B.S i (ρ i), ρ i⟫_ℝ + 2 * ⟪ρ i, B.Y i (v - w)⟫_ℝ := fun i => by
      rw [← hzc i]
      have h5 := B.symm i (x i) (ρ i)
      have h6 : ⟪B.S i (x i), ρ i⟫_ℝ = ⟪ρ i, B.S i (x i)⟫_ℝ := real_inner_comm _ _
      have h7 : ⟪B.S i (ρ i), ρ i⟫_ℝ = ⟪ρ i, B.S i (ρ i)⟫_ℝ := real_inner_comm _ _
      have h8 : ⟪B.S i (ρ i), x i⟫_ℝ = ⟪x i, B.S i (ρ i)⟫_ℝ := real_inner_comm _ _
      simp only [map_sub, inner_sub_left, inner_sub_right]
      linarith
    simp only [Solid.energy, h4, mul_add, Finset.sum_add_distrib]
    have h9 : ∑ i, B.φ i * (2 * ⟪ρ i, B.Y i (v - w)⟫_ℝ) = 0 := by
      have h10 : ∑ i, B.φ i * (2 * ⟪ρ i, B.Y i (v - w)⟫_ℝ) =
          2 * ∑ i, B.φ i * ⟪ρ i, B.Y i (v - w)⟫_ℝ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h10, h3]
      simp
    rw [h9]
    ring
  have h3 : P w = ∑ i, B.φ i * ⟪σP i, e i⟫_ℝ := by
    rw [← hP w]
    have h4 := hρ0 uP
    have h5 : ∀ i, ⟪σP i, B.Y i w⟫_ℝ = ⟪ρ i, B.Y i uP⟫_ℝ + ⟪σP i, e i⟫_ℝ := fun i => by
      rw [← hw i, inner_add_right, ← hPc i, ← B.symm i, real_inner_comm]
    simp only [h5, mul_add, Finset.sum_add_distrib, h4]
    simp
  have h4 := B.energy_ge hz hP hPc
  rw [map_sub] at h1
  rw [h2, ← h3]
  linarith

/-- Stresses that balance a fixed load move no more than the creep strains do. -/
theorem Solid.stress_sub_le {x x' e e' : ι → V} {v v' : U} {k : ℝ} (hx : B.Balances x (k • P))
    (hx' : B.Balances x' (k • P)) (hv : ∀ i, B.S i (x i) + e i = B.Y i v)
    (hv' : ∀ i, B.S i (x' i) + e' i = B.Y i v') (i : ι) :
    B.φ i * B.s i * ‖x' i - x i‖ ^ 2 ≤ ∑ j, B.φ j / B.s j * ‖e' j - e j‖ ^ 2 := by
  have h1 : ∑ j, B.φ j * ⟪x' j - x j, B.S j (x' j - x j) + (e' j - e j)⟫_ℝ = 0 := by
    have h2 : ∀ j, B.S j (x' j - x j) + (e' j - e j) = B.Y j (v' - v) := fun j => by
      rw [map_sub, map_sub, ← hv, ← hv']
      abel
    simp only [h2, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    rw [hx' (v' - v), hx (v' - v), sub_self]
  have h3 : ∀ j, B.φ j * B.s j * ‖x' j - x j‖ ^ 2 ≤ B.φ j / B.s j * ‖e' j - e j‖ ^ 2 +
      2 * (B.φ j * ⟪x' j - x j, B.S j (x' j - x j) + (e' j - e j)⟫_ℝ) := by
    intro j
    have h4 := B.coercive j (x' j - x j)
    have h5 := abs_le.1 (abs_real_inner_le_norm (x' j - x j) (e' j - e j))
    have h6 : ⟪x' j - x j, B.S j (x' j - x j)⟫_ℝ = ⟪B.S j (x' j - x j), x' j - x j⟫_ℝ :=
      real_inner_comm _ _
    have h7 := B.s_pos j
    have h8 : 2 * (‖x' j - x j‖ * ‖e' j - e j‖) ≤
        B.s j * ‖x' j - x j‖ ^ 2 + ‖e' j - e j‖ ^ 2 / B.s j := by
      have h9 : B.s j * ‖x' j - x j‖ ^ 2 + ‖e' j - e j‖ ^ 2 / B.s j -
          2 * (‖x' j - x j‖ * ‖e' j - e j‖) =
            (B.s j * ‖x' j - x j‖ - ‖e' j - e j‖) ^ 2 / B.s j := by
        field_simp
        ring
      linarith [div_nonneg (sq_nonneg (B.s j * ‖x' j - x j‖ - ‖e' j - e j‖)) h7.le]
    have h10 : B.s j * ‖x' j - x j‖ ^ 2 ≤ ‖e' j - e j‖ ^ 2 / B.s j +
        2 * ⟪x' j - x j, B.S j (x' j - x j) + (e' j - e j)⟫_ℝ := by
      rw [inner_add_right, h6]
      linarith [h5.1]
    calc _ = B.φ j * (B.s j * ‖x' j - x j‖ ^ 2) := by ring
      _ ≤ B.φ j * (‖e' j - e j‖ ^ 2 / B.s j +
          2 * ⟪x' j - x j, B.S j (x' j - x j) + (e' j - e j)⟫_ℝ) :=
        mul_le_mul_of_nonneg_left h10 (B.φ_pos j).le
      _ = _ := by ring
  calc B.φ i * B.s i * ‖x' i - x i‖ ^ 2
      ≤ ∑ j, B.φ j * B.s j * ‖x' j - x j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => B.φ j * B.s j * ‖x' j - x j‖ ^ 2)
          (fun j _ => mul_nonneg (mul_pos (B.φ_pos j) (B.s_pos j)).le (sq_nonneg _))
          (Finset.mem_univ i)
    _ ≤ ∑ j, (B.φ j / B.s j * ‖e' j - e j‖ ^ 2 +
          2 * (B.φ j * ⟪x' j - x j, B.S j (x' j - x j) + (e' j - e j)⟫_ℝ)) :=
        Finset.sum_le_sum fun j _ => h3 j
    _ = ∑ j, B.φ j / B.s j * ‖e' j - e j‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_zero, add_zero]

/-- Stresses that balance a fixed load are continuous at every instant at which the creep strains
are. -/
theorem Solid.continuousWithinAt_stress {x e : ι → ℝ → V} {v : ℝ → U} {k t : ℝ} {I : Set ℝ}
    (ht : t ∈ I) (hx : ∀ z ∈ I, B.Balances (fun i => x i z) (k • P))
    (hv : ∀ i, ∀ z ∈ I, B.S i (x i z) + e i z = B.Y i (v z))
    (he : ∀ i, ContinuousWithinAt (e i) I t) (i : ι) : ContinuousWithinAt (x i) I t := by
  have h1 : Tendsto (fun z => ∑ j, B.φ j / B.s j * ‖e j z - e j t‖ ^ 2) (𝓝[I] t) (𝓝 0) := by
    have h2 : Tendsto (fun z => ∑ j, B.φ j / B.s j * ‖e j z - e j t‖ ^ 2) (𝓝[I] t)
        (𝓝 (∑ j, B.φ j / B.s j * ‖e j t - e j t‖ ^ 2)) :=
      tendsto_finsetSum _ fun j _ => (((he j).sub_const (e j t)).norm.pow 2).const_mul _
    simpa using h2
  have h3 : Tendsto (fun z => ‖x i z - x i t‖ ^ 2) (𝓝[I] t) (𝓝 0) := by
    have h4 : 0 < B.φ i * B.s i := mul_pos (B.φ_pos i) (B.s_pos i)
    have h5 := h1.div_const (B.φ i * B.s i)
    rw [zero_div] at h5
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h5
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [le_div_iff₀ h4]
    have h6 := B.stress_sub_le (hx t ht) (hx z hz) (fun j => hv j t ht) (fun j => hv j z hz) i
    rwa [mul_comm]
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h7 := h3.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h7

/-- The derivative from the right of a product whose second factor starts from zero: the first
factor need only be continuous. -/
theorem hasDerivWithinAt_inner_of_eq_zero {a b : ℝ → V} {b' : V} {t : ℝ}
    (ha : ContinuousWithinAt a (Ioi t) t) (hb : HasDerivWithinAt b b' (Ioi t) t) (h0 : b t = 0) :
    HasDerivWithinAt (fun z => ⟪a z, b z⟫_ℝ) ⟪a t, b'⟫_ℝ (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hb ⊢
  refine (ha.tendsto.inner hb).congr fun z => ?_
  simp only [slope_def_module, h0, sub_zero, inner_zero_right, real_inner_smul_right, smul_eq_mul]

/-- The energy of stresses that balance `k` times the load `P`, less the work of that load, seen
from the instant `t`. -/
theorem Solid.energy_eq_of_balances {x e : ι → ℝ → V} {v : ℝ → U} {k t : ℝ} {I : Set ℝ} (ht : t ∈ I)
    (hx : ∀ z ∈ I, B.Balances (fun i => x i z) (k • P))
    (hv : ∀ i, ∀ z ∈ I, B.S i (x i z) + e i z = B.Y i (v z)) :
    ∀ z ∈ I, B.energy (fun i => x i z) - k * P (v z) = B.energy (fun i => x i t) - k * P (v t) +
      -(∑ i, B.φ i * ⟪x i z + x i t, e i z - e i t⟫_ℝ) / 2 := fun z hz => by
  linarith [B.energy_sub (hx t ht) (hx z hz) (fun i => hv i t ht) (fun i => hv i z hz)]

/-- That energy is continuous at every instant at which the creep strains are. -/
theorem Solid.continuousWithinAt_energy {x e : ι → ℝ → V} {v : ℝ → U} {k t : ℝ} {I : Set ℝ}
    (ht : t ∈ I) (hx : ∀ z ∈ I, B.Balances (fun i => x i z) (k • P))
    (hv : ∀ i, ∀ z ∈ I, B.S i (x i z) + e i z = B.Y i (v z))
    (he : ∀ i, ContinuousWithinAt (e i) I t) :
    ContinuousWithinAt (fun z => B.energy (fun i => x i z) - k * P (v z)) I t := by
  have h1 : ContinuousWithinAt (fun z => B.energy (fun i => x i t) - k * P (v t) +
      -(∑ i, B.φ i * ⟪x i z + x i t, e i z - e i t⟫_ℝ) / 2) I t := by
    refine continuousWithinAt_const.add
      (ContinuousWithinAt.div_const (ContinuousWithinAt.neg ?_) _)
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (((B.continuousWithinAt_stress ht hx hv he i).add_const _).inner
      ((he i).sub_const _)).const_mul _
  exact h1.congr (B.energy_eq_of_balances ht hx hv) (B.energy_eq_of_balances ht hx hv t ht)

/-- The rate of that energy is the work of the stresses on the creep rate `d`, with the sign turned.
Only the rate at the instant itself matters. -/
theorem Solid.hasDerivWithinAt_energy {x e : ι → ℝ → V} {v : ℝ → U} {d : ι → V} {k t T : ℝ}
    (ht : t ∈ Ioo 0 T) (hx : ∀ z ∈ Icc 0 T, B.Balances (fun i => x i z) (k • P))
    (hv : ∀ i, ∀ z ∈ Icc 0 T, B.S i (x i z) + e i z = B.Y i (v z))
    (he : ∀ i, ContinuousWithinAt (e i) (Icc 0 T) t)
    (hd : ∀ i, HasDerivWithinAt (e i) (d i) (Ioi t) t) :
    HasDerivWithinAt (fun z => B.energy (fun i => x i z) - k * P (v z))
      (∑ i, B.φ i * ⟪x i t, -d i⟫_ℝ) (Ioi t) t := by
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hsub : Ioo t T ⊆ Icc 0 T := fun z hz => ⟨ht.1.le.trans hz.1.le, hz.2.le⟩
  have hnhds : 𝓝[Ioo t T] t = 𝓝[>] t := nhdsWithin_Ioo_eq_nhdsGT ht.2
  have h1 : ∀ i, HasDerivWithinAt (fun z => ⟪x i z + x i t, e i z - e i t⟫_ℝ)
      ⟪x i t + x i t, d i⟫_ℝ (Ioi t) t := by
    intro i
    refine hasDerivWithinAt_inner_of_eq_zero ?_ ((hd i).sub_const _) (sub_self _)
    have h2 := (B.continuousWithinAt_stress htI hx hv he i).mono hsub
    rw [ContinuousWithinAt, hnhds] at h2
    exact ContinuousWithinAt.add_const h2 _
  have h3 : HasDerivWithinAt (fun z => B.energy (fun i => x i t) - k * P (v t) +
      -(∑ i, B.φ i * ⟪x i z + x i t, e i z - e i t⟫_ℝ) / 2)
      (-(∑ i, B.φ i * ⟪x i t + x i t, d i⟫_ℝ) / 2) (Ioi t) t :=
    ((HasDerivWithinAt.fun_sum fun i _ => (h1 i).const_mul (B.φ i)).neg.div_const 2).const_add _
  have h4 : -(∑ i, B.φ i * ⟪x i t + x i t, d i⟫_ℝ) / 2 = ∑ i, B.φ i * ⟪x i t, -d i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_add_left, inner_neg_right]
    ring
  rw [h4] at h3
  refine h3.congr_of_eventuallyEq ?_ (B.energy_eq_of_balances htI hx hv t htI)
  rw [← hnhds]
  filter_upwards [self_mem_nhdsWithin] with z hz
    using B.energy_eq_of_balances htI hx hv z (hsub hz)

/-- The energy of the difference of two histories, less the work of the extra load, grows by no more
than what the difference in creep puts in. -/
theorem Solid.energy_growth_le {x e d : ι → ℝ → V} {v : ℝ → U} {k T : ℝ} {G : ℝ → ℝ} (hT : 0 ≤ T)
    (hx : ∀ t ∈ Icc 0 T, B.Balances (fun i => x i t) (k • P))
    (hv : ∀ i, ∀ t ∈ Icc 0 T, B.S i (x i t) + e i t = B.Y i (v t))
    (he : ∀ i, ContinuousOn (e i) (Icc 0 T))
    (hd : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (e i) (d i t) (Ioi t) t)
    (hG : ∀ t ∈ Ioo 0 T, ∑ i, B.φ i * ⟪x i t, -d i t⟫_ℝ ≤ G t) (hint : IntegrableOn G (Icc 0 T)) :
    (B.energy (fun i => x i T) - k * P (v T)) - (B.energy (fun i => x i 0) - k * P (v 0)) ≤
      ∫ t in 0..T, G t :=
  intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT
    (fun t ht => B.continuousWithinAt_energy ht hx hv fun i => he i t ht)
    (fun t ht => B.hasDerivWithinAt_energy ht hx hv (fun i => he i t (Ioo_subset_Icc_self ht))
      fun i => hd i t ht) hint hG

/-- **J1 (one run bounds every material).** Take any structure, any load history `Q` and any band
`M`, the pairs of stress and creep rate that the material may show at each point and instant. Run
**one** trial of any material under the load `Q + k • P`, from any creep strain `c' 0`, and bound
at each point and instant the gap `Φ` between its stress, its creep rate and the band. Then for
every history of every material in the band, with a creep law or without one, the displacement `P`
at the end is at most that of the trial, less the elastic part `k * P uP` of the extra load, plus
the total gap over `k`, plus what the start of the trial costs: the energy of its residual stress
over `k`, less the work of the stress `σP` on `c' 0`. A run with `-P` gives the lower bound. -/
theorem oneRun_bounds {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ} {u u' : ℝ → U}
    {σ c r σ' c' r' : ι → ℝ → V} {M : ι → ℝ → Set (V × V)} {Φ : ι → ℝ → ℝ} {σP ρ : ι → V} {uP : U}
    (hT : 0 ≤ T) (hk : 0 < k) (hP : B.Balances σP P) (hPc : ∀ i, B.S i (σP i) = B.Y i uP)
    (h : B.IsHistory Q m T u σ c r) (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (h' : B.IsRun (fun t => Q t + k • P) m T u' σ' c' r')
    (hρ : B.IsResidual ρ fun i => c' i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T, GapLE (M i t) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * Φ i t) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * P uP + (∫ t in 0..T, ∑ i, B.φ i * Φ i t) / k +
      (B.energy ρ / k - ∑ i, B.φ i * ⟪σP i, c' i 0⟫_ℝ) := by
  -- the difference of the two histories balances the extra load alone
  set x : ι → ℝ → V := fun i t => σ' i t - σ i t with hxdef
  set e : ι → ℝ → V := fun i t => c' i t - c i t with hedef
  set v : ℝ → U := fun t => u' t - u t with hvdef
  have hx : ∀ t ∈ Icc 0 T, B.Balances (fun i => x i t) (k • P) := by
    intro t ht w
    have h1 := h.equil t ht w
    have h2 := h'.equil t ht w
    simp only [hxdef, inner_sub_left, mul_sub, Finset.sum_sub_distrib, h1, h2]
    simp
  have hv : ∀ i, ∀ t ∈ Icc 0 T, B.S i (x i t) + e i t = B.Y i (v t) := by
    intro i t ht
    simp only [hxdef, hedef, hvdef, map_sub, ← h.compat i t ht, ← h'.compat i t ht]
    abel
  have he : ∀ i, ContinuousOn (e i) (Icc 0 T) := fun i => (h'.cont i).sub (h.cont i)
  -- its energy grows by at most the total gap
  have hle := B.energy_growth_le hT hx hv he
    (fun i t ht => (h'.rate i t ht).sub (h.rate i t ht)) (fun t ht =>
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by rw [neg_sub]; exact hΦ i t ht (σ i t, r i t) (hM i t ht)) (B.φ_pos i).le) hint
  -- the end stores at least the elastic energy of the extra load
  have hend := B.energy_ge (hx T ⟨hT, le_rfl⟩) hP hPc
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hstart := B.energy_start (e := fun i => c' i 0) (hx 0 h0I)
    (fun i => by simpa [hedef, h.start] using hv i 0 h0I) hρ hP hPc
  set G := ∫ t in 0..T, ∑ i, B.φ i * Φ i t
  set W := ∑ i, B.φ i * ⟪σP i, c' i 0⟫_ℝ
  have h6 : k * (P (u T) - P (u' T)) + k ^ 2 * P uP ≤ G + B.energy ρ - k * W := by
    simp only [hvdef, map_sub] at hle hstart hend ⊢
    linarith
  have h7 : P (u T) - P (u' T) + k * P uP + W ≤ (G + B.energy ρ) / k := by
    rw [le_div_iff₀ hk]
    linarith
  rw [add_div] at h7
  linarith

/-- A trial from no creep strain: the start costs nothing. -/
theorem oneRun_bounds_of_start {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ} {u u' : ℝ → U}
    {σ c r σ' c' r' : ι → ℝ → V} {M : ι → ℝ → Set (V × V)} {Φ : ι → ℝ → ℝ} {σP : ι → V} {uP : U}
    (hT : 0 ≤ T) (hk : 0 < k) (hP : B.Balances σP P) (hPc : ∀ i, B.S i (σP i) = B.Y i uP)
    (h : B.IsHistory Q m T u σ c r) (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (h' : B.IsHistory (fun t => Q t + k • P) m T u' σ' c' r')
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T, GapLE (M i t) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * Φ i t) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * P uP + (∫ t in 0..T, ∑ i, B.φ i * Φ i t) / k := by
  have hρ : B.IsResidual (fun _ => 0) fun i => c' i 0 :=
    ⟨fun v => by simp, 0, fun i => by simp [h'.start]⟩
  have h1 := oneRun_bounds hT hk hP hPc h hM h'.toIsRun hρ hΦ hint
  simpa [Solid.energy, h'.start] using h1

/-- **J2 (no gap on the law itself).** If the band is a single law that never creeps against an
increase of stress, a trial that follows the law has no gap. The bound of `J1` then tends to the
exact displacement as the extra load shrinks: only the width of the band costs anything. -/
theorem gapLE_zero_of_monotone {M : Set (V × V)}
    (hM : ∀ p ∈ M, ∀ q ∈ M, 0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ) {σ r : V} (h : (σ, r) ∈ M) :
    GapLE M σ r 0 := by
  intro p hp
  have h1 := hM (σ, r) h p hp
  have h2 : ⟪σ - p.1, p.2 - r⟫_ℝ = -⟪σ - p.1, r - p.2⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  simp only at h1
  linarith

/-- **J6 (one curve has no gap).** In a bar let the creep rate be one curve `f` of the stress that
does not decrease. The pairs on the curve never creep against an increase of stress, so a trial on
the curve has no gap (`J2`). -/
theorem gapLE_curve {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) :
    GapLE {p : ℝ × ℝ | p.2 = f p.1} x (f x) 0 := by
  refine gapLE_zero_of_monotone ?_ rfl
  rintro ⟨a, a'⟩ (ha : a' = f a) ⟨b, b'⟩ (hb : b' = f b)
  rw [ha, hb]
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf h)) (sub_nonpos.2 h)
  · exact mul_nonneg (sub_nonneg.2 (hf h)) (sub_nonneg.2 h)

/-- **J5 (time steps with harm).** The statement of `J3` with harm counted in the gap. -/
theorem HarmGapLE.convex {M : Set (V × V)} {g : V → V → ℝ} {σ₀ σ₁ r : V} {Φ₀ Φ₁ a : ℝ}
    (h₀ : HarmGapLE M g σ₀ r Φ₀) (h₁ : HarmGapLE M g σ₁ r Φ₁) (ha : a ∈ Icc (0 : ℝ) 1) :
    HarmGapLE M g ((1 - a) • σ₀ + a • σ₁) r ((1 - a) * Φ₀ + a * Φ₁) := by
  intro p hp
  have h1 : (1 - a) • σ₀ + a • σ₁ - p.1 = (1 - a) • (σ₀ - p.1) + a • (σ₁ - p.1) := by
    module
  rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h2 := mul_le_mul_of_nonneg_left (h₀ p hp) (by linarith [ha.2] : 0 ≤ 1 - a)
  have h3 := mul_le_mul_of_nonneg_left (h₁ p hp) ha.1
  linarith

/-- **J3 (a time step costs nothing in rigour).** While a step of the trial keeps its creep rate and
the load moves on a straight line, so does its stress, and the gap is at most the straight line
between the gaps at the two ends of the step. The integral in `J1` is then at most the trapezoidal
sum over the steps. -/
theorem GapLE.convex {M : Set (V × V)} {σ₀ σ₁ r : V} {Φ₀ Φ₁ a : ℝ} (h₀ : GapLE M σ₀ r Φ₀)
    (h₁ : GapLE M σ₁ r Φ₁) (ha : a ∈ Icc (0 : ℝ) 1) :
    GapLE M ((1 - a) • σ₀ + a • σ₁) r ((1 - a) * Φ₀ + a * Φ₁) := by
  have h1 : ∀ {σ : V} {Φ : ℝ}, GapLE M σ r Φ ↔ HarmGapLE M (fun _ _ => 0) σ r Φ := by
    simp [GapLE, HarmGapLE]
  exact h1.2 ((h1.1 h₀).convex (h1.1 h₁) ha)

/-- **J7 (the trapezoidal rule is an upper bound).** The time is cut into steps at the instants `τ`.
In step `k` the band `M k` and the harm `g k` do not change, the trial keeps the creep rate `r k`,
and its stress goes on a straight line from `σ k` to `σ (k + 1)`. Let `Φ₀ k` and `Φ₁ k` bound the
gap at the two ends of the step. Then there is a bound of the gap for all time, as `J1` and `J4`
need it, whose integral is the trapezoidal sum. -/
theorem HarmGapLE.trapezoid {N : ℕ} {τ : ℕ → ℝ} (hτ : StrictMono τ) {M : ℕ → Set (V × V)}
    {g : ℕ → V → V → ℝ} {σ r : ℕ → V} {Φ₀ Φ₁ : ℕ → ℝ}
    (h₀ : ∀ k < N, HarmGapLE (M k) (g k) (σ k) (r k) (Φ₀ k))
    (h₁ : ∀ k < N, HarmGapLE (M k) (g k) (σ (k + 1)) (r k) (Φ₁ k)) :
    ∃ Φ : ℝ → ℝ, (∀ k < N, ∀ t ∈ Ico (τ k) (τ (k + 1)), HarmGapLE (M k) (g k)
        ((1 - (t - τ k) / (τ (k + 1) - τ k)) • σ k + ((t - τ k) / (τ (k + 1) - τ k)) • σ (k + 1))
        (r k) (Φ t)) ∧
      IntervalIntegrable Φ volume (τ 0) (τ N) ∧
      ∫ t in τ 0..τ N, Φ t = ∑ k ∈ Finset.range N, (τ (k + 1) - τ k) * ((Φ₀ k + Φ₁ k) / 2) := by
  let a : ℕ → ℝ → ℝ := fun k t => (t - τ k) / (τ (k + 1) - τ k)
  let line : ℕ → ℝ → ℝ := fun k t => (1 - a k t) * Φ₀ k + a k t * Φ₁ k
  let Φ : ℝ → ℝ := fun t => ∑ k ∈ Finset.range N, (Ico (τ k) (τ (k + 1))).indicator (line k) t
  have hpos : ∀ k, 0 < τ (k + 1) - τ k := fun k => sub_pos.2 (hτ k.lt_succ_self)
  have hΦ : ∀ k < N, ∀ t ∈ Ico (τ k) (τ (k + 1)), Φ t = line k t := fun k hk t ht => by
    rw [← indicator_of_mem ht (line k)]
    refine Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk) fun j _ hjk =>
      indicator_of_notMem (fun hj => ?_) _
    rcases lt_or_gt_of_ne hjk with h | h
    · exact absurd (hj.2.trans_le (hτ.monotone h)) (not_lt.2 ht.1)
    · exact absurd (ht.2.trans_le (hτ.monotone h)) (not_lt.2 hj.1)
  have hcont : ∀ k, Continuous (line k) := fun k => by
    simp only [line, a]
    fun_prop
  have heq : ∀ k < N, EqOn (line k) Φ (Ioo (τ k) (τ (k + 1))) := fun k hk t ht =>
    (hΦ k hk t (Ioo_subset_Ico_self ht)).symm
  have hint : ∀ k < N, IntervalIntegrable Φ volume (τ k) (τ (k + 1)) := fun k hk =>
    ((hcont k).intervalIntegrable _ _).congr_uIoo fun t ht =>
      heq k hk (by rwa [uIoo_of_le (hτ k.lt_succ_self).le] at ht)
  refine ⟨Φ, fun k hk t ht => ?_, IntervalIntegrable.trans_iterate hint, ?_⟩
  · rw [hΦ k hk t ht]
    refine (h₀ k hk).convex (h₁ k hk) ⟨?_, ?_⟩
    · exact div_nonneg (sub_nonneg.2 ht.1) (hpos k).le
    · exact (div_le_one (hpos k)).2 (by linarith [ht.2])
  · rw [← intervalIntegral.sum_integral_adjacent_intervals hint]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← intervalIntegral.integral_congr_Ioo_of_le (hτ k.lt_succ_self).le
      (heq k (Finset.mem_range.1 hk))]
    have h1 := (hpos k).ne'
    have h2 : ∀ t, line k t = Φ₀ k + (t - τ k) * ((Φ₁ k - Φ₀ k) / (τ (k + 1) - τ k)) := fun t => by
      simp only [line, a]
      ring
    simp only [h2]
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
      intervalIntegral.integral_comp_sub_right (fun t => t), integral_id, smul_eq_mul]
    field_simp
    ring

/-- **J4 (one run bounds the creep damage of every material).** Let `g` be any measure of harm that
grows at a rate set by the stress and the creep rate at each point and instant, for example the
creep rate over the ductility. Run **one** trial of any material under the load itself, and bound at
each point and instant the gap `Φ` that counts `k` times the harm too. Then for every history of
every material in the band, the harm that is summed over the body and the time is at most the total
gap plus the energy of the residual stress that the trial starts with, over `k`. No extra load is
needed, and `g` need not be linear. -/
theorem oneRun_damage {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ} {u u' : ℝ → U}
    {σ c r σ' c' r' : ι → ℝ → V} {M : ι → ℝ → Set (V × V)} {g : ι → ℝ → V → V → ℝ}
    {Φ : ι → ℝ → ℝ} {ρ : ι → V} (hT : 0 ≤ T) (hk : 0 < k)
    (h : B.IsHistory Q m T u σ c r) (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (h' : B.IsRun Q m T u' σ' c' r') (hρ : B.IsResidual ρ fun i => c' i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun x y => k * g i t x y) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * Φ i t) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * g i t (σ i t) (r i t)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * g i t (σ i t) (r i t) ≤
      ((∫ t in 0..T, ∑ i, B.φ i * Φ i t) + B.energy ρ) / k := by
  have hx : ∀ t ∈ Icc 0 T, B.Balances (fun i => σ' i t - σ i t) ((0 : ℝ) • (0 : U →ₗ[ℝ] ℝ)) := by
    intro t ht w
    have h1 := h.equil t ht w
    have h2 := h'.equil t ht w
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib, h1, h2]
    simp
  have hv : ∀ i, ∀ t ∈ Icc 0 T,
      B.S i (σ' i t - σ i t) + (c' i t - c i t) = B.Y i (u' t - u t) := by
    intro i t ht
    simp only [map_sub, ← h.compat i t ht, ← h'.compat i t ht]
    abel
  have hsum : IntegrableOn
      (fun t => ∑ i, B.φ i * Φ i t - k * ∑ i, B.φ i * g i t (σ i t) (r i t)) (Icc 0 T) :=
    hint.sub (hg.const_mul k)
  have hle := B.energy_growth_le hT hx hv (fun i => (h'.cont i).sub (h.cont i))
    (fun i t ht => (h'.rate i t ht).sub (h.rate i t ht)) (fun t ht => by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hΦ i t ht (σ i t, r i t) (hM i t ht)) (B.φ_pos i).le
      rw [neg_sub]
      simp only [mul_add] at h1
      linarith [mul_left_comm k (B.φ i) (g i t (σ i t) (r i t))]) hsum
  have hstart := B.energy_start (e := fun i => c' i 0) (v := u' 0 - u 0) (σP := fun _ => 0)
    (uP := 0) (hx 0 ⟨le_rfl, hT⟩) (fun i => by simpa [h.start] using hv i 0 ⟨le_rfl, hT⟩) hρ
    (fun w => by simp) (fun i => by simp)
  have hend := B.energy_nonneg fun i => σ' i T - σ i T
  have h0 : ∀ {f : ℝ → ℝ}, IntegrableOn f (Icc 0 T) → IntervalIntegrable f volume 0 T :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hf
  rw [intervalIntegral.integral_sub (h0 hint) ((h0 hg).const_mul k),
    intervalIntegral.integral_const_mul] at hle
  simp only [LinearMap.zero_apply, zero_mul, mul_zero, sub_zero] at hle hstart
  rw [le_div_iff₀ hk]
  linarith

/-- **J8 (a displacement is a harm too).** Let `σP` be the elastic stress of a unit load on the
displacement `P`, and let the harm grow at the rate `⟪σP, r⟫`. The harm in the time `T` is then the
displacement `P` at the end, less the part that load and mismatch strain give without creep. So
`J4` with this harm bounds a displacement, as `J1` does. -/
theorem Solid.IsHistory.displacement_eq {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T : ℝ} {u : ℝ → U}
    {σ c r : ι → ℝ → V} {σP : ι → V} {uP : U} (hT : 0 ≤ T) (hP : B.Balances σP P)
    (hPc : ∀ i, B.S i (σP i) = B.Y i uP) (h : B.IsHistory Q m T u σ c r)
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * ⟪σP i, r i t⟫_ℝ) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * ⟪σP i, r i t⟫_ℝ =
      P (u T) - (Q T uP + ∑ i, B.φ i * ⟪σP i, m i T⟫_ℝ) := by
  have hTI : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (f := fun t => ∑ i, B.φ i * ⟪σP i, c i t⟫_ℝ)
    (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (continuousOn_const.inner (h.cont i)))
    (fun t ht => HasDerivWithinAt.fun_sum fun i _ => by
      simpa using ((hasDerivWithinAt_const t (Ioi t) (σP i)).inner ℝ (h.rate i t ht)).const_mul
        (B.φ i)) ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hint)
  have h2 : ∀ i, ⟪σP i, B.Y i (u T)⟫_ℝ =
      ⟪σ i T, B.Y i uP⟫_ℝ + ⟪σP i, c i T⟫_ℝ + ⟪σP i, m i T⟫_ℝ := fun i => by
    rw [← h.compat i T hTI, inner_add_right, inner_add_right, ← hPc i, ← B.symm i, real_inner_comm]
  have h3 : P (u T) = Q T uP + ∑ i, B.φ i * ⟪σP i, c i T⟫_ℝ + ∑ i, B.φ i * ⟪σP i, m i T⟫_ℝ := by
    rw [← hP (u T), ← h.equil T hTI uP]
    simp only [h2, mul_add, Finset.sum_add_distrib]
  rw [h1, h3]
  simp [h.start]

end Part7
