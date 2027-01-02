module

public import Part7.Damage
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The weak form: a body without a mesh

The bounds of `OneRun` are for a finite number of integration points. Here they are for a body: a
measure space of points, of any shape, whose fields have a finite energy. Sums become integrals. The
proof is the one of `OneRun`: the field of stress over a whole body is one vector in the space of
fields with a finite energy, so a body is a structure of a single point.

| Part | Content |
|---|---|
| N | equilibrium in its weak form, and the bounds on displacement and damage of a body |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Part7

/-- **N1 (from equilibrium to the weak form).** In a block with the corners `a` and `b`, in any
number of dimensions, let the stress `σ` be symmetric and balance the force `f` in each unit of
volume, `∑ i, ∂ σ i j / ∂ x i + f j = 0`. Then for every displacement `v` the work of the stress on
the strain of `v` is the work of `f` and of the tractions on the faces of the block. `σ'` and `v'`
are the derivatives. This is the divergence theorem, which gives the same for a body of another
shape. -/
theorem virtualWork_block {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {σ : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ} {v f : (Fin (n + 1) → ℝ) →
      Fin (n + 1) → ℝ} {σ' : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) →
      (Fin (n + 1) → ℝ) →L[ℝ] ℝ} {v' : (Fin (n + 1) → ℝ) → Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hσ : ∀ i j, ContinuousOn (fun x => σ x i j) (Icc a b))
    (hv : ∀ j, ContinuousOn (fun x => v x j) (Icc a b))
    (hσ' : ∀ x ∈ pi univ fun i => Ioo (a i) (b i), ∀ i j,
      HasFDerivAt (fun y => σ y i j) (σ' x i j) x)
    (hv' : ∀ x ∈ pi univ fun i => Ioo (a i) (b i), ∀ j, HasFDerivAt (fun y => v y j) (v' x j) x)
    (hsymm : ∀ x ∈ Icc a b, ∀ i j, σ x i j = σ x j i)
    (hbal : ∀ x ∈ Icc a b, ∀ j, ∑ i, σ' x i j (Pi.single i 1) + f x j = 0)
    (hwork : IntegrableOn (fun x => ∑ i, ∑ j, σ x i j *
      ((v' x j (Pi.single i 1) + v' x i (Pi.single j 1)) / 2)) (Icc a b))
    (hforce : IntegrableOn (fun x => ∑ j, f x j * v x j) (Icc a b)) :
    ∫ x in Icc a b, ∑ i, ∑ j, σ x i j *
        ((v' x j (Pi.single i 1) + v' x i (Pi.single j 1)) / 2) =
      (∫ x in Icc a b, ∑ j, f x j * v x j) +
        ∑ i, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            ∑ j, σ (i.insertNth (b i) x) i j * v (i.insertNth (b i) x) j) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            ∑ j, σ (i.insertNth (a i) x) i j * v (i.insertNth (a i) x) j) := by
  -- the traction does work at the rate `σ v`, whose divergence is the sum of the two works
  have hdiv : ∀ x ∈ Icc a b, ∑ i, (∑ j, (σ x i j • v' x j + v x j • σ' x i j)) (Pi.single i 1) =
      ∑ i, ∑ j, σ x i j * ((v' x j (Pi.single i 1) + v' x i (Pi.single j 1)) / 2) -
        ∑ j, f x j * v x j := by
    intro x hx
    have h0 : ∀ i, (∑ j, (σ x i j • v' x j + v x j • σ' x i j)) (Pi.single i 1) =
        ∑ j, σ x i j * v' x j (Pi.single i 1) + ∑ j, v x j * σ' x i j (Pi.single i 1) := by
      simp [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_add_distrib]
    have h1 : ∑ i, ∑ j, v x j * σ' x i j (Pi.single i 1) = -∑ j, f x j * v x j := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      linear_combination v x j * hbal x hx j
    have h2 : ∑ i, ∑ j, σ x i j * v' x i (Pi.single j 1) =
        ∑ i, ∑ j, σ x i j * v' x j (Pi.single i 1) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hsymm x hx j i]
    have h3 : ∑ i, ∑ j, σ x i j * ((v' x j (Pi.single i 1) + v' x i (Pi.single j 1)) / 2) =
        (∑ i, ∑ j, σ x i j * v' x j (Pi.single i 1) +
          ∑ i, ∑ j, σ x i j * v' x i (Pi.single j 1)) / 2 := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h3, h2]
    ring
  have hmain := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => ∑ j, σ x i j * v x j) (fun i x => ∑ j, (σ x i j • v' x j + v x j • σ' x i j)) ∅
    countable_empty
    (fun i x hx => tendsto_finsetSum _ fun j _ => (hσ i j).mul (hv j) x hx)
    (fun x hx i => HasFDerivAt.fun_sum fun j _ => (hσ' x hx.1 i j).mul (hv' x hx.1 j))
    ((hwork.sub hforce).congr_fun (fun x hx => (hdiv x hx).symm) measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc hdiv, integral_sub hwork hforce] at hmain
  linarith

/-- What `N1` asks of the fields in a block: the stress `σ` is symmetric, continuous up to the faces
and differentiable inside, it balances the force `f`, and the displacement `v` is differentiable
inside. `σ'` and `v'` are the derivatives. -/
structure BalancesInBlock {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (σ : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (f v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (σ' : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (v' : (Fin (n + 1) → ℝ) → Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ) : Prop where
  le : a ≤ b
  contσ : ∀ i j, ContinuousOn (fun x => σ x i j) (Icc a b)
  contv : ∀ j, ContinuousOn (fun x => v x j) (Icc a b)
  derivσ : ∀ x ∈ pi univ fun i => Ioo (a i) (b i), ∀ i j,
    HasFDerivAt (fun y => σ y i j) (σ' x i j) x
  derivv : ∀ x ∈ pi univ fun i => Ioo (a i) (b i), ∀ j, HasFDerivAt (fun y => v y j) (v' x j) x
  symm : ∀ x ∈ Icc a b, ∀ i j, σ x i j = σ x j i
  bal : ∀ x ∈ Icc a b, ∀ j, ∑ i, σ' x i j (Pi.single i 1) + f x j = 0
  work : IntegrableOn (fun x => ∑ i, ∑ j, σ x i j *
    ((v' x j (Pi.single i 1) + v' x i (Pi.single j 1)) / 2)) (Icc a b)
  force : IntegrableOn (fun x => ∑ j, f x j * v x j) (Icc a b)

/-- The work of the tractions `σ` on the displacement `v` over the face `x i = z` of a block. -/
noncomputable def faceWork {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (σ : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) (z : ℝ) : ℝ :=
  ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    ∑ j, σ (i.insertNth z x) i j * v (i.insertNth z x) j

/-- **N5 (the weak form across the end of a layer).** Two blocks share the face `x k = z`: the layer
below it and the metal above. In each the stress is as in `N1`. On the shared face the tractions of
the two agree, but the other stresses may jump. Then the weak form holds for both blocks together:
the shared face does no work, and only the outer faces are left. -/
theorem virtualWork_layers {n : ℕ} {a b : Fin (n + 1) → ℝ} {k : Fin (n + 1)} {z : ℝ}
    {σ₁ σ₂ : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {f₁ f₂ v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {σ₁' σ₂' : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {v₁' v₂' : (Fin (n + 1) → ℝ) → Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (h₁ : BalancesInBlock a (Function.update b k z) σ₁ f₁ v σ₁' v₁')
    (h₂ : BalancesInBlock (Function.update a k z) b σ₂ f₂ v σ₂' v₂')
    (hface : ∀ x ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), ∀ j,
      σ₁ (k.insertNth z x) k j = σ₂ (k.insertNth z x) k j) :
    (∫ x in Icc a (Function.update b k z), ∑ i, ∑ j, σ₁ x i j *
        ((v₁' x j (Pi.single i 1) + v₁' x i (Pi.single j 1)) / 2)) +
      (∫ x in Icc (Function.update a k z) b, ∑ i, ∑ j, σ₂ x i j *
        ((v₂' x j (Pi.single i 1) + v₂' x i (Pi.single j 1)) / 2)) =
      (∫ x in Icc a (Function.update b k z), ∑ j, f₁ x j * v x j) +
        (∫ x in Icc (Function.update a k z) b, ∑ j, f₂ x j * v x j) +
        (faceWork a b σ₂ v k (b k) - faceWork a b σ₁ v k (a k)) +
        ∑ i ∈ Finset.univ.erase k,
          ((faceWork a (Function.update b k z) σ₁ v i (b i) -
              faceWork a (Function.update b k z) σ₁ v i (a i)) +
            (faceWork (Function.update a k z) b σ₂ v i (b i) -
              faceWork (Function.update a k z) b σ₂ v i (a i))) := by
  have h3 := virtualWork_block h₁.le h₁.contσ h₁.contv h₁.derivσ h₁.derivv h₁.symm h₁.bal h₁.work
    h₁.force
  have h4 := virtualWork_block h₂.le h₂.contσ h₂.contv h₂.derivσ h₂.derivv h₂.symm h₂.bal h₂.work
    h₂.force
  have h5 : ∀ c : Fin (n + 1) → ℝ, Function.update c k z ∘ k.succAbove = c ∘ k.succAbove :=
    fun c => funext fun i => by simp
  have h6 : faceWork a b σ₁ v k z = faceWork a b σ₂ v k z :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => by simp only [hface x hx]
  rw [h3, h4, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_add_distrib]
  simp only [h5, Function.update_self]
  have h7 : ∀ i ∈ Finset.univ.erase k, Function.update b k z i = b i ∧
      Function.update a k z i = a i := fun i hi => by
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h8 := Finset.sum_congr rfl fun i hi => show
    faceWork a (Function.update b k z) σ₁ v i (Function.update b k z i) -
        faceWork a (Function.update b k z) σ₁ v i (a i) =
      faceWork a (Function.update b k z) σ₁ v i (b i) -
        faceWork a (Function.update b k z) σ₁ v i (a i) by rw [(h7 i hi).1]
  have h9 := Finset.sum_congr rfl fun i hi => show
    faceWork (Function.update a k z) b σ₂ v i (b i) -
        faceWork (Function.update a k z) b σ₂ v i (Function.update a k z i) =
      faceWork (Function.update a k z) b σ₂ v i (b i) -
        faceWork (Function.update a k z) b σ₂ v i (a i) by rw [(h7 i hi).2]
  simp only [faceWork] at h6 h8 h9 ⊢
  linarith

/-- **N6 (all weights together give the damage at almost every point).** Two fields of damage with
the same weak form for the weight of every region are the same at almost every point. -/
theorem ae_eq_of_weights {X : Type*} [MeasurableSpace X] {μ : Measure X} {ω ω' : X → ℝ}
    (hω : Integrable ω μ) (hω' : Integrable ω' μ)
    (h : ∀ Z, MeasurableSet Z → ∫ x, Z.indicator 1 x * ω x ∂μ = ∫ x, Z.indicator 1 x * ω' x ∂μ) :
    ω =ᵐ[μ] ω' := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hω hω' fun Z hZ _ => ?_
  have h1 : ∀ f : X → ℝ, ∫ x in Z, f x ∂μ = ∫ x, Z.indicator 1 x * f x ∂μ := fun f => by
    rw [← integral_indicator hZ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Z <;> simp [hx]
  rw [h1, h1, h Z hZ]

variable {X U V : Type*} [MeasurableSpace X] {μ : Measure X} [AddCommGroup U] [Module ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A body.** Its points `x` have the volume `μ`. A displacement `u` has a field of strain with a
finite energy. The compliance `S x` may differ from point to point, as in a layer or a weld: it is
symmetric, no larger than `C` and no smaller than `s > 0`. -/
structure Body (X U V : Type*) [MeasurableSpace X] (μ : Measure X) [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- Compliance at each point: the elastic strain of a stress. -/
  S : X → V →L[ℝ] V
  /-- Field of strain of a displacement. -/
  strain : U →ₗ[ℝ] Lp V 2 μ
  /-- Lower bound of the compliance. -/
  s : ℝ
  /-- Upper bound of the compliance. -/
  C : ℝ
  s_pos : 0 < s
  meas : AEStronglyMeasurable S μ
  bounded : ∀ᵐ x ∂μ, ‖S x‖ ≤ C
  symm : ∀ᵐ x ∂μ, ∀ a b, ⟪S x a, b⟫_ℝ = ⟪a, S x b⟫_ℝ
  coercive : ∀ᵐ x ∂μ, ∀ a, s * ‖a‖ ^ 2 ≤ ⟪S x a, a⟫_ℝ

variable (B : Body X U V μ)

theorem Body.memLp_compliance (f : Lp V 2 μ) : MemLp (fun x => B.S x (f x)) 2 μ := by
  refine MemLp.of_le_mul (c := B.C) (Lp.memLp f)
    ((ContinuousLinearMap.id ℝ (V →L[ℝ] V)).aestronglyMeasurable_comp₂ B.meas
      (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [B.bounded] with x hx
  exact (B.S x).le_of_opNorm_le hx _

/-- The elastic strain of a field of stress. -/
noncomputable def Body.compliance : Lp V 2 μ →ₗ[ℝ] Lp V 2 μ where
  toFun f := (B.memLp_compliance f).toLp
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(B.memLp_compliance (f + g)).coeFn_toLp, (B.memLp_compliance f).coeFn_toLp,
      (B.memLp_compliance g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add (B.memLp_compliance f).toLp (B.memLp_compliance g).toLp] with x h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
  map_smul' k f := by
    refine Lp.ext ?_
    filter_upwards [(B.memLp_compliance (k • f)).coeFn_toLp, (B.memLp_compliance f).coeFn_toLp,
      Lp.coeFn_smul k f, Lp.coeFn_smul k (B.memLp_compliance f).toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul]

theorem Body.coeFn_compliance (f : Lp V 2 μ) : B.compliance f =ᵐ[μ] fun x => B.S x (f x) :=
  (B.memLp_compliance f).coeFn_toLp

/-- The body as a structure of one point, whose stress is the whole field. -/
noncomputable def Body.toSolid : Solid Unit U (Lp V 2 μ) where
  φ _ := 1
  S _ := B.compliance
  Y _ := B.strain
  s _ := B.s
  φ_pos _ := one_pos
  s_pos _ := B.s_pos
  symm _ f g := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [B.symm, B.coeFn_compliance f, B.coeFn_compliance g] with x h1 h2 h3
    rw [h2, h3, h1]
  coercive _ f := by
    rw [L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae ((L2.integrable_inner f f).const_mul _) (L2.integrable_inner _ f) ?_
    filter_upwards [B.coercive, B.coeFn_compliance f] with x h1 h2
    rw [h2, real_inner_self_eq_norm_sq]
    exact h1 _

/-- The stress `σ` balances the load `Q` in the weak form: it does the work of the load on every
displacement. -/
def Body.Balances (σ : Lp V 2 μ) (Q : U →ₗ[ℝ] ℝ) : Prop :=
  ∀ v, ∫ x, ⟪σ x, B.strain v x⟫_ℝ ∂μ = Q v

/-- **A run** of the body under the load `Q` and the mismatch strain `m`. The strain is the sum of
the elastic strain, the creep strain `c` and `m` at almost every point. The field `c` is continuous
in time and has the rate `r` from the right. -/
structure Body.IsRun (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ℝ → Lp V 2 μ) (T : ℝ) (u : ℝ → U)
    (σ c r : ℝ → Lp V 2 μ) : Prop where
  equil : ∀ t ∈ Icc 0 T, B.Balances (σ t) (Q t)
  compat : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, B.S x (σ t x) + c t x + m t x = B.strain (u t) x
  cont : ContinuousOn c (Icc 0 T)
  rate : ∀ t ∈ Ioo 0 T, HasDerivWithinAt c (r t) (Ioi t) t

/-- **A creep history** of the body: a run from no creep strain at time 0. -/
structure Body.IsHistory (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ℝ → Lp V 2 μ) (T : ℝ) (u : ℝ → U)
    (σ c r : ℝ → Lp V 2 μ) : Prop extends B.IsRun Q m T u σ c r where
  start : c 0 = 0

/-- `ρ` is the residual stress that the creep strain `e` leaves in the body without load. -/
def Body.IsResidual (ρ e : Lp V 2 μ) : Prop :=
  B.Balances ρ 0 ∧ ∃ w, ∀ᵐ x ∂μ, B.S x (ρ x) + e x = B.strain w x

/-- The elastic energy of a field of stress. -/
noncomputable def Body.energy (σ : Lp V 2 μ) : ℝ := (∫ x, ⟪B.S x (σ x), σ x⟫_ℝ ∂μ) / 2

variable {B}

theorem Body.balances_iff {σ : Lp V 2 μ} {Q : U →ₗ[ℝ] ℝ} :
    B.toSolid.Balances (fun _ => σ) Q ↔ B.Balances σ Q := by
  simp [Solid.Balances, Balances, toSolid, L2.inner_def]

theorem Body.energy_eq (σ : Lp V 2 μ) : B.toSolid.energy (fun _ => σ) = B.energy σ := by
  simp only [Solid.energy, energy, toSolid, Finset.univ_unique, Finset.sum_singleton, one_mul,
    L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [B.coeFn_compliance σ] with x h
  rw [h]

theorem Body.compat_field {σ c m e : Lp V 2 μ} (h : ∀ᵐ x ∂μ, B.S x (σ x) + c x + m x = e x) :
    B.compliance σ + c + m = e := by
  refine Lp.ext ?_
  filter_upwards [h, B.coeFn_compliance σ, Lp.coeFn_add (B.compliance σ + c) m,
    Lp.coeFn_add (B.compliance σ) c] with x h1 h2 h3 h4
  rw [h3, Pi.add_apply, h4, Pi.add_apply, h2, h1]

theorem Body.IsRun.toSolid {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ℝ → Lp V 2 μ} {T : ℝ} {u : ℝ → U}
    {σ c r : ℝ → Lp V 2 μ} (h : B.IsRun Q m T u σ c r) :
    B.toSolid.IsRun Q (fun _ => m) T u (fun _ => σ) (fun _ => c) (fun _ => r) where
  equil t ht := balances_iff.2 (h.equil t ht)
  compat _ t ht := compat_field (h.compat t ht)
  cont _ := h.cont
  rate _ := h.rate

theorem Body.IsHistory.toSolid {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ℝ → Lp V 2 μ} {T : ℝ} {u : ℝ → U}
    {σ c r : ℝ → Lp V 2 μ} (h : B.IsHistory Q m T u σ c r) :
    B.toSolid.IsHistory Q (fun _ => m) T u (fun _ => σ) (fun _ => c) (fun _ => r) :=
  { h.toIsRun.toSolid with start := fun _ => h.start }

theorem Body.IsResidual.toSolid {ρ e : Lp V 2 μ} (h : B.IsResidual ρ e) :
    B.toSolid.IsResidual (fun _ => ρ) fun _ => e := by
  obtain ⟨h1, w, h2⟩ := h
  refine ⟨balances_iff.2 h1, w, fun _ => ?_⟩
  refine Lp.ext ?_
  filter_upwards [h2, B.coeFn_compliance ρ, Lp.coeFn_add (B.compliance ρ) e] with x h3 h4 h5
  change (B.compliance ρ + e) x = B.strain w x
  rw [h5, Pi.add_apply, h4, h3]

/-- The gap of a body is at most the integral of the gaps of its points. -/
theorem Body.inner_add_le {σ σ' r r' : Lp V 2 μ} {G Φ : X → ℝ} (hG : Integrable G μ)
    (hΦ : Integrable Φ μ) (h : ∀ᵐ x ∂μ, ⟪σ' x - σ x, r x - r' x⟫_ℝ + G x ≤ Φ x) :
    ⟪σ' - σ, r - r'⟫_ℝ + ∫ x, G x ∂μ ≤ ∫ x, Φ x ∂μ := by
  rw [L2.inner_def, ← integral_add (L2.integrable_inner _ _) hG]
  refine integral_mono_ae ((L2.integrable_inner _ _).add hG) hΦ ?_
  filter_upwards [h, Lp.coeFn_sub σ' σ, Lp.coeFn_sub r r'] with x h1 h2 h3
  simpa only [h2, h3, Pi.sub_apply] using h1

/-- **N2 (one run bounds the displacements of a body).** The statement of `J1` without a mesh. The
gap `Φ` of the trial is a field, and its integral over the body takes the place of the sum. -/
theorem Body.oneRun_bounds {P : U →ₗ[ℝ] ℝ} {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ℝ → Lp V 2 μ} {T k : ℝ}
    {u u' : ℝ → U} {σ c r σ' c' r' : ℝ → Lp V 2 μ} {M : X → ℝ → Set (V × V)} {Φ : ℝ → X → ℝ}
    {σP ρ : Lp V 2 μ} {uP : U} (hT : 0 ≤ T) (hk : 0 < k) (hP : B.Balances σP P)
    (hPc : ∀ᵐ x ∂μ, B.S x (σP x) = B.strain uP x) (h : B.IsHistory Q m T u σ c r)
    (hM : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (σ t x, r t x) ∈ M x t)
    (h' : B.IsRun (fun t => Q t + k • P) m T u' σ' c' r') (hρ : B.IsResidual ρ (c' 0))
    (hΦ : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, GapLE (M x t) (σ' t x) (r' t x) (Φ t x))
    (hint : ∀ t ∈ Ioo 0 T, Integrable (Φ t) μ)
    (hint' : IntegrableOn (fun t => ∫ x, Φ t x ∂μ) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * P uP + (∫ t in 0..T, ∫ x, Φ t x ∂μ) / k +
      (B.energy ρ / k - ∫ x, ⟪σP x, c' 0 x⟫_ℝ ∂μ) := by
  have hPc' : B.compliance σP = B.strain uP := by
    refine Lp.ext ?_
    filter_upwards [hPc, B.coeFn_compliance σP] with x h1 h2
    rw [h2, h1]
  have h1 := Part7.oneRun_bounds (B := B.toSolid) (M := fun _ t => {(σ t, r t)})
    (Φ := fun _ t => ∫ x, Φ t x ∂μ) hT hk (balances_iff.2 hP) (fun _ => hPc') h.toSolid
    (fun _ _ _ => rfl) h'.toSolid hρ.toSolid (fun _ t ht p hp => by
      rw [mem_singleton_iff.1 hp]
      have h2 := inner_add_le (integrable_zero X ℝ μ) (hint t ht) (σ := σ t) (σ' := σ' t)
        (r := r t) (r' := r' t) (by
          filter_upwards [hM t ht, hΦ t ht] with x h3 h4
          simpa using h4 _ h3)
      simpa using h2) (by simpa [toSolid] using hint')
  rw [energy_eq] at h1
  simpa [toSolid, L2.inner_def] using h1

/-- **N3 (one run bounds the damage of a body).** The statement of `J4` without a mesh: the harm `g`
of every material in the band, over the body and the time, is at most the total gap of one trial run
plus the energy of the residual stress that it starts with, over `k`. -/
theorem Body.oneRun_damage {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ℝ → Lp V 2 μ} {T k : ℝ} {u u' : ℝ → U}
    {σ c r σ' c' r' : ℝ → Lp V 2 μ} {M : X → ℝ → Set (V × V)} {g : X → ℝ → V → V → ℝ}
    {Φ : ℝ → X → ℝ} {ρ : Lp V 2 μ} (hT : 0 ≤ T) (hk : 0 < k) (h : B.IsHistory Q m T u σ c r)
    (hM : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (σ t x, r t x) ∈ M x t) (h' : B.IsRun Q m T u' σ' c' r')
    (hρ : B.IsResidual ρ (c' 0))
    (hΦ : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ,
      HarmGapLE (M x t) (fun a b => k * g x t a b) (σ' t x) (r' t x) (Φ t x))
    (hint : ∀ t ∈ Ioo 0 T, Integrable (Φ t) μ)
    (hint' : IntegrableOn (fun t => ∫ x, Φ t x ∂μ) (Icc 0 T))
    (hg : ∀ t ∈ Ioo 0 T, Integrable (fun x => g x t (σ t x) (r t x)) μ)
    (hg' : IntegrableOn (fun t => ∫ x, g x t (σ t x) (r t x) ∂μ) (Icc 0 T)) :
    ∫ t in 0..T, ∫ x, g x t (σ t x) (r t x) ∂μ ≤
      ((∫ t in 0..T, ∫ x, Φ t x ∂μ) + B.energy ρ) / k := by
  have h1 := Part7.oneRun_damage (B := B.toSolid) (M := fun _ t => {(σ t, r t)})
    (g := fun _ t _ _ => ∫ x, g x t (σ t x) (r t x) ∂μ) (Φ := fun _ t => ∫ x, Φ t x ∂μ) hT hk
    h.toSolid (fun _ _ _ => rfl) h'.toSolid hρ.toSolid (fun _ t ht p hp => by
      rw [mem_singleton_iff.1 hp, ← integral_const_mul]
      refine inner_add_le ((hg t ht).const_mul k) (hint t ht) ?_
      filter_upwards [hM t ht, hΦ t ht] with x h3 h4 using h4 _ h3)
    (by simpa [toSolid] using hint') (by simpa [toSolid] using hg')
  rw [energy_eq] at h1
  simpa [toSolid] using h1

/-- **N7 (a displacement of a body is a harm too).** The statement of `J8` without a mesh. For the
harm that grows at the rate `⟪σP, r⟫` at each point, with the elastic stress `σP` of a unit load on
the displacement `P`, the harm in the time `T` is the displacement `P` at the end, less the part
that load and mismatch strain give without creep. So `N3` with this harm bounds a displacement. -/
theorem Body.IsHistory.displacement_eq {P : U →ₗ[ℝ] ℝ} {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ℝ → Lp V 2 μ}
    {T : ℝ} {u : ℝ → U} {σ c r : ℝ → Lp V 2 μ} {σP : Lp V 2 μ} {uP : U} (hT : 0 ≤ T)
    (hP : B.Balances σP P) (hPc : ∀ᵐ x ∂μ, B.S x (σP x) = B.strain uP x)
    (h : B.IsHistory Q m T u σ c r)
    (hint : IntegrableOn (fun t => ∫ x, ⟪σP x, r t x⟫_ℝ ∂μ) (Icc 0 T)) :
    ∫ t in 0..T, ∫ x, ⟪σP x, r t x⟫_ℝ ∂μ = P (u T) - (Q T uP + ∫ x, ⟪σP x, m T x⟫_ℝ ∂μ) := by
  have hPc' : B.compliance σP = B.strain uP := by
    refine Lp.ext ?_
    filter_upwards [hPc, B.coeFn_compliance σP] with x h1 h2
    rw [h2, h1]
  have h1 := h.toSolid.displacement_eq hT (balances_iff.2 hP) (fun _ => hPc')
    (by simpa [Body.toSolid, L2.inner_def] using hint)
  simpa [Body.toSolid, L2.inner_def] using h1

/-- **N4 (the weak form of creep damage, and its bound).** At the point `x` the damage by ductility
exhaustion is `ω x = ∫ s ‖r‖ / δ dt`. Its weak form asks for the integral of `ω` with a weight `w ≥
0`, for example the mean over a region. This is at most the bound of `N3`, in every material of the
band whose ductility `δ` is nowhere below `δmin`. -/
theorem Body.weakDamage_le [SFinite μ] {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ℝ → Lp V 2 μ} {T k s : ℝ}
    {u u' : ℝ → U} {σ c r σ' c' r' : ℝ → Lp V 2 μ} {M : X → ℝ → Set (V × V)} {δ : X → ℝ → ℝ}
    {δmin w : X → ℝ} {Φ : ℝ → X → ℝ} {ρ : Lp V 2 μ} (hT : 0 ≤ T) (hk : 0 < k) (hs : 0 ≤ s)
    (hw : ∀ x, 0 ≤ w x) (hδ : ∀ x, 0 < δmin x) (hmin : ∀ x, ∀ t ∈ Ioo 0 T, δmin x ≤ δ x t)
    (h : B.IsHistory Q m T u σ c r) (hM : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (σ t x, r t x) ∈ M x t)
    (h' : B.IsRun Q m T u' σ' c' r') (hρ : B.IsResidual ρ (c' 0))
    (hΦ : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, HarmGapLE (M x t)
      (fun _ y => k * (w x * (s * ‖y‖ / δmin x))) (σ' t x) (r' t x) (Φ t x))
    (hint : ∀ t ∈ Ioo 0 T, Integrable (Φ t) μ)
    (hint' : IntegrableOn (fun t => ∫ x, Φ t x ∂μ) (Icc 0 T))
    (hg : ∀ t ∈ Ioo 0 T, Integrable (fun x => w x * (s * ‖r t x‖ / δ x t)) μ)
    (hg' : Integrable (Function.uncurry fun t x => w x * (s * ‖r t x‖ / δ x t))
      ((volume.restrict (Ioc 0 T)).prod μ)) :
    ∫ x, w x * (∫ t in 0..T, s * ‖r t x‖ / δ x t) ∂μ ≤
      ((∫ t in 0..T, ∫ x, Φ t x ∂μ) + B.energy ρ) / k := by
  have h1 : ∫ x, w x * (∫ t in 0..T, s * ‖r t x‖ / δ x t) ∂μ =
      ∫ t in 0..T, ∫ x, w x * (s * ‖r t x‖ / δ x t) ∂μ := by
    simp only [intervalIntegral.integral_of_le hT, ← integral_const_mul]
    exact (integral_integral_swap hg').symm
  rw [h1]
  refine oneRun_damage (g := fun x t _ y => w x * (s * ‖y‖ / δ x t)) hT hk h hM h' hρ
    (fun t ht => ?_) hint hint' hg ?_
  · filter_upwards [hΦ t ht] with x hx p hp
    have h2 : s * ‖p.2‖ / δ x t ≤ s * ‖p.2‖ / δmin x :=
      div_le_div_of_nonneg_left (mul_nonneg hs (norm_nonneg _)) (hδ x) (hmin x t ht)
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hw x)) hk.le
    exact (add_le_add_right h3 _).trans (hx p hp)
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg'.integral_prod_left

end Part7
