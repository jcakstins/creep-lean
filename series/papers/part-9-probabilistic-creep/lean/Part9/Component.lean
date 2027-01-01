module

public import Part7.OneRun
public import Part9.Population

/-!
# From tested casts to components

A band of width `l` is a set of stresses, creep rates and damage rates. The tested casts say how
wide it has to be, and one trial analysis of a component bounds its damage for every material in
the band of that width. Together they bound the damage of a component made from an untested cast.
No creep law, no distribution and no correlation between creep rate and ductility is chosen.

| Part | Content |
|---|---|
| C | the damage of one, or of all, components made from an untested cast |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace Part9

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A component** with its loads and its data. The body is an elastic structure of points under
the load `load` and the mismatch strain `mismatch` for the time `time`. The mean damage of a region
is asked for: `weight` picks the region and makes the sum its mean. `band l i t` holds the triples
of stress, creep rate and damage rate that a band of width `l` allows at the point `i` at the time
`t`: the temperature there is known. -/
structure Component (V L : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The points of the body, finitely many. -/
  Point : Type
  /-- The displacements that the supports allow. -/
  Move : Type
  [points : Fintype Point]
  [group : AddCommGroup Move]
  [module : Module ℝ Move]
  /-- The elastic structure. -/
  body : Part7.Solid Point Move V
  /-- The load at a time, as its virtual work on a displacement. -/
  load : ℝ → Move →ₗ[ℝ] ℝ
  /-- The strain that neither stress nor creep causes, such as the thermal strain. -/
  mismatch : Point → ℝ → V
  /-- The duration of the load. -/
  time : ℝ
  time_nonneg : 0 ≤ time
  /-- The weight of a point in the mean damage. It is zero outside the region. -/
  weight : Point → ℝ
  /-- The triples of stress, creep rate and damage rate that a band of a given width allows. -/
  band : L → Point → ℝ → Set (V × V × ℝ)

attribute [instance] Component.points Component.group Component.module

/-- **What one cast does in a component**: a creep history from no creep strain, and the damage rate
at each point and time. Nothing is said about where the creep rate and the damage rate come from. -/
structure Component.Course (A : Component V L) where
  /-- The displacements. -/
  move : ℝ → A.Move
  /-- The stress. -/
  stress : A.Point → ℝ → V
  /-- The creep strain. -/
  creep : A.Point → ℝ → V
  /-- The creep rate. -/
  rate : A.Point → ℝ → V
  /-- The damage rate. -/
  damageRate : A.Point → ℝ → ℝ
  history : A.body.IsHistory A.load A.mismatch A.time move stress creep rate
  integrable : IntegrableOn
    (fun t => ∑ i, A.body.φ i * (A.weight i * damageRate i t)) (Icc 0 A.time)

/-- The mean damage of the region at the end. -/
noncomputable def Component.Course.damage {A : Component V L} (c : A.Course) : ℝ :=
  ∫ t in 0..A.time, ∑ i, A.body.φ i * (A.weight i * c.damageRate i t)

/-- The cast **stays in the band** of width `l`: at every point and time its stress, creep rate and
damage rate are a triple that the band allows. -/
def Component.Course.StaysIn {A : Component V L} (c : A.Course) (l : L) : Prop :=
  ∀ i, ∀ t ∈ Ioo 0 A.time, (c.stress i t, c.rate i t, c.damageRate i t) ∈ A.band l i t

/-- **A trial analysis** for the band of width `l`: a run of any material, and at each point and
time a number `gap` that bounds `⟪σ' - x, y - r'⟫ + k w d` for every triple `(x, y, d)` of the
band. `rest` is the residual stress that the creep strain at the start of the trial leaves. -/
structure Component.Trial (A : Component V L) (l : L) where
  /-- The factor `k` of the damage rate. -/
  factor : ℝ
  /-- The displacements of the trial. -/
  move : ℝ → A.Move
  /-- The stress `σ'` of the trial. -/
  stress : A.Point → ℝ → V
  /-- The creep strain of the trial. It need not start from zero. -/
  creep : A.Point → ℝ → V
  /-- The creep rate `r'` of the trial. -/
  rate : A.Point → ℝ → V
  /-- The residual stress that the creep strain at the start leaves. -/
  rest : A.Point → V
  /-- The bound of the distance between the trial and the band. -/
  gap : A.Point → ℝ → ℝ
  factor_pos : 0 < factor
  run : A.body.IsRun A.load A.mismatch A.time move stress creep rate
  residual : A.body.IsResidual rest fun i => creep i 0
  gap_le : ∀ i, ∀ t ∈ Ioo 0 A.time, ∀ p ∈ A.band l i t,
    ⟪stress i t - p.1, p.2.1 - rate i t⟫_ℝ + factor * (A.weight i * p.2.2) ≤ gap i t
  integrable : IntegrableOn (fun t => ∑ i, A.body.φ i * gap i t) (Icc 0 A.time)

/-- The bound of the trial: the total gap and the energy of the residual stress, over the factor. -/
noncomputable def Component.Trial.bound {A : Component V L} {l : L} (t : A.Trial l) : ℝ :=
  ((∫ s in 0..A.time, ∑ i, A.body.φ i * t.gap i s) + A.body.energy t.rest) / t.factor

/-- **C1 (one trial bounds the damage of every cast in the band).** Creep rate and damage rate may
be tied to each other in any way that the band allows. -/
theorem Component.Trial.damage_le {A : Component V L} {l : L} (t : A.Trial l) {c : A.Course}
    (h : c.StaysIn l) : c.damage ≤ t.bound := by
  refine Part7.oneRun_damage (M := fun i s => {(c.stress i s, c.rate i s)})
    (g := fun i s _ _ => A.weight i * c.damageRate i s) A.time_nonneg t.factor_pos c.history
    (fun i s _ => rfl) t.run t.residual (fun i s hs p hp => ?_) t.integrable c.integrable
  obtain rfl := hp
  exact t.gap_le i s hs _ (h i s hs)

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}

/-- **C2 (every component of the next cast).** Of `m + 1` exchangeable casts the first `m` are
tested. The score `S i` of a cast is the width of the band that it needs. Let `J` be any family of
components made from the last cast, however many, each with its own shape, loads, temperature and
region. The last cast stays, in all of them, in every band at least as wide as its score. Each
component has a trial analysis for each width. The chance that the damage of any one of the
components exceeds the bound for the highest score of the tested casts is at most `1 / (m + 1)`,
for the second highest score `2 / (m + 1)`, and so on. -/
theorem every_component {S : Fin (m + 1) → Ω → ℝ} (h : Exchangeable μ S)
    (hS : ∀ i, Measurable (S i)) (k : Fin m) (A : J → Component V ℝ)
    (c : ∀ j, Ω → (A j).Course) (hc : ∀ j ω, ∀ l, S (Fin.last m) ω ≤ l → (c j ω).StaysIn l)
    (t : ∀ j l, (A j).Trial l) :
    μ.real {ω | ∃ j, (t j (highest (fun i => S i.castSucc ω) k)).bound < (c j ω).damage} ≤
      ((k : ℝ) + 1) / (m + 1) := by
  refine (measureReal_mono ?_).trans (next_cast h hS k)
  rintro ω ⟨j, hj⟩
  by_contra h1
  exact absurd ((t j _).damage_le (hc j ω _ (not_lt.1 h1))) (not_le.2 hj)

/-- **C3 (a component of several casts).** Of `m + p` exchangeable casts the first `m` are tested.
The components of the family `J` are made from the other `p`, for example the parts of a weld or all
pipes of a plant. Every one of them stays in a band that is at least as wide as the score of each of
the `p` casts. The chance that the damage of any component exceeds the bound for the highest score
of the tested casts is at most `p / (m + p)`. -/
theorem component_of_several_casts {p : ℕ} [NeZero m] {S : Fin (m + p) → Ω → ℝ}
    (h : Exchangeable μ S) (hS : ∀ i, Measurable (S i)) (A : J → Component V ℝ)
    (c : ∀ j, Ω → (A j).Course)
    (hc : ∀ j ω, ∀ l, (∀ q : Fin p, S (q.natAdd m) ω ≤ l) → (c j ω).StaysIn l)
    (t : ∀ j l, (A j).Trial l) :
    μ.real {ω | ∃ j, (t j (highest (fun i : Fin m => S (i.castAdd p) ω) 0)).bound <
      (c j ω).damage} ≤ (p : ℝ) / (m + p) := by
  refine (measureReal_mono ?_).trans (several_casts (NeZero.pos m) h hS)
  rintro ω ⟨j, hj⟩
  by_contra h1
  refine absurd ((t j _).damage_le (hc j ω _ fun q => ?_)) (not_le.2 hj)
  simp only [mem_ofPred_eq, not_exists, not_forall, not_lt] at h1
  obtain ⟨i, hi⟩ := h1 q
  rw [le_highest_iff]
  exact Finset.card_pos.2 ⟨i, by simpa using hi⟩

/-- **C4 (creep rate and ductility from different casts).** The creep rate was measured on `m`
casts and the ductility on `n` others. `S` are the scores in creep rate of the first and of the new
cast, `D` the scores in ductility of the second and of the new cast. Each of the two groups is
exchangeable. Nothing is known about the link between the two scores of the new cast. The band has
two widths. The chance that the damage of any component of the new cast exceeds the bound for the
highest scores is at most `1 / (m + 1) + 1 / (n + 1)`. -/
theorem unpaired_tests {n : ℕ} {S : Fin (m + 1) → Ω → ℝ} {D : Fin (n + 1) → Ω → ℝ}
    (h : Exchangeable μ S) (h' : Exchangeable μ D) (hS : ∀ i, Measurable (S i))
    (hD : ∀ i, Measurable (D i)) (k : Fin m) (k' : Fin n) (A : J → Component V (ℝ × ℝ))
    (c : ∀ j, Ω → (A j).Course)
    (hc : ∀ j ω, ∀ l l', S (Fin.last m) ω ≤ l → D (Fin.last n) ω ≤ l' →
      (c j ω).StaysIn (l, l'))
    (t : ∀ j l, (A j).Trial l) :
    μ.real {ω | ∃ j, (t j (highest (fun i => S i.castSucc ω) k,
      highest (fun i => D i.castSucc ω) k')).bound < (c j ω).damage} ≤
        ((k : ℝ) + 1) / (m + 1) + ((k' : ℝ) + 1) / (n + 1) := by
  refine (measureReal_mono (s₂ := {ω | highest (fun i => S i.castSucc ω) k < S (Fin.last m) ω} ∪
    {ω | highest (fun i => D i.castSucc ω) k' < D (Fin.last n) ω}) ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add (next_cast h hS k) (next_cast h' hD k')))
  rintro ω ⟨j, hj⟩
  by_contra h1
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h1
  exact absurd ((t j _).damage_le (hc j ω _ _ h1.1 h1.2)) (not_le.2 hj)

/-- **C5 (a share of all casts, with confidence).** `Q` is the population of casts and `s` the
score of a cast. `m ≥ 1` casts are drawn independently and tested. Each cast `z`, made into the
component `j`, stays in every band at least as wide as its score. The chance that more than the
share `ε` of all casts have, in some component of the family, a damage above the bound for the
highest tested score is at most `(1 - ε) ^ m`. -/
theorem share_of_casts {Z : Type*} [MeasurableSpace Z] [NeZero m] (Q : Measure Z)
    [IsProbabilityMeasure Q] {s : Z → ℝ} (hs : Measurable s) {ε : ℝ} (hε : ε ≤ 1)
    (A : J → Component V ℝ) (c : ∀ j, Z → (A j).Course)
    (hc : ∀ j z, ∀ l, s z ≤ l → (c j z).StaysIn l) (t : ∀ j l, (A j).Trial l) :
    (Measure.pi fun _ : Fin m => Q).real
      {x | ε < Q.real {z | ∃ j, (t j (highest (fun i => s (x i)) 0)).bound < (c j z).damage}} ≤
        (1 - ε) ^ m := by
  have hP : IsProbabilityMeasure (Q.map s) := inferInstance
  have h1 := confidence (m := m) (Q.map s) hε
  rw [← Measure.pi_map_pi fun _ => hs.aemeasurable] at h1
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) h1
  refine (measure_mono fun x hx => ?_).trans (Measure.le_map_apply
    (Measurable.of_eval fun i => hs.comp (measurable_pi_apply i)).aemeasurable _)
  have h3 : ε < Q.real {z | ∃ j, (t j (highest (fun i => s (x i)) 0)).bound < (c j z).damage} := hx
  refine h3.trans_le ?_
  rw [measureReal_def, measureReal_def, Measure.map_apply hs measurableSet_Ioi]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z ⟨j, hj⟩ => ?_)
  by_contra h2
  exact absurd ((t j _).damage_le (hc j z _ (not_lt.1 h2))) (not_le.2 hj)

end Part9
