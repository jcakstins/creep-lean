module

public import Mathlib

/-!
# Dislocations that move by a law, and their creep rate

What is given in a creep test (`Setting`), the dislocations of a periodic cell (`State`), how they
move and what can happen to them (`Law`), the motion from a start on (`IsHistory`), and the creep
rate of the cell and of the material (`CreepRate`, `BulkRate`). `Law.Covariant` is the
condition on the law: with all stresses `c` times as high and all lengths `c` times as short, the
velocities are `c ^ m` times as high.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace CreepExponent

/-- What is given in a creep test: the stress, the side of the periodic cell, and all fixed lengths
and fixed strengths (stresses) of the material that the motion or the rules depend on. Nothing here
says that they are positive. -/
structure Setting (ι κ : Type*) where
  /-- The applied stress. -/
  stress : ℝ
  /-- The side of the periodic cell, a length. -/
  cell : ℝ
  /-- The fixed lengths of the material, one for each `i : ι`. -/
  length : ι → ℝ
  /-- The fixed strengths of the material, one for each `k : κ`. Each is a stress. -/
  strength : κ → ℝ

/-- All stresses `c` times as high and all lengths `c` times as short. -/
def Setting.zoom {ι κ : Type*} (S : Setting ι κ) (c : ℝ) : Setting ι κ :=
  ⟨c * S.stress, S.cell / c, fun i => S.length i / c, fun k => c * S.strength k⟩

/-- Which dislocations there are, where they are, and numbers without a unit (random numbers that
are not yet used, for example). A dislocation is a label. Its Burgers vector belongs to the label.
`E` may have more coordinates than the place, for example the distance travelled. -/
abbrev State (E Ω : Type*) := Finset ℕ × (ℕ → E) × Ω

variable {E Ω ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ω]

/-- The same picture, `c` times as small: the same dislocations and numbers, and all places divided
by `c`. -/
def shrink (c : ℝ) (s : State E Ω) : State E Ω := (s.1, fun i => c⁻¹ • s.2.1 i, s.2.2)

/-- How dislocations move and what can happen to them. -/
structure Law (E Ω ι κ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Ω] where
  /-- The velocity of each dislocation, which may depend on all others. -/
  velocity : Setting ι κ → State E Ω → ℕ → E
  /-- `event S a b`: the state `a` may turn into the state `b` at once (creation, annihilation). -/
  event : Setting ι κ → State E Ω → State E Ω → Prop
  /-- The states in which the motion goes on without an event. -/
  calm : Setting ι κ → State E Ω → Prop
  /-- The probability of the states at the start. -/
  start : Setting ι κ → Measure (State E Ω)
  /-- The strain times the area of the cell, for a unit of displacement of each dislocation. -/
  share : ℕ → E →L[ℝ] ℝ
  /-- The strain times the area of the cell that an event `a`, `b` makes by itself. Two dislocations
  that appear at a distance have slipped the plane between them. -/
  slip : Setting ι κ → State E Ω → State E Ω → ℝ
  /-- The probabilities at the start have the sum 1. -/
  prob : ∀ S, IsProbabilityMeasure (start S)

/-- The law has no length and no stress of its own beyond those in the `Setting`, and the speed goes
with the power `m` of the stress. Each part compares a state with the same picture `c` times as
small, at `c` times the stress. -/
structure Law.Covariant (A : Law E Ω ι κ) (m : ℝ) : Prop where
  /-- The velocities are `c ^ m` times as high. -/
  velocity : ∀ c > 0, ∀ S s i, A.velocity (S.zoom c) (shrink c s) i = c ^ m • A.velocity S s i
  /-- What could happen can happen in the smaller picture. -/
  event : ∀ c > 0, ∀ S a b, A.event S a b → A.event (S.zoom c) (shrink c a) (shrink c b)
  /-- A state without an event stays one. -/
  calm : ∀ c > 0, ∀ S s, A.calm S s → A.calm (S.zoom c) (shrink c s)
  /-- The states at the start have the same probabilities. -/
  start : ∀ c > 0, ∀ S, A.start (S.zoom c) = (A.start S).map (shrink c)
  /-- The slip of an event is `c` times as small. -/
  slip : ∀ c > 0, ∀ S a b, A.slip (S.zoom c) (shrink c a) (shrink c b) = c⁻¹ * A.slip S a b

/-- The plastic strain rate from the motion: the sum over all dislocations, divided by the area of
the cell. It is 0 for a cell of the side 0. -/
def strainRate (A : Law E Ω ι κ) (S : Setting ι κ) (x : ℝ → State E Ω) (t : ℝ) : ℝ :=
  (∑ i ∈ (x t).1, A.share i (A.velocity S (x t) i)) / S.cell ^ 2

/-- The plastic strain from the motion and from the events at the times `J`. `y` has the states just
before the events. The sum over the events is 0 if infinitely many of them have a slip. -/
def strain (A : Law E Ω ι κ) (S : Setting ι κ) (J : Set ℝ) (y x : ℝ → State E Ω) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, strainRate A S x s) +
    ∑ᶠ s ∈ J ∩ Icc 0 t, A.slip S (y s) (x s) / S.cell ^ 2

/-- `x` follows the law from time zero on, with events at the times `J` and nowhere else. `y` has
the states just before the events. -/
structure IsHistory (A : Law E Ω ι κ) (S : Setting ι κ) (J : Set ℝ) (y x : ℝ → State E Ω) :
    Prop where
  /-- Up to each time there are finitely many events. -/
  finite : ∀ T, (J ∩ Icc 0 T).Finite
  /-- There is no event at the start. -/
  positive : ∀ t ∈ J, 0 < t
  /-- Between the events the motion goes on without an event. -/
  calm : ∀ t, 0 ≤ t → t ∉ J → A.calm S (x t)
  /-- Between the events each dislocation has the velocity of the law, and nothing else changes. -/
  motion : ∀ t, 0 < t → t ∉ J → (∀ᶠ s in 𝓝 t, (x s).1 = (x t).1 ∧ (x s).2.2 = (x t).2.2) ∧
    ∀ i ∈ (x t).1, HasDerivAt (fun s => (x s).2.1 i) (A.velocity S (x t) i) t
  /-- At each time, also at an event, the history goes on from the state of that time. -/
  right : ∀ t, 0 ≤ t → (∀ᶠ s in 𝓝[>] t, (x s).1 = (x t).1 ∧ (x s).2.2 = (x t).2.2) ∧
    ∀ i ∈ (x t).1, Tendsto (fun s => (x s).2.1 i) (𝓝[>] t) (𝓝 ((x t).2.1 i))
  /-- At an event the state `y t`, to which the history tends, turns into `x t`. -/
  jump : ∀ t ∈ J, A.event S (y t) (x t) ∧
    (∀ᶠ s in 𝓝[<] t, (x s).1 = (y t).1 ∧ (x s).2.2 = (y t).2.2) ∧
    ∀ i ∈ (y t).1, Tendsto (fun s => (x s).2.1 i) (𝓝[<] t) (𝓝 ((y t).2.1 i))
  /-- The strain rate has an integral up to each time. -/
  integrable : ∀ T, 0 ≤ T → IntervalIntegrable (strainRate A S x) volume 0 T

/-- `r` is the creep rate of the cell: from almost every start a history exists, and in every
history the strain divided by the time tends to `r`. -/
def CreepRate (A : Law E Ω ι κ) (S : Setting ι κ) (r : ℝ) : Prop :=
  ∀ᵐ s ∂A.start S, (∃ J y x, IsHistory A S J y x ∧ x 0 = s) ∧
    ∀ J y x, IsHistory A S J y x → x 0 = s →
      Tendsto (fun t => strain A S J y x t / t) atTop (𝓝 r)

/-- `r` is the creep rate of the material: the limit for large cells. -/
def BulkRate (A : Law E Ω ι κ) (σ : ℝ) (l : ι → ℝ) (p : κ → ℝ) (r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ᶠ L in atTop, CreepRate A ⟨σ, L, l, p⟩ (f L)) ∧ Tendsto f atTop (𝓝 r)

end CreepExponent
