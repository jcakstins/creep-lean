module

public import Mathlib

/-!
# Crack tip parameter of steady creep

`C*` from the displacement rate of the points of loading, its dependence on the load, and the
product of elastic stress and strain at a crack tip.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Load and displacement rate.** A body is described by linear equations of equilibrium
(`eq`, the load is the number `P` times the pattern `f`), linear relations between velocities
and strain rates (`kin`), a creep law `g` that multiplies the strain rate by `c ^ n` if the
stress is multiplied by `c > 0`, and the displacement rate `out` of the points of loading. If
there is a solution for the load 1, and if all solutions for a load `P` have the same
displacement rate `w P`, then `w P = w 1 * P ^ n`. -/
theorem displacementRate {S V D F : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup D] [Module ℝ D] [AddCommGroup F] [Module ℝ F] (eq : S →ₗ[ℝ] F)
    (f : F) (kin : V →ₗ[ℝ] D) (g : S → D) (out : V →ₗ[ℝ] ℝ) {n : ℝ} {w : ℝ → ℝ}
    (law : ∀ c : ℝ, 0 < c → ∀ s, g (c • s) = c ^ n • g s)
    (exists_one : ∃ s v, eq s = f ∧ kin v = g s)
    (unique : ∀ P > 0, ∀ s v, eq s = P • f → kin v = g s → out v = w P) :
    ∀ P > 0, w P = w 1 * P ^ n := by
  intro P hP
  obtain ⟨s, v, hs, hv⟩ := exists_one
  have h1 : out v = w 1 := unique 1 one_pos s v (by rw [hs, one_smul]) hv
  have h2 : out (P ^ n • v) = w P :=
    unique P hP (P • s) (P ^ n • v) (by rw [map_smul, hs]) (by rw [map_smul, hv, law P hP])
  rw [← h2, map_smul, h1, smul_eq_mul, mul_comm]

/-- **Creep power.** If the displacement rate is `c P ^ n`, the area between the load axis and
its curve is the load times the displacement rate, divided by `n + 1`. -/
theorem creepPower {c n P : ℝ} (hn : -1 < n) (hP : 0 < P) :
    ∫ x in (0 : ℝ)..P, c * x ^ n = P * (c * P ^ n) / (n + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hn),
    zero_rpow (by linarith), rpow_add_one hP.ne']
  ring

/-- **C\* from the displacement rate.** The displacement rate is `c a * P ^ n`, where the
compliance `c` depends on the crack length `a`. The derivative of the creep power with respect
to the crack length at constant load, divided by the thickness `B`, is `P / ((n + 1) B)` times
the derivative `u'` of the displacement rate. -/
theorem cStar {c : ℝ → ℝ} {a B n P u' : ℝ} (hn : -1 < n) (hP : 0 < P)
    (rate : HasDerivAt (fun a => c a * P ^ n) u' a) :
    HasDerivAt (fun a => (∫ x in (0 : ℝ)..P, c a * x ^ n) / B) (P / ((n + 1) * B) * u') a := by
  have h : (fun a => (∫ x in (0 : ℝ)..P, c a * x ^ n) / B) =
      fun a => P / ((n + 1) * B) * (c a * P ^ n) := by
    funext a; rw [creepPower hn hP, div_div]; ring
  rw [h]; exact rate.const_mul _

/-- **C\* and the load.** With the compliance derivative `c'`, a reference stress `κ P` and the
creep law `A σ ^ n`, `C*` is the reference stress times its creep rate times a length that does
not depend on the load. -/
theorem referenceLength {A B c' κ n P : ℝ} (hA : 0 < A) (hκ : 0 < κ) (hP : 0 < P) :
    P / ((n + 1) * B) * (c' * P ^ n) =
      (κ * P) * (A * (κ * P) ^ n) * (c' / ((n + 1) * B * A * κ ^ (n + 1))) := by
  rw [mul_rpow hκ.le hP.le, rpow_add_one hκ.ne']
  field_simp

/-- A load that is higher by the factor `q` multiplies `C*` by `q ^ (n + 1)`. -/
theorem higherLoad {B c' n P q : ℝ} (hq : 0 < q) (hP : 0 < P) :
    (q * P) / ((n + 1) * B) * (c' * (q * P) ^ n) =
      q ^ (n + 1) * (P / ((n + 1) * B) * (c' * P ^ n)) := by
  rw [mul_rpow hq.le hP.le, rpow_add_one hq.ne']; ring

/-! ## Elastic field at a crack tip -/

/-- **Product of elastic stress and strain.** The strain `H s` is a linear function of the
stress `s`. If the stress is `K / √(2 π r)` times the components `f`, the product of stress
and strain is `K² / (2 π r)` times the product for `f`. -/
theorem elasticProduct (H : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (f : Matrix (Fin 3) (Fin 3) ℝ) {K r : ℝ} (hr : 0 < r) :
    ∑ i, ∑ j, ((K / √(2 * π * r)) • f) i j * H ((K / √(2 * π * r)) • f) i j =
      K ^ 2 / (2 * π * r) * ∑ i, ∑ j, f i j * H f i j := by
  have h : K ^ 2 / (2 * π * r) = (K / √(2 * π * r)) * (K / √(2 * π * r)) := by
    rw [div_mul_div_comm, mul_self_sqrt (by positivity), sq]
  rw [h, map_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Foundations
