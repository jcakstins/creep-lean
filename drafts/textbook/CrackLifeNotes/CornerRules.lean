module

public import CrackLifeNotes.Bounds
public import CrackLifeNotes.OneStep
public import CrackLifeNotes.Triangle

/-!
# Rules for a triangle that use the values at its corners

* `corner_rule`: the integral of a convex function of a field that is linear, or linear over the
  radius, from above.
* `ring_rule`: the same for the dissipation in a body of revolution, where the field is quadratic
  over the square of the radius.
* `quadratic_rates`: the derivatives of a quadratic velocity, which `ring_rule` needs.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-- **Rule for a convex function.** `F` is a field on the triangle that is linear after
multiplication by the linear function `aff r > 0` (the radius, or 1). Then the integral of `aff r`
times a convex function of `F` is at most a sixth of the sum over the corners. -/
theorem corner_rule {f : Tensor → ℝ} (hf : ConvexOn ℝ univ f) (cf : Continuous f) {r : Fin 3 → ℝ}
    (hr : ∀ k, 0 < r k) {s : Fin 3 → Tensor} {F : ℝ × ℝ → Tensor}
    (lin : ∀ x ∈ simplex, F x = ∑ k, (share k x * r k / aff r x) • s k) :
    IntegrableOn (fun x => aff r x * f (F x)) simplex ∧
      ∫ x in simplex, aff r x * f (F x) ≤ ∑ k, r k * f (s k) / 6 := by
  have cF : ContinuousOn F simplex := by
    have g : ∀ k, ContinuousOn (fun x => share k x * r k / aff r x) simplex := fun k =>
      ((share_cont k).mul continuous_const).continuousOn.div (aff_cont r).continuousOn
        fun x hx => (Mesh.aff_pos hr hx).ne'
    have h : ContinuousOn (fun x => ∑ k, (share k x * r k / aff r x) • s k) simplex :=
      continuousOn_finsetSum _ fun k _ => (g k).smul continuousOn_const
    exact h.congr lin
  have i1 : IntegrableOn (fun x => aff r x * f (F x)) simplex :=
    ((aff_cont r).continuousOn.mul (cf.comp_continuousOn cF)).integrableOn_compact simplex_compact
  have i2 : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      IntegrableOn (fun x => share k x * (r k * f (s k))) simplex := fun k _ =>
    ((share_cont k).continuousOn.integrableOn_compact simplex_compact).mul_const _
  refine ⟨i1, ?_⟩
  calc ∫ x in simplex, aff r x * f (F x)
      ≤ ∫ x in simplex, ∑ k, share k x * (r k * f (s k)) := by
        refine setIntegral_mono_on i1 (integrable_finsetSum _ i2) simplex_closed.measurableSet
          fun x hx => ?_
        have R := Mesh.aff_pos hr hx
        have j := hf.map_sum_le (t := Finset.univ) (w := fun k => share k x * r k / aff r x)
          (p := s)
          (fun k _ => by
            have := share_nonneg k hx
            have := (hr k).le
            positivity)
          (by
            rw [← Finset.sum_div, ← aff_share]
            exact div_self R.ne')
          fun _ _ => mem_univ _
        rw [lin x hx]
        refine (mul_le_mul_of_nonneg_left j R.le).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul]
        field_simp
    _ = ∑ k, r k * f (s k) / 6 := by
        rw [integral_finsetSum _ i2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_mul_const, integral_share]
        ring

/-- A falling power of a linear function is at most linear between the corners. -/
theorem falling_power {q : ℝ} (hq : 0 < q) {r : Fin 3 → ℝ} (hr : ∀ k, 0 < r k) {x : ℝ × ℝ}
    (hx : x ∈ simplex) : aff r x ^ (-q) ≤ ∑ k, share k x * r k ^ (-q) := by
  have R := Mesh.aff_pos hr hx
  -- at every corner the power lies above its tangent at `x`
  have t : ∀ k, aff r x ^ (-q) * (1 + q - q * (r k / aff r x)) ≤ r k ^ (-q) := fun k => by
    have h := tangent hq (div_pos (hr k) R)
    rw [Real.div_rpow (hr k).le R.le, le_div_iff₀ (by positivity)] at h
    linarith
  have e : ∑ k, share k x * (aff r x ^ (-q) * (1 + q - q * (r k / aff r x)))
      = aff r x ^ (-q) * ((1 + q) * ∑ k, share k x - q * ((∑ k, share k x * r k) / aff r x)) := by
    simp only [Fin.sum_univ_three]
    ring
  rw [share_sum, ← aff_share r, div_self R.ne'] at e
  calc aff r x ^ (-q) = ∑ k, share k x * (aff r x ^ (-q) * (1 + q - q * (r k / aff r x))) := by
        rw [e]
        ring
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (t k) (share_nonneg k hx)

/-- **Rule for the dissipation in a body of revolution.** The strain rates times the square of the
radius are quadratic in the triangle, with the control values `c a b`. The numbers 6, 2 and 1 in
`integral_shares`, over 120, are the integrals of the products. -/
theorem ring_rule {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {r : Fin 3 → ℝ} (hr : ∀ k, 0 < r k)
    {c : Fin 3 → Fin 3 → Tensor} {F : ℝ × ℝ → Tensor}
    (quad : ∀ x ∈ simplex,
      F x = (1 / aff r x ^ 2) • ∑ a, ∑ b, (share a x * share b x) • c a b) :
    IntegrableOn (fun x => aff r x * dissipation A n (F x)) simplex ∧
      ∫ x in simplex, aff r x * dissipation A n (F x)
        ≤ ∑ a, ∑ b, ∑ k, dissipation A n (c a b) * r k ^ (-((n + 2) / n))
          * ∫ x in simplex, share a x * share b x * share k x := by
  have cQ : Continuous fun x => ∑ a, ∑ b, (share a x * share b x) • c a b :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((share_cont a).mul (share_cont b)).smul continuous_const
  have cF : ContinuousOn F simplex := by
    have g : ContinuousOn (fun x => 1 / aff r x ^ 2) simplex :=
      continuousOn_const.div ((aff_cont r).pow 2).continuousOn fun x hx =>
        (pow_pos (Mesh.aff_pos hr hx) 2).ne'
    exact (g.smul cQ.continuousOn).congr quad
  have i1 : IntegrableOn (fun x => aff r x * dissipation A n (F x)) simplex :=
    ((aff_cont r).continuousOn.mul
      ((dissipation_cont hn).comp_continuousOn cF)).integrableOn_compact simplex_compact
  -- the integrand of the bound, summed over `k`, then `b`, then `a`
  set G := fun (a b k : Fin 3) (x : ℝ × ℝ) => dissipation A n (c a b) * r k ^ (-((n + 2) / n))
    * (share a x * share b x * share k x)
  have i3 : ∀ a b k, IntegrableOn (G a b k) simplex := fun a b k =>
    ((((share_cont a).mul (share_cont b)).mul (share_cont k)).continuousOn.integrableOn_compact
      simplex_compact).const_mul _
  have i2 : ∀ a b, IntegrableOn (fun x => ∑ k, G a b k x) simplex := fun a b =>
    integrable_finsetSum _ fun k _ => i3 a b k
  have i4 : ∀ a, IntegrableOn (fun x => ∑ b, ∑ k, G a b k x) simplex := fun a =>
    integrable_finsetSum _ fun b _ => i2 a b
  refine ⟨i1, ?_⟩
  calc ∫ x in simplex, aff r x * dissipation A n (F x)
      ≤ ∫ x in simplex, ∑ a, ∑ b, ∑ k, G a b k x := by
        refine setIntegral_mono_on i1 (integrable_finsetSum _ fun a _ => i4 a)
          simplex_closed.measurableSet fun x hx => ?_
        have R := Mesh.aff_pos hr hx
        have s0 := fun k => share_nonneg k hx
        have j := (dissipation_convex hA hn).map_sum_le (t := Finset.univ ×ˢ Finset.univ)
          (w := fun i : Fin 3 × Fin 3 => share i.1 x * share i.2 x) (p := fun i => c i.1 i.2)
          (fun i _ => mul_nonneg (s0 _) (s0 _))
          (by
            rw [Finset.sum_product]
            simp only [← Finset.mul_sum, share_sum, mul_one])
          fun _ _ => mem_univ _
        rw [Finset.sum_product, Finset.sum_product] at j
        have p : aff r x * (1 / aff r x ^ 2) ^ ((n + 1) / n) = aff r x ^ (-((n + 2) / n)) := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul R.le,
            ← Real.rpow_neg R.le]
          nth_rewrite 1 [← Real.rpow_one (aff r x)]
          rw [← Real.rpow_add R]
          congr 1
          push_cast
          field_simp
          ring
        have f := falling_power (q := (n + 2) / n) (by positivity) hr hx
        have d0 : ∀ e : Tensor, 0 ≤ dissipation A n e := fun e => by
          unfold dissipation
          positivity
        rw [quad x hx, dissipation_smul (by positivity), ← mul_assoc, p]
        calc _ ≤ (∑ k, share k x * r k ^ (-((n + 2) / n)))
              * ∑ a, ∑ b, share a x * share b x * dissipation A n (c a b) := by
              refine mul_le_mul f j (d0 _) ?_
              exact Finset.sum_nonneg fun k _ => mul_nonneg (s0 k) (Real.rpow_nonneg (hr k).le _)
          _ = ∑ a, ∑ b, ∑ k, G a b k x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
    _ = _ := by
        rw [integral_finsetSum _ fun a _ => i4 a]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => i2 a b]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_finsetSum _ fun k _ => i3 a b k]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- **Strain rates of a quadratic velocity.** `q` is quadratic in the triangle and `r` linear. The
derivatives of `q` along the two sides of the triangle are linear, and those of `q / r`, multiplied
by `r ^ 2`, are quadratic. `d` is the derivative of the three functions `share`. -/
theorem quadratic_rates (Q : Fin 3 → Fin 3 → ℝ) {r : Fin 3 → ℝ} (hr : ∀ k, 0 < r k) {x : ℝ × ℝ}
    (hx : x ∈ simplex) :
    let q := fun y => ∑ a, ∑ b, share a y * share b y * Q a b
    let rate := fun (d : Fin 3 → ℝ) b => ∑ a, d a * (Q a b + Q b a)
    let control := fun (d : Fin 3 → ℝ) a b => r a * rate d b - Q a b * ∑ k, d k * r k
    HasDerivAt (fun s => q (s, x.2)) (∑ b, share b x * rate ![-1, 1, 0] b) x.1 ∧
      HasDerivAt (fun s => q (x.1, s)) (∑ b, share b x * rate ![-1, 0, 1] b) x.2 ∧
      HasDerivAt (fun s => q (s, x.2) / aff r (s, x.2))
        ((1 / aff r x ^ 2) * ∑ a, ∑ b, share a x * share b x * control ![-1, 1, 0] a b) x.1 ∧
      HasDerivAt (fun s => q (x.1, s) / aff r (x.1, s))
        ((1 / aff r x ^ 2) * ∑ a, ∑ b, share a x * share b x * control ![-1, 0, 1] a b) x.2 := by
  intro q rate control
  -- both axes at once: `s` is the line along the axis, `t` the place of `x` on it
  have axis : ∀ (s : ℝ → ℝ × ℝ) (t : ℝ) (d : Fin 3 → ℝ), s t = x →
      (∀ k, HasDerivAt (fun u => share k (s u)) (d k) t) →
      HasDerivAt (fun u => q (s u)) (∑ b, share b x * rate d b) t ∧
        HasDerivAt (fun u => q (s u) / aff r (s u))
          ((1 / aff r x ^ 2) * ∑ a, ∑ b, share a x * share b x * control d a b) t := by
    intro s t d e h
    have hq : HasDerivAt (fun u => q (s u)) (∑ b, share b x * rate d b) t := by
      have := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
        HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => ((h a).mul (h b)).mul_const (Q a b)
      refine this.congr_deriv ?_
      simp only [rate, e, Fin.sum_univ_three]
      ring
    have ha : HasDerivAt (fun u => aff r (s u)) (∑ k, d k * r k) t := by
      simp only [aff_share]
      exact HasDerivAt.fun_sum fun k _ => (h k).mul_const (r k)
    have R : aff r (s t) ≠ 0 := by
      rw [e]
      exact (Mesh.aff_pos hr hx).ne'
    refine ⟨hq, (hq.div ha R).congr_deriv ?_⟩
    rw [e, div_eq_mul_one_div, mul_comm]
    congr 1
    simp only [q, control, aff_share, Fin.sum_univ_three]
    ring
  have h1 := axis (fun u => (u, x.2)) x.1 ![-1, 1, 0] rfl fun k => by
    rw [share_eq]
    refine (aff_fst _ x).congr_deriv ?_
    fin_cases k <;> simp
  have h2 := axis (fun u => (x.1, u)) x.2 ![-1, 0, 1] rfl fun k => by
    rw [share_eq]
    refine (aff_snd _ x).congr_deriv ?_
    fin_cases k <;> simp
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

end CrackLifeNotes
