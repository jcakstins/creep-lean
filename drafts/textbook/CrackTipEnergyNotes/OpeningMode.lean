module

public import CrackTipEnergy.PlaneFlux
public import CrackTipEnergyNotes.SquareRoot
public import CrackTipEnergyNotes.Steps

/-!
# The elastic crack in the opening mode

`openingField` is the field of linear elastic fracture mechanics for a crack in the opening mode in
plane strain, without creep. It meets the conditions of T3 on the fields (`opening_crack`) and, for
`1 < n < 3`, the condition on the dissipation (`opening_envelope`). Its energy flux is
`(1 - ν²)K²/E` on every circle (`opening_flux`). So the condition `n ≥ 3` of T3 cannot be left out
(`opening_limit`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

variable {v n R E ν : ℝ}

/-- **The elastic field of a crack in the opening mode**, plane strain, without creep.
`k = K/√(2π)`. With `a = √r·cos(θ/2)` and `b = √r·sin(θ/2)` the formulas of linear elastic fracture
mechanics, for example `σ_yy = k/√r·cos(θ/2)·(1 + sin(θ/2)·sin(3θ/2))`, are polynomials divided by
powers of `r = a² + b²`. -/
noncomputable def openingField (E ν k : ℝ) : PlaneFields where
  σxx p := k * (ra p * (ra p ^ 4 - ra p ^ 2 * rb p ^ 2 + 2 * rb p ^ 4)) / (ra p ^ 2 + rb p ^ 2) ^ 3
  σyy p := k * (ra p ^ 3 * (ra p ^ 2 + 5 * rb p ^ 2)) / (ra p ^ 2 + rb p ^ 2) ^ 3
  σxy p := k * (rb p * ra p ^ 2 * (ra p ^ 2 - 3 * rb p ^ 2)) / (ra p ^ 2 + rb p ^ 2) ^ 3
  σzz p := 2 * ν * k * ra p / (ra p ^ 2 + rb p ^ 2)
  cxx _ := 0
  cyy _ := 0
  cxy _ := 0
  ux p := 2 * (1 + ν) * k / E * (ra p * (1 - 2 * ν) + ra p * rb p ^ 2 / (ra p ^ 2 + rb p ^ 2))
  uy p := 2 * (1 + ν) * k / E * (rb p * (2 - 2 * ν) - rb p * ra p ^ 2 / (ra p ^ 2 + rb p ^ 2))

/-- The gradient of the displacements. It gives the elastic strains of the stresses. -/
theorem opening_grad {k : ℝ} (hE : 0 < E) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    (openingField E ν k).uxx p = (openingField E ν k).exx E ν p ∧
    (openingField E ν k).uyy p = (openingField E ν k).eyy E ν p ∧
    (openingField E ν k).uxy p + (openingField E ν k).uyx p = 2 * (openingField E ν k).exy E ν p ∧
    (openingField E ν k).uyx p =
      (1 + ν) * k / E * (rb p * (ra p ^ 4 * (2 * ν - 1) + ra p ^ 2 * rb p ^ 2 * (4 * ν - 7)
        + rb p ^ 4 * (2 * ν - 2))) / (ra p ^ 2 + rb p ^ 2) ^ 3 := by
  obtain ⟨ax, bx, ay, bY⟩ := root_lines hp
  have hq := root_pos hp
  have hq' := hq.ne'
  obtain ⟨da, db⟩ := root_deriv hp
  have da' := da.differentiableAt
  have db' := db.differentiableAt
  have dux : DifferentiableAt ℝ (openingField E ν k).ux (p.1, p.2) := by
    unfold openingField
    fun_prop (disch := exact hq')
  have duy : DifferentiableAt ℝ (openingField E ν k).uy (p.1, p.2) := by
    unfold openingField
    fun_prop (disch := exact hq')
  have h1 := fderiv_fst_eq dux (((ax.mul_const (1 - 2 * ν)).add ((ax.mul (bx.pow 2)).div
    ((ax.pow 2).add (bx.pow 2)) hq')).const_mul (2 * (1 + ν) * k / E))
  have h2 := fderiv_snd_eq dux (((ay.mul_const (1 - 2 * ν)).add ((ay.mul (bY.pow 2)).div
    ((ay.pow 2).add (bY.pow 2)) hq')).const_mul (2 * (1 + ν) * k / E))
  have h3 := fderiv_fst_eq duy (((bx.mul_const (2 - 2 * ν)).sub ((bx.mul (ax.pow 2)).div
    ((ax.pow 2).add (bx.pow 2)) hq')).const_mul (2 * (1 + ν) * k / E))
  have h4 := fderiv_snd_eq duy (((bY.mul_const (2 - 2 * ν)).sub ((bY.mul (ay.pow 2)).div
    ((ay.pow 2).add (bY.pow 2)) hq')).const_mul (2 * (1 + ν) * k / E))
  simp only [PlaneFields.uxx, PlaneFields.uxy, PlaneFields.uyx, PlaneFields.uyy, PlaneFields.exx,
    PlaneFields.eyy, PlaneFields.exy]
  rw [show p = (p.1, p.2) from rfl, h1, h2, h3, h4]
  simp only [openingField, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
  generalize ra (p.1, p.2) = a at *
  generalize rb (p.1, p.2) = b at *
  have hE' := hE.ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · field_simp
    push_cast
    ring

theorem opening_smooth {k : ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    DifferentiableAt ℝ (openingField E ν k).σxx p ∧ DifferentiableAt ℝ (openingField E ν k).σyy p ∧
    DifferentiableAt ℝ (openingField E ν k).σxy p ∧ DifferentiableAt ℝ (openingField E ν k).ux p ∧
    DifferentiableAt ℝ (openingField E ν k).uy p := by
  have hq' := (root_pos hp).ne'
  have hq3 := pow_ne_zero 3 hq'
  have da := (root_deriv hp).1.differentiableAt
  have db := (root_deriv hp).2.differentiableAt
  unfold openingField
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only
    fun_prop (disch := assumption)

/-- The stresses are in equilibrium in both directions. -/
theorem opening_equilibrium {k : ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    fderiv ℝ (openingField E ν k).σxx p (1, 0) + fderiv ℝ (openingField E ν k).σxy p (0, 1) = 0 ∧
    fderiv ℝ (openingField E ν k).σxy p (1, 0) + fderiv ℝ (openingField E ν k).σyy p (0, 1) =
      0 := by
  obtain ⟨ax, bx, ay, bY⟩ := root_lines hp
  have hq := root_pos hp
  have hq' := hq.ne'
  have hq3 := pow_ne_zero 3 hq'
  obtain ⟨s1, s2, s3, -, -⟩ := opening_smooth (E := E) (ν := ν) (k := k) hp
  have h1 := fderiv_fst_eq s1 (((ax.mul (((ax.pow 4).sub ((ax.pow 2).mul (bx.pow 2))).add
    ((bx.pow 4).const_mul 2))).const_mul k).div (((ax.pow 2).add (bx.pow 2)).pow 3) hq3)
  have h2 := fderiv_snd_eq s3 ((((bY.mul (ay.pow 2)).mul ((ay.pow 2).sub
    ((bY.pow 2).const_mul 3))).const_mul k).div (((ay.pow 2).add (bY.pow 2)).pow 3) hq3)
  have h3 := fderiv_fst_eq s3 ((((bx.mul (ax.pow 2)).mul ((ax.pow 2).sub
    ((bx.pow 2).const_mul 3))).const_mul k).div (((ax.pow 2).add (bx.pow 2)).pow 3) hq3)
  have h4 := fderiv_snd_eq s2 ((((ay.pow 3).mul ((ay.pow 2).add
    ((bY.pow 2).const_mul 5))).const_mul k).div (((ay.pow 2).add (bY.pow 2)).pow 3) hq3)
  rw [show p = (p.1, p.2) from rfl, h1, h2, h3, h4]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  generalize ra (p.1, p.2) = a at *
  generalize rb (p.1, p.2) = b at *
  constructor <;>
  · field_simp
    push_cast
    ring

/-- No stress is above `2(1 + |ν|)·k/√r`. -/
theorem opening_bounds {k : ℝ} (hk : 0 ≤ k) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    |(openingField E ν k).σxx p| ≤ 2 * (1 + |ν|) * k * √(p.1 ^ 2 + p.2 ^ 2) ^ (-(1 / 2) : ℝ) ∧
    |(openingField E ν k).σyy p| ≤ 2 * (1 + |ν|) * k * √(p.1 ^ 2 + p.2 ^ 2) ^ (-(1 / 2) : ℝ) ∧
    |(openingField E ν k).σxy p| ≤ 2 * (1 + |ν|) * k * √(p.1 ^ 2 + p.2 ^ 2) ^ (-(1 / 2) : ℝ) ∧
    |(openingField E ν k).σzz p| ≤ 2 * (1 + |ν|) * k * √(p.1 ^ 2 + p.2 ^ 2) ^ (-(1 / 2) : ℝ) := by
  have hq := root_pos hp
  rw [← root_norm]
  simp only [openingField]
  generalize ra p = a at *
  generalize rb p = b at *
  set q := a ^ 2 + b ^ 2 with hqd
  have e : q ^ (-(1 / 2) : ℝ) = (√q)⁻¹ := by rw [rpow_neg hq.le, sqrt_eq_rpow]
  have sq := sq_sqrt hq.le
  have s0 := sqrt_pos.2 hq
  have a1 : |a| ≤ √q := abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  have b1 : |b| ≤ √q := abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))
  have key : ∀ c m : ℝ, |c| ≤ √q → |m| ≤ 2 * q ^ 2 →
      |k * (c * m) / q ^ 3| ≤ 2 * (1 + |ν|) * k * (√q)⁻¹ := by
    intro c m hc hm
    have h1 : |c * m| ≤ √q * (2 * q ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul hc hm (abs_nonneg _) s0.le
    rw [abs_div, abs_mul, abs_of_nonneg hk, abs_of_pos (by positivity : 0 < q ^ 3),
      div_le_iff₀ (by positivity)]
    have h2 : 2 * (1 + |ν|) * k * (√q)⁻¹ * q ^ 3 = (1 + |ν|) * (k * (√q * (2 * q ^ 2))) := by
      have : q ^ 3 = √q ^ 2 * q ^ 2 := by
        rw [sq]
        ring
      rw [this]
      field_simp
    rw [h2]
    have h3 : 0 ≤ k * (√q * (2 * q ^ 2)) := by positivity
    calc k * |c * m| ≤ k * (√q * (2 * q ^ 2)) := mul_le_mul_of_nonneg_left h1 hk
      _ ≤ (1 + |ν|) * (k * (√q * (2 * q ^ 2))) :=
        le_mul_of_one_le_left h3 (by linarith [abs_nonneg ν])
  have pa := sq_nonneg a
  have pb := sq_nonneg b
  have pab := mul_nonneg pa pb
  have pa4 := sq_nonneg (a ^ 2)
  have pb4 := sq_nonneg (b ^ 2)
  rw [e]
  refine ⟨key a _ a1 ?_, ?_, ?_, ?_⟩
  · rw [hqd, abs_le]
    constructor <;> nlinarith
  · rw [show a ^ 3 * (a ^ 2 + 5 * b ^ 2) = a * (a ^ 2 * (a ^ 2 + 5 * b ^ 2)) by ring]
    refine key a _ a1 ?_
    rw [hqd, abs_le]
    constructor <;> nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  · rw [show b * a ^ 2 * (a ^ 2 - 3 * b ^ 2) = b * (a ^ 2 * (a ^ 2 - 3 * b ^ 2)) by ring]
    refine key b _ b1 ?_
    rw [hqd, abs_le]
    constructor <;> nlinarith
  · rw [abs_div, abs_of_pos hq, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hk,
      div_le_iff₀ hq]
    have h2 : 2 * (1 + |ν|) * k * (√q)⁻¹ * q = 2 * (1 + |ν|) * k * √q := by
      nth_rewrite 2 [← sq]
      field_simp
    rw [h2]
    have : 2 * |ν| * k ≤ 2 * (1 + |ν|) * k := by nlinarith [abs_nonneg ν]
    exact mul_le_mul this a1 (abs_nonneg _) (by positivity)

/-- The normal traction vanishes at the faces of the crack. -/
theorem opening_faces {k : ℝ} (hk : 0 ≤ k) {x : ℝ} (hx : x < 0) :
    Tendsto (fun y => (openingField E ν k).σyy (x, y)) (𝓝[≠] 0) (𝓝 0) := by
  have hx0 : 0 < -x := neg_pos.2 hx
  have lim : Tendsto (fun y : ℝ => 5 * k * (|y| / √(-x)) / (-x)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun y : ℝ => 5 * k * (|y| / √(-x)) / (-x) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hq := root_pos (p := (x, y)) hy
  have h1 := (root_sides x y).1 hx
  have hqx : -x ≤ ra (x, y) ^ 2 + rb (x, y) ^ 2 := by
    have := (root_sq (x, y)).1
    simp only at this
    nlinarith [sq_nonneg (ra (x, y)), sq_nonneg (rb (x, y))]
  obtain ⟨-, -, r3, r4⟩ := ratio_le hq
  simp only [openingField]
  generalize ra (x, y) = a at *
  generalize rb (x, y) = b at *
  have e : k * (a ^ 3 * (a ^ 2 + 5 * b ^ 2)) / (a ^ 2 + b ^ 2) ^ 3 =
      k * a * (a ^ 2 / (a ^ 2 + b ^ 2)) * ((a ^ 2 + 5 * b ^ 2) / (a ^ 2 + b ^ 2)) /
        (a ^ 2 + b ^ 2) := by field_simp
  have r5 : (a ^ 2 + 5 * b ^ 2) / (a ^ 2 + b ^ 2) ≤ 5 := by
    rw [div_le_iff₀ hq]
    nlinarith [sq_nonneg a]
  have r6 : 0 ≤ (a ^ 2 + 5 * b ^ 2) / (a ^ 2 + b ^ 2) := by positivity
  rw [e, norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg r3,
    abs_of_nonneg r6, abs_of_pos hq]
  have n1 : k * |a| * (a ^ 2 / (a ^ 2 + b ^ 2)) * ((a ^ 2 + 5 * b ^ 2) / (a ^ 2 + b ^ 2)) ≤
      k * (|y| / √(-x)) * 1 * 5 := by gcongr
  calc _ ≤ k * (|y| / √(-x)) * 1 * 5 / (-x) := div_le_div₀ (by positivity) n1 hx0 hqx
    _ = _ := by ring

/-- Ahead of the tip neither `σ_yy` nor `u_y` jumps. -/
theorem opening_ahead {k x : ℝ} (hx : 0 < x) :
    Tendsto (fun y => (openingField E ν k).σyy (x, y) - (openingField E ν k).σyy (x, -y))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y => (openingField E ν k).uy (x, y) - (openingField E ν k).uy (x, -y))
      (𝓝[>] 0) (𝓝 0) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨h1, h2⟩ := root_conj (x := x) (ne_of_gt hy)
    simp only [openingField, h1, h2]
    ring
  · set M := 2 * (1 + ν) * k / E with hM
    have lim : Tendsto (fun y : ℝ => 2 * |M| * (|y| / √x) * (|2 - 2 * ν| + 1)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun y : ℝ => 2 * |M| * (|y| / √x) * (|2 - 2 * ν| + 1) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := ne_of_gt hy
    obtain ⟨h1, h2⟩ := root_conj (x := x) hy'
    have hq := root_pos (p := (x, y)) hy'
    have h3 := (root_sides x y).2 hx
    obtain ⟨-, -, r3, r4⟩ := ratio_le hq
    simp only [openingField, h1, h2, ← hM]
    generalize ra (x, y) = a at *
    generalize rb (x, y) = b at *
    have e : M * (b * (2 - 2 * ν) - b * a ^ 2 / (a ^ 2 + b ^ 2))
          - M * (-b * (2 - 2 * ν) - -b * a ^ 2 / (a ^ 2 + (-b) ^ 2)) =
        2 * M * b * ((2 - 2 * ν) - a ^ 2 / (a ^ 2 + b ^ 2)) := by
      rw [neg_sq]
      ring
    rw [e, norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two]
    have n1 : |2 - 2 * ν - a ^ 2 / (a ^ 2 + b ^ 2)| ≤ |2 - 2 * ν| + 1 :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg r3]
        linarith)
    gcongr

/-- The displacements are bounded in every disc. -/
theorem opening_displacement_le {k : ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0) (hR : 0 < R)
    (hpR : p.1 ^ 2 + p.2 ^ 2 < R ^ 2) :
    |(openingField E ν k).ux p| ≤ |2 * (1 + ν) * k / E| * ((1 + R) * (2 * |ν| + 3)) ∧
    |(openingField E ν k).uy p| ≤ |2 * (1 + ν) * k / E| * ((1 + R) * (2 * |ν| + 3)) := by
  have hq := root_pos hp
  have hqR : ra p ^ 2 + rb p ^ 2 ≤ R := by
    rw [root_norm]
    exact (sqrt_le_sqrt hpR.le).trans_eq (sqrt_sq hR.le)
  obtain ⟨r1, r2, r3, r4⟩ := ratio_le hq
  simp only [openingField]
  generalize ra p = a at *
  generalize rb p = b at *
  have a1 : |a| ≤ 1 + R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by linarith)
  have b1 : |b| ≤ 1 + R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by linarith)
  obtain ⟨u1, u2⟩ := abs_le.1 (le_refl |ν|)
  have t1 : |1 - 2 * ν + b ^ 2 / (a ^ 2 + b ^ 2)| ≤ 2 * |ν| + 3 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have t2 : |2 - 2 * ν - a ^ 2 / (a ^ 2 + b ^ 2)| ≤ 2 * |ν| + 3 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  rw [show a * (1 - 2 * ν) + a * b ^ 2 / (a ^ 2 + b ^ 2) =
      a * (1 - 2 * ν + b ^ 2 / (a ^ 2 + b ^ 2)) by ring,
    show b * (2 - 2 * ν) - b * a ^ 2 / (a ^ 2 + b ^ 2) =
      b * (2 - 2 * ν - a ^ 2 / (a ^ 2 + b ^ 2)) by ring,
    abs_mul, abs_mul, abs_mul, abs_mul]
  constructor <;> gcongr

/-- A bound of `∂u_y/∂x` outside a small circle. -/
theorem opening_rotation_le {k r : ℝ} (hE : 0 < E) (hR : 0 < R) (hr : 0 < r) {p : ℝ × ℝ}
    (hp : p.2 ≠ 0) (hpr : r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) (hpR : p.1 ^ 2 + p.2 ^ 2 < R ^ 2) :
    |(openingField E ν k).uyx p| ≤
      |(1 + ν) * k / E| * ((1 + R) * (14 * (|ν| + 1))) / r := by
  have hq := root_pos hp
  have hqR : ra p ^ 2 + rb p ^ 2 ≤ R := by
    rw [root_norm]
    exact (sqrt_le_sqrt hpR.le).trans_eq (sqrt_sq hR.le)
  have hqr : r ≤ ra p ^ 2 + rb p ^ 2 := by
    rw [root_norm]
    exact (sqrt_sq hr.le).symm.trans_le (sqrt_le_sqrt hpr)
  obtain ⟨r1, r2, r3, r4⟩ := ratio_le hq
  rw [(opening_grad hE hp).2.2.2]
  generalize ra p = a at *
  generalize rb p = b at *
  have b1 : |b| ≤ 1 + R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by linarith)
  set u := a ^ 2 / (a ^ 2 + b ^ 2) with hu
  set w := b ^ 2 / (a ^ 2 + b ^ 2) with hw
  have e : (1 + ν) * k / E * (b * (a ^ 4 * (2 * ν - 1) + a ^ 2 * b ^ 2 * (4 * ν - 7)
        + b ^ 4 * (2 * ν - 2))) / (a ^ 2 + b ^ 2) ^ 3 =
      (1 + ν) * k / E * (b * (u * u * (2 * ν - 1) + u * w * (4 * ν - 7) + w * w * (2 * ν - 2))) /
        (a ^ 2 + b ^ 2) := by
    rw [hu, hw]
    field_simp
  have h2 : ∀ {x y : ℝ} (c : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x * y * c| ≤ |c| :=
    fun c x0 x1 y0 y1 => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg x0 y0)]
      exact mul_le_of_le_one_left (abs_nonneg c) ((mul_le_of_le_one_right x0 y1).trans x1)
  have t : |u * u * (2 * ν - 1) + u * w * (4 * ν - 7) + w * w * (2 * ν - 2)| ≤ 14 * (|ν| + 1) := by
    have s1 := h2 (2 * ν - 1) r3 r4 r3 r4
    have s2 := h2 (4 * ν - 7) r3 r4 r1 r2
    have s3 := h2 (2 * ν - 2) r1 r2 r1 r2
    have c1 : |2 * ν - 1| ≤ 2 * |ν| + 1 := (abs_sub _ _).trans (by rw [abs_mul, abs_two, abs_one])
    have c2 : |4 * ν - 7| ≤ 4 * |ν| + 7 := (abs_sub _ _).trans (by
      rw [abs_mul]
      norm_num)
    have c3 : |2 * ν - 2| ≤ 2 * |ν| + 2 := (abs_sub _ _).trans (by rw [abs_mul, abs_two])
    refine (abs_add_three _ _ _).trans ?_
    linarith [abs_nonneg ν]
  rw [e, abs_div, abs_mul, abs_mul, abs_of_pos hq]
  gcongr

/-- Outside every circle around the tip `∂u_y/∂x` is integrable. -/
theorem opening_rotation_integrable {k r : ℝ} (hE : 0 < E) (hR : 0 < R) (hr : 0 < r) :
    IntegrableOn (openingField E ν k).uyx
      {p | r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2} := by
  obtain ⟨ma, mb⟩ := root_measurable
  have mq : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  have ms : MeasurableSet {p : ℝ × ℝ | r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2} :=
    (measurableSet_le measurable_const mq).inter (measurableSet_lt mq measurable_const)
  have fin : volume {p : ℝ × ℝ | r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2} < ⊤ := by
    refine (measure_mono (t := Icc (-R) R ×ˢ Icc (-R) R) fun p hp => ?_).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have h1 : |p.1| ≤ R := abs_le_of_sq_le_sq (by nlinarith [hp.2, sq_nonneg p.2]) hR.le
    have h2 : |p.2| ≤ R := abs_le_of_sq_le_sq (by nlinarith [hp.2, sq_nonneg p.1]) hR.le
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  have eg : (openingField E ν k).uyx =ᵐ[volume] _ :=
    ae_line.mono fun p hp => (opening_grad hE hp).2.2.2
  have mu : AEStronglyMeasurable (openingField E ν k).uyx :=
    AEStronglyMeasurable.congr (Measurable.aestronglyMeasurable (by fun_prop)) eg.symm
  refine Measure.integrableOn_of_bounded
    (M := |(1 + ν) * k / E| * ((1 + R) * (14 * (|ν| + 1))) / r) fin.ne mu ?_
  filter_upwards [ae_restrict_mem ms, ae_restrict_of_ae ae_line] with p hp hp2
  exact opening_rotation_le hE hR hr hp2 hp.1 hp.2

/-- **The elastic crack in the opening mode satisfies the conditions of T3** on the fields, with
`A = 0`. -/
theorem opening_crack {k : ℝ} (hk : 0 ≤ k) (hE : 0 < E) (hR : 0 < R) :
    IsPlaneCrack E ν 0 v n R (openingField E ν k) where
  smooth p hp _ := (opening_smooth hp).2
  equilibrium p hp _ := (opening_equilibrium hp).2
  strain p hp _ := by
    obtain ⟨h1, h2, h3, -⟩ := opening_grad (ν := ν) (k := k) hE hp
    rw [h1, h2, h3]
    simp [openingField]
  flow x y _ _ := by
    simp only [zero_div, mul_zero, zero_mul, neg_zero]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  entry := ⟨0, fun y _ _ => by simp [openingField]⟩
  faces x hx := opening_faces hk hx.2
  ahead x hx := opening_ahead hx.1
  bounded r _ := ⟨_, fun p hp _ hpR => opening_displacement_le hp hR hpR⟩
  integrable r hr := opening_rotation_integrable hE hR hr.1
  measurable := by
    obtain ⟨ma, mb⟩ := root_measurable
    unfold openingField
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only
      fun_prop

/-- Condition 3 of T3 holds for every exponent below 3. -/
theorem opening_envelope {k : ℝ} (hk : 0 < k) (hn : 1 < n) (hn3 : n < 3) (hR : 0 < R) :
    IsPlaneEnvelope n R (openingField E ν k) (fun r => 2 * (1 + |ν|) * k * r ^ (-(1 / 2) : ℝ)) where
  anti x hx y _ hxy := by
    have : 0 ≤ 2 * (1 + |ν|) * k := by positivity
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)) this
  bound p hp _ := opening_bounds hk.le hp
  finite := (dissipation_crack_iff (by positivity) (by linarith) hR).2 hn3

/-- The stresses in polar coordinates are those of linear elastic fracture mechanics. -/
theorem opening_stress {k : ℝ} {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) :
    (openingField E ν k).σxx (r * cos θ, r * sin θ) =
      k / √r * (cos (θ / 2) * (1 - sin (θ / 2) * sin (3 * (θ / 2)))) ∧
    (openingField E ν k).σyy (r * cos θ, r * sin θ) =
      k / √r * (cos (θ / 2) * (1 + sin (θ / 2) * sin (3 * (θ / 2)))) ∧
    (openingField E ν k).σxy (r * cos θ, r * sin θ) =
      k / √r * (sin (θ / 2) * cos (θ / 2) * cos (3 * (θ / 2))) ∧
    (openingField E ν k).σzz (r * cos θ, r * sin θ) =
      ν * ((openingField E ν k).σxx (r * cos θ, r * sin θ)
        + (openingField E ν k).σyy (r * cos θ, r * sin θ)) := by
  obtain ⟨h1, h2⟩ := root_pol hr hθ
  have s0 := sqrt_pos.2 hr
  have hs := sin_sq_add_cos_sq (θ / 2)
  simp only [openingField, h1, h2, sin_three_mul, cos_three_mul]
  generalize cos (θ / 2) = c at *
  generalize sin (θ / 2) = s at *
  generalize √r = w at *
  have hq : (w * c) ^ 2 + (w * s) ^ 2 = w ^ 2 := by linear_combination w ^ 2 * hs
  have hs' : s ^ 2 = 1 - c ^ 2 := by linarith
  have s4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by
    rw [← hs']
    ring
  rw [hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    ring_nf
    simp only [hs', s4]
    ring
  · field_simp
    ring_nf
    simp only [hs', s4]
    ring
  · have e : w * s * (w * c) ^ 2 * ((w * c) ^ 2 - 3 * (w * s) ^ 2) =
        w ^ 5 * (s * c * (4 * c ^ 3 - 3 * c)) := by
      linear_combination (-3 * w ^ 5 * s * c ^ 2) * hs
    rw [e]
    field_simp
  · field_simp
    ring_nf
    simp only [hs', s4]
    ring

/-- The flux per unit angle, `2(1-ν²)k²/E·sin²θ`. -/
theorem opening_density {k : ℝ} (hE : 0 < E) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π)
    (hs : sin θ ≠ 0) :
    planeDensity E ν (openingField E ν k) r θ = 2 * (1 - ν ^ 2) * k ^ 2 / E * sin θ ^ 2 := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = r := ⟨√r, sqrt_pos.2 hr, sq_sqrt hr.le⟩
  obtain ⟨h1, h2⟩ := root_pol hr hθ
  rw [sqrt_sq hw.le] at h1 h2
  have hp : ((w ^ 2 * cos θ, w ^ 2 * sin θ) : ℝ × ℝ).2 ≠ 0 := mul_ne_zero hr.ne' hs
  obtain ⟨g1, -, -, g4⟩ := opening_grad (ν := ν) (k := k) hE hp
  have hsc := sin_sq_add_cos_sq (θ / 2)
  have ec : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by rw [← cos_two_mul, mul_div_cancel₀ θ two_ne_zero]
  have es : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ θ two_ne_zero]
  rw [planeDensity, g1, g4]
  simp only [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz, PlaneFields.exy,
    openingField, h1, h2]
  rw [ec, es]
  clear h1 h2 hp g1 g4 ec es hs hr hθ
  generalize cos (θ / 2) = c at *
  generalize sin (θ / 2) = s at *
  have hq : (w * c) ^ 2 + (w * s) ^ 2 = w ^ 2 := by linear_combination w ^ 2 * hsc
  have s2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have s4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [← s2, ← pow_mul]
  have s6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by rw [← s2, ← pow_mul]
  have s8 : s ^ 8 = (1 - c ^ 2) ^ 4 := by rw [← s2, ← pow_mul]
  rw [hq]
  field_simp
  ring_nf
  simp only [s2, s4, s6, s8]
  ring

/-- **Energy flux of the elastic crack in the opening mode**, plane strain: `(1-ν²)K²/E` on every
circle. -/
theorem opening_flux {K : ℝ} (hE : 0 < E) {r : ℝ} (hr : 0 < r) :
    planeFlux E ν (openingField E ν (K / √(2 * π))) r = (1 - ν ^ 2) * K ^ 2 / E := by
  have h : planeFlux E ν (openingField E ν (K / √(2 * π))) r
      = ∫ θ in (-π)..π, 2 * (1 - ν ^ 2) * (K / √(2 * π)) ^ 2 / E * sin θ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_sin_ne_zero, Measure.ae_ne volume π] with θ hs hne hθ
    rw [uIoc_of_le (by linarith [pi_pos])] at hθ
    exact opening_density hE hr ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩ hs
  rw [h, intervalIntegral.integral_const_mul, integral_sin_sq, div_pow, sq_sqrt (by positivity)]
  simp
  field_simp

/-- **The condition `n ≥ 3` cannot be left out of T3.** For every `1 < n < 3` the elastic crack in
the opening mode, plane strain and `A = 0`, satisfies conditions 1 to 6 of T3, and its flux has the
limit `(1-ν²)K²/E`. -/
theorem opening_limit {K : ℝ} (hK : 0 < K) (hE : 0 < E) (hn : 1 < n) (hn3 : n < 3) (hR : 0 < R) :
    IsPlaneCrack E ν 0 v n R (openingField E ν (K / √(2 * π))) ∧
    IsPlaneEnvelope n R (openingField E ν (K / √(2 * π)))
      (fun r => 2 * (1 + |ν|) * (K / √(2 * π)) * r ^ (-(1 / 2) : ℝ)) ∧
    Tendsto (planeFlux E ν (openingField E ν (K / √(2 * π)))) (𝓝[>] 0)
      (𝓝 ((1 - ν ^ 2) * K ^ 2 / E)) := by
  have hk : 0 < K / √(2 * π) := by positivity
  refine ⟨opening_crack hk.le hE hR, opening_envelope hk hn hn3 hR, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using (opening_flux hE hr).symm

end CrackTipNotes
