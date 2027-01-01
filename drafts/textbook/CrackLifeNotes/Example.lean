module

public import CrackLife.Example
public import CrackLifeNotes.BarSlopes
public import CrackLifeNotes.Bounds
public import CrackLifeNotes.CreepPower
public import CrackLifeNotes.EarlyCreep

/-!
# Cases with numbers and exercises

Each case applies one result to numbers, and so shows that its conditions can be met. The exercises
`first_slope_example`, `flat_bar` and `early_exercise` are those of the pages. The cases of a mesh
stand in `MeshExample.lean`.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-! ## One step -/

/-- With numbers: a front of the length 1 with `C* = 2`, `q = 1` and `D = 3` sweeps the area 12 in
the time 2. The integral of `1/C*` is 6, which is `D S T`. -/
theorem Example.exact_time_applied :
    ∫ x in (0 : ℝ)..12, (fun _ => (2 : ℝ)) x ^ (-(1 : ℝ)) = 3 * 1 * 2 :=
  exact_time (a := fun t => 6 * t) (by norm_num) continuousOn_const (fun _ _ => by norm_num)
    (by simp) (by norm_num) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t _ => by
      have := ((hasDerivAt_id t).const_mul (6 : ℝ)).hasDerivWithinAt (s := Icc 0 2)
      refine this.congr_deriv ?_
      norm_num

/-- With numbers: `C*` rises from 1 to 4 while the front sweeps the area 3, and `q = 1`. The
integral of `1/C*` is `ln 4 = 1.39`. `Growth.one_step`, which knows only the mean value 2.5 of `C*`,
gives 1.2. -/
theorem Example.one_front_applied :
    (3 : ℝ) ^ (1 + (1 : ℝ)) / (∫ x in (0 : ℝ)..3, (1 + x)) ^ (1 : ℝ)
      ≤ ∫ x in (0 : ℝ)..3, (1 + x) ^ (-(1 : ℝ)) ∧
    (3 : ℝ) ^ (1 + (1 : ℝ)) / (∫ x in (0 : ℝ)..3, (1 + x)) ^ (1 : ℝ) = 1.2 ∧
    ∫ x in (0 : ℝ)..3, (1 + x) ^ (-(1 : ℝ)) = Real.log 4 := by
  refine ⟨one_front (C := fun x => 1 + x) one_pos three_pos (by fun_prop)
    fun x hx => by linarith [hx.1], ?_, ?_⟩
  · rw [intervalIntegral.integral_add (by simp) (by simp)]
    norm_num
  · rw [intervalIntegral.integral_comp_add_left (fun x => x ^ (-(1 : ℝ))) 1]
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num

/-- With numbers: twice the front length halves the least time. -/
theorem Example.least_scaling_applied :
    (4 : ℝ) ^ (1 + (1 : ℝ)) / (1 * (2 * 1) * 1 ^ (1 : ℝ))
      = 2⁻¹ * (4 ^ (1 + (1 : ℝ)) / (1 * 1 * 1 ^ (1 : ℝ))) :=
  (least_scaling (q := 1) (α := 4) (E := 1) (D := 1) (S := 1) (r := 2) (by norm_num) one_pos).2

/-! ## Several steps -/

/-- With numbers: an estimate that is too high by a quarter of the rise makes the sum longer
than 1. -/
theorem Example.uneven_applied :
    (1 : ℝ) < ((1 + 2 * (1 / 4)) ^ (-(1 : ℝ)) + (1 - 2 * (1 / 4)) ^ (-(1 : ℝ))) / 2 :=
  uneven one_pos (by norm_num) (by norm_num)

/-- With numbers: `C` rises from 1 to 10 along a straight line, one step. -/
theorem Example.step_error_applied :
    (∫ x in (0 : ℝ)..1, (1 + 9 * x) ^ (-(0.85 : ℝ))) / (1 * 1)
      - (∑ i ∈ Finset.range 1, 1 / ((1 : ℕ) : ℝ) * (fun _ => 11 / 2 : ℕ → ℝ) i ^ (-(0.85 : ℝ)))
        / (1 * 1)
    ≤ 0.86 * (1 / (1 * 1 * 1 ^ (0.85 : ℝ))) / ((1 : ℕ) : ℝ) :=
  step_error (C := fun x => 1 + 9 * x) one_pos one_pos one_pos one_pos (by fun_prop)
    (fun a _ b _ h => by
      change 1 + 9 * a ≤ 1 + 9 * b
      linarith) (by norm_num) (by norm_num) 1 one_pos _ fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_id]
      simp
      norm_num

/-! ## The creep power -/

/-- With numbers: a body of the volume 1 under uniform tension 2, with `A = 1` and `n = 3`, that can
only make its own creep motion. Its creep power is a quarter of the power of the load. -/
theorem Example.norton_applied {s : Tensor} :
    inner ℝ s (flow 1 3 s) = (3 + 1) * creepPower (Measure.dirac ()) (norton 1 3)
      {(⟨fun _ => flow 1 3 s, inner ℝ s (flow 1 3 s)⟩ : Motion Unit Tensor)} :=
  (real_least (A := 1) (n := 3) (vol := Measure.dirac ()) (σ := fun _ => s)
    (m := ⟨fun _ => flow 1 3 s, inner ℝ s (flow 1 3 s)⟩) zero_le_one (by norm_num)
    (by
      rintro _ rfl
      simp) (mem_singleton _) fun _ => rfl).2.2

/-- With numbers: two equal bars under the load 2, of which bar 1 carries three quarters. -/
theorem Example.norton_applied_2 :
    ∫ i, norton 1 1 (barStress 2 1 1 (3 / 4) i) ∂bars 1 1 1 = 5 / 4 := by
  rw [(two_bars_power (A := 1) (n := 1) one_pos one_pos two_pos one_pos one_pos (by norm_num)
    (by norm_num)).2.2, norton, mises_tension (by norm_num)]
  norm_num

/-- The conditions of `velocity_bound` can be met: a body of the volume 1 with the single
motion `e`. -/
theorem Example.norton_applied_3 {s e : Tensor} (h : trace e = 0) :
    inner ℝ s e - ∫ _, dissipation 1 3 e ∂(Measure.dirac ())
      ≤ creepPower (Measure.dirac ()) (norton 1 3)
        {(⟨fun _ => e, inner ℝ s e⟩ : Motion Unit Tensor)} :=
  velocity_bound (m := ⟨fun _ => e, inner ℝ s e⟩) one_pos (by norm_num) (mem_singleton _)
    (fun _ => h) (integrable_const (dissipation 1 3 e)) ⟨_, fun _ => s, by
      rintro _ rfl
      simp, integrable_const (norton 1 3 s), rfl⟩

/-- With numbers: `n = 1`, `L = 2` and `D = 1`. The motion is the best multiple of itself, and the
lower bound is 1. -/
theorem Example.best_multiple_applied : ((1 : ℝ) * 2 / ((1 + 1) * 1)) ^ (1 : ℝ) * 2
    - (((1 : ℝ) * 2 / ((1 + 1) * 1)) ^ (1 : ℝ)) ^ (((1 : ℝ) + 1) / 1) * 1 = 1 := by
  rw [best_multiple (n := 1) (L := 2) (D := 1) one_pos zero_le_two one_pos]
  norm_num

/-- A bar whose cross-section has the area 1 and whose length is 1, under the load 1, with `A = 1`
and `n = 3`. Its walls prevent all strain along the second axis, and it can only stretch uniformly.
The creep power is 9/64. This is 9/16 of the value 1/4 for free contraction. -/
theorem Example.plane_strain_applied :
    creepPower (bar (volume.restrict (Ioc (0 : ℝ) 1)) (1 / 2)) (norton 1 3)
      {m | ∃ e : ℝ, m = ⟨fun _ => squeeze e, 1 * (2 * (1 / 2) * e)⟩} = 9 / 64 := by
  have F1 : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by simp [Measure.real]
  have F0 : 0 < (volume.restrict (Ioc (0 : ℝ) 1)).real univ := by
    rw [F1]
    exact one_pos
  rw [plane_strain _ (1 / 2) 1 one_pos three_pos (by norm_num) one_pos F0 ?_ ?_]
  · rw [F1, barPower, show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.rpow_natCast, div_pow, show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_three]
    norm_num
  · rintro m ⟨e, rfl⟩
    exact ⟨intact_axial ∅ (squeeze_axial e), fun _ => squeeze_wall e⟩
  · exact fun e => ⟨e, rfl⟩

/-! ## The slopes of the bar -/

/-- **The first slope can be too high.** With `F = 1`, `F_c = 0.1`, `n = 3` and steps of 0.01 the
first slope, which starts from the bar without cracks, is higher than the second one. -/
theorem first_slope_example :
    (barPower (1 / 2) 1 1 3 (1 - 1 / 10 - 2 / 100) - barPower (1 / 2) 1 1 3 (1 - 1 / 10 - 1 / 100))
        / (1 / 100)
      < (barPower (1 / 2) 1 1 3 (1 - 1 / 10 - 1 / 100) - barPower (1 / 2) 1 1 3 1) / (1 / 100) := by
  rw [Wires.power_eq (by norm_num), Wires.power_eq (by norm_num), Wires.power_eq (by norm_num)]
  norm_num

/-- With numbers: twice the constant `A` and `q = 0.85` make the time shorter by a factor of at
least 1.8. -/
theorem Example.le_root_applied : (1.8 : ℝ) ≤ 2 ^ (0.85 : ℝ) := by
  have h := le_root (x := 2) (r := 1.8) (by norm_num) (by norm_num) 17 20 (by norm_num)
    (by norm_num)
  refine h.trans (le_of_eq ?_)
  norm_num

/-- **Exercise on the bar with cracks** in N, mm and hours: the sum of `bar_life` for the two steps,
divided by `D S` with `S = 80`, is at least 612 000 hours. -/
theorem flat_bar :
    let U := barPower 80 360000 (6.391 / 10 ^ 31) 10.18
    612000 ≤ 1 / (0.3252 * 80) * (400 * ((U 3200 - U 4000) / 400) ^ (-(0.85 : ℝ))
      + 400 * ((U 2800 - U 3200) / 400) ^ (-(0.85 : ℝ))) := by
  intro U
  -- the power 10.18 is the power 10 times the root `9/50`
  have split : ∀ x : ℝ, 0 < x → x ^ (10.18 : ℝ) = x ^ 10 * x ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) :=
    fun x hx => by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]
      norm_num
  have v : ∀ a : ℝ, 0 < a → U a = 640000 * (6.391 / 10 ^ 31) * 90 / 11.18 * (90 : ℝ) ^ (10.18 : ℝ)
      * (4000 / a) ^ (10.18 : ℝ) := by
    intro a ha
    have e : (360000 : ℝ) / a = 90 * (4000 / a) := by
      field_simp
      norm_num
    simp only [U, barPower]
    rw [e, show (10.18 : ℝ) + 1 = 1 + 10.18 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.mul_rpow (by norm_num) (by positivity)]
    field_simp
    norm_num
  -- bounds of the three roots
  have a1 := root_le (x := 90) (r := 2.247831) (by norm_num) (by norm_num) 9 50 (by norm_num)
    (by norm_num)
  have a0 : (0 : ℝ) < 90 ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) := by positivity
  have b1 := root_le (x := 5 / 4) (r := 1.0409834) (by norm_num) (by norm_num) 9 50 (by norm_num)
    (by norm_num)
  have b0 := le_root (x := 5 / 4) (r := 1.0409833) (by norm_num) (by norm_num) 9 50 (by norm_num)
    (by norm_num)
  have c1 := root_le (x := 10 / 7) (r := 1.0663073) (by norm_num) (by norm_num) 9 50 (by norm_num)
    (by norm_num)
  have c0 := le_root (x := 10 / 7) (r := 1.0663072) (by norm_num) (by norm_num) 9 50 (by norm_num)
    (by norm_num)
  -- the bound for the three areas
  have u1 := v 3200 (by norm_num)
  have u0 := v 4000 (by norm_num)
  have u2 := v 2800 (by norm_num)
  rw [show (4000 : ℝ) / 3200 = 5 / 4 by norm_num, split 90 (by norm_num),
    split (5 / 4) (by norm_num)] at u1
  rw [show (4000 : ℝ) / 4000 = 1 by norm_num, split 90 (by norm_num), Real.one_rpow, mul_one] at u0
  rw [show (4000 : ℝ) / 2800 = 10 / 7 by norm_num, split 90 (by norm_num),
    split (10 / 7) (by norm_num)] at u2
  set X := (90 : ℝ) ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ))
  set Y := (5 / 4 : ℝ) ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ))
  set Z := (10 / 7 : ℝ) ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ))
  have y : 0 < (5 / 4 : ℝ) ^ 10 * Y - 1 := by nlinarith
  have z : 0 < (10 / 7 : ℝ) ^ 10 * Z - (5 / 4) ^ 10 * Y := by nlinarith
  have e1 : (U 3200 - U 4000) / 400
      = 640000 * (6.391 / 10 ^ 31) * 90 / 11.18 * 90 ^ 10 / 400
        * (X * ((5 / 4 : ℝ) ^ 10 * Y - 1)) := by
    rw [u1, u0]
    ring
  have e2 : (U 2800 - U 3200) / 400 = 640000 * (6.391 / 10 ^ 31) * 90 / 11.18 * 90 ^ 10 / 400
      * (X * ((10 / 7 : ℝ) ^ 10 * Z - (5 / 4) ^ 10 * Y)) := by
    rw [u2, u1]
    ring
  -- the two slopes, and their powers
  have l1 : X * ((5 / 4 : ℝ) ^ 10 * Y - 1) ≤ 2.247831 * ((5 / 4 : ℝ) ^ 10 * 1.0409834 - 1) :=
    mul_le_mul a1 (by linarith) y.le (by norm_num)
  have l2 : X * ((10 / 7 : ℝ) ^ 10 * Z - (5 / 4) ^ 10 * Y)
      ≤ 2.247831 * ((10 / 7 : ℝ) ^ 10 * 1.0663073 - (5 / 4 : ℝ) ^ 10 * 1.0409833) :=
    mul_le_mul a1 (by linarith) z.le (by norm_num)
  have p0 : 29066.84 ≤ ((U 3200 - U 4000) / 400) ^ (-(0.85 : ℝ)) := by
    refine slope_root (u := 5.609751 / 10 ^ 6) ?_ ?_ (by norm_num) (by norm_num)
    · rw [e1]
      positivity
    · rw [e1]
      exact (mul_le_mul_of_nonneg_left l1 (by norm_num)).trans (by norm_num)
  have p1 : 10739.4 ≤ ((U 2800 - U 3200) / 400) ^ (-(0.85 : ℝ)) := by
    refine slope_root (u := 18.09965 / 10 ^ 6) ?_ ?_ (by norm_num) (by norm_num)
    · rw [e2]
      positivity
    · rw [e2]
      exact (mul_le_mul_of_nonneg_left l2 (by norm_num)).trans (by norm_num)
  calc (612000 : ℝ) ≤ 1 / (0.3252 * 80) * (400 * 29066.84 + 400 * 10739.4) := by norm_num
    _ ≤ _ := by gcongr

/-! ## Early creep -/

/-- A front whose reference stress rises from 100 to 120 MPa within 1000 h, with `E = 150,000` MPa,
the creep rate `1e-14 σ⁵` per hour and a creep rate at the start that is twice the rate of secondary
creep. The redistribution time of the rule is 8 h. -/
theorem Example.redistribution_applied : ∀ t ∈ Ioc (0 : ℝ) 1000,
    (∫ s in (0 : ℝ)..t, (1 + Real.exp (-s))) / 8
      ≤ (∫ s in (0 : ℝ)..t, (1 + Real.exp (-s)) * (1e-14 * (100 + s / 50) ^ (5 : ℝ)))
        / ((100 + t / 50) / 150000) := by
  have c : Continuous fun s : ℝ => 1 + Real.exp (-s) := by fun_prop
  have p : Continuous fun s : ℝ => (100 + s / 50) ^ (5 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)
  have h := redistribution (A := 1e-14) (E := 150000) (n := 5) (σ₀ := 100) (σm := 120) (T := 1000)
    (σ := fun t => 100 + t / 50) (h := fun s => 1 + Real.exp (-s)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht => by linarith [ht.1]) (fun t ht => by linarith [ht.2])
    (fun t _ => by positivity) (c.intervalIntegrable _ _)
    ((c.mul (continuous_const.mul p)).intervalIntegrable _ _)
  rwa [show (120 : ℝ) / 150000 / (1e-14 * 100 ^ (5 : ℝ)) = 8 by
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num] at h

/-- With numbers: `h = 2` and `τ = 1`. The time is then 1/2. -/
theorem Example.shorter_time_applied :
    ∃ t ∈ Ioc (0 : ℝ) 1, t = 1 / 2 ∧ least 2 1 3 ≤ least 2 t 3 := by
  obtain ⟨t, ht, h1, h2⟩ := shorter_time (m := 2) (τ := 1) (s := 3) (h := fun _ => 2) one_le_two
    one_pos (by norm_num) (fun _ _ => one_le_two) intervalIntegrable_const
  refine ⟨t, ht, ?_, h2⟩
  simp at h1
  linarith

/-- With numbers: `q = 1/2` leaves `√2 - 1` of a least time that is equal to the redistribution
time. -/
theorem Example.least_self_applied :
    least (1 / (1 - 1 / 2)) 3 3 = (2 ^ (1 - 1 / 2 : ℝ) - 1) * 3 :=
  least_self (by norm_num) (by norm_num)

/-- **Exercise on early creep**, in hours: `q = 0.7`, the redistribution time 20 000 and the least
time 50 000 in steady creep. -/
theorem early_exercise : 30695 ≤ least (1 / (1 - 0.7)) 20000 50000 := by
  have b := le_root (x := 2 / 5) (r := 0.047155) (by norm_num) (by norm_num) 10 3 (by norm_num)
    (by norm_num)
  have a := le_root (x := 1.047155) (r := 1.0139) (by norm_num) (by norm_num) 3 10 (by norm_num)
    (by norm_num)
  have e : (1 / (1 - 0.7) : ℝ) = ((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by norm_num
  have e' : 1 / (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) := by norm_num
  -- the time 50 000 is taken out of the sum
  have f : (20000 : ℝ) ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) + 50000 ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
      = 50000 ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
        * ((2 / 5) ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) + 1) := by
    rw [show (20000 : ℝ) = 50000 * (2 / 5) by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    ring
  have g : ((50000 : ℝ) ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) ^ (((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))
      = 50000 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  rw [least, e, e', f, Real.mul_rpow (by positivity) (by positivity), g]
  have := a.trans (Real.rpow_le_rpow (by norm_num)
    (by linarith : (1.047155 : ℝ) ≤ (2 / 5) ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) + 1)
    (by positivity : 0 ≤ ((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)))
  linarith

/-! ## Limits of many steps and the factor on the creep rate -/

/-- `C* = 1 + x` up to the grown area 1 with `q = 1`, in one step: the sum is `1/1.5`, and the
integral of `1/C*` is not smaller. -/
theorem Example.sum_le_integral_applied :
    (1 : ℝ) * (3 / 2) ^ (-(1 : ℝ)) ≤ ∫ x in (0 : ℝ)..1, (1 + x) ^ (-(1 : ℝ)) := by
  have mean : ∫ x in (0 : ℝ)..1, (1 + x) = 3 / 2 := by
    rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num
  have h := sum_le_integral (q := 1) (A := 1) (C := fun x => 1 + x) one_pos (by fun_prop)
    (fun x hx => by linarith [hx.1]) 1 (fun i => i) (fun _ => 3 / 2) (by simp) Nat.strictMono_cast
    (by simp) fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using mean.symm
  simpa using h

/-- All constants one, `q = 1`, and a bar with the area 2 up to the grown area 1. Every sum is at
most 7/3 and so at most 3. By `bar_limit` the integral, which is 7/3, is at most 3. -/
theorem Example.bar_limit_applied : (1 : ℝ) * ((2 ^ 3 - 1 ^ 3) / 3) ≤ 3 := by
  have e : ((1 : ℝ) / (1 + 1) * (2 * 1 * 1 * 1 ^ ((1 : ℝ) + 1))) ^ (-(1 : ℝ)) *
      ((2 ^ (((1 : ℝ) + 1) * 1 + 1) - (2 - 1) ^ (((1 : ℝ) + 1) * 1 + 1)) /
        (((1 : ℝ) + 1) * 1 + 1)) = 1 * ((2 ^ 3 - 1 ^ 3) / 3) := by
    rw [show ((1 : ℝ) + 1) * 1 + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_natCast]
    norm_num
  rw [← e]
  refine bar_limit (H := 1) (P := 1) (A := 1) (n := 1) one_pos one_pos one_pos one_pos one_pos
    one_pos one_lt_two fun k hk => ?_
  refine (bar_sums (H := 1) (P := 1) (A := 1) (n := 1) (q := 1) (a := 1) (B := 2) one_pos one_pos
    one_pos one_pos one_pos one_pos one_lt_two k hk).trans ?_
  rw [e]; norm_num

/-- Twice the constant `A` and `q = 1`: the creep power of the bar is doubled, and the least time
for two steps of the sizes 1 with the slopes 1 and 2 is halved. -/
theorem Example.margin_applied :
    barPower 1 1 (2 * 1) 3 1 = 2 * barPower 1 1 1 3 1 ∧
    ∑ i ∈ Finset.range 2, 1 * (2 * ((i : ℝ) + 1)) ^ (-(1 : ℝ)) =
      2 ^ (-(1 : ℝ)) * ∑ i ∈ Finset.range 2, 1 * ((i : ℝ) + 1) ^ (-(1 : ℝ)) :=
  margin two_pos 2 (fun _ => 1) (fun i => (i : ℝ) + 1) fun _ _ => by positivity

end CrackLifeNotes
