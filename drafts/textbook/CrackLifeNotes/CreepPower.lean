module

public import CrackLife.HinderedBar

/-!
# Creep power: the minimum principle and bodies with a known value

* `flow`, `flow_tension`, `inner_flow`: the multiaxial Norton law and its power.
* `norton_tangent`, `real_least`: the creep power per volume lies above its tangent, and so the real
  stress has the least creep power of all stresses in equilibrium.
* `two_bars`, `two_bars_power`: two parallel bars, of which one may be cut.
* `plane_strain`: a bar whose walls prevent all strain along one axis.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-! ## The multiaxial Norton law -/

/-- The creep rate of the multiaxial Norton law, `3/2 A mises^(n-1)` times the deviator. -/
def flow (A n : ℝ) (s : Tensor) : Tensor := (3 / 2 * (A * mises s ^ (n - 1))) • dev s

theorem mises_mul (r s : Tensor) : mises r * mises s = 3 / 2 * (‖dev r‖ * ‖dev s‖) := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  unfold mises
  linear_combination ‖dev r‖ * ‖dev s‖ * this

theorem mises_sq (s : Tensor) : mises s * mises s = 3 / 2 * ‖dev s‖ ^ 2 := by
  rw [mises_mul, sq]

/-- The deviator keeps the volume. -/
theorem trace_dev (s : Tensor) : trace (dev s) = 0 := by
  simp [trace, dev]
  ring

theorem pow_pred {x n : ℝ} (hx : 0 ≤ x) (hn : 0 < n) : x ^ (n - 1) * x = x ^ n := by
  rw [← Real.rpow_add_one' hx (by simpa using hn.ne'), sub_add_cancel]

theorem pow_split {x n : ℝ} (hx : 0 ≤ x) (hn : 0 < n) : x ^ (n - 1) * (x * x) = x ^ (n + 1) := by
  rw [← mul_assoc, pow_pred hx hn, Real.rpow_add_one' hx (by positivity)]

/-- In uniaxial tension the multiaxial law gives the Norton law `A s^n` along the axis and
`-A s^n / 2` across it. -/
theorem flow_tension {A n s : ℝ} (hn : 0 < n) (hs : 0 ≤ s) :
    flow A n (tension s) (2, 2) = A * s ^ n ∧ flow A n (tension s) (0, 0) = -(A * s ^ n) / 2 ∧
      flow A n (tension s) (1, 1) = -(A * s ^ n) / 2 := by
  rw [flow, mises_tension hs, ← pow_pred hs hn]
  refine ⟨?_, ?_, ?_⟩ <;> simp [dev, tension, trace] <;> ring

/-- The stress does the power `(n+1) w` at its own creep rate. -/
theorem inner_flow {A n : ℝ} (hn : 0 < n) (s : Tensor) :
    inner ℝ s (flow A n s) = (n + 1) * norton A n s := by
  have h : inner ℝ s (dev s) = ‖dev s‖ ^ 2 := by
    rw [inner_dev s _ (trace_dev s), real_inner_self_eq_norm_sq]
  have h1 := mises_sq s
  have h2 := pow_split (mises_nonneg s) hn
  rw [flow, inner_smul_right, h, norton]
  rw [show (n + 1) * (A * mises s ^ (n + 1) / (n + 1)) = A * mises s ^ (n + 1) by field_simp,
    ← h2, h1]
  ring

/-- Another stress `r` does at most the power `A mises(r) mises(s)^n` at the creep rate of `s`. -/
theorem inner_flow_le {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) (r s : Tensor) :
    inner ℝ r (flow A n s) ≤ A * (mises r * mises s ^ n) := by
  have hm := mises_nonneg s
  rw [flow, inner_smul_right, inner_dev r _ (trace_dev s)]
  calc 3 / 2 * (A * mises s ^ (n - 1)) * inner ℝ (dev r) (dev s)
      ≤ 3 / 2 * (A * mises s ^ (n - 1)) * (‖dev r‖ * ‖dev s‖) := by
        gcongr
        exact real_inner_le_norm _ _
    _ = A * mises s ^ (n - 1) * (mises r * mises s) := by
        rw [mises_mul]
        ring
    _ = A * (mises r * mises s ^ n) := by
        rw [← pow_pred hm hn]
        ring

/-! ## The minimum principle -/

/-- **The creep power per volume lies above its tangent.** `s` is the real stress, and `r` is any
other. -/
theorem norton_tangent {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) (r s : Tensor) :
    norton A n s + inner ℝ (r - s) (flow A n s) ≤ norton A n r := by
  have h := inner_flow_le hA hn r s
  have y := mul_le_mul_of_nonneg_left (young_two hn (mises_nonneg r) (mises_nonneg s)) hA
  have f := inner_flow (A := A) hn s
  have e : A * (mises r ^ (n + 1) / (n + 1) + n / (n + 1) * mises s ^ (n + 1))
      = norton A n r + n * norton A n s := by
        unfold norton
        field_simp
  rw [e] at y
  rw [inner_sub_left, f]
  linarith

/-- **Minimum principle.** `σ` is in equilibrium with the loads, and its creep rate is the strain
rate of a motion `m` that the body can make. So `σ` is the real stress of steady creep. Then no
stress field in equilibrium has a lower creep power, the creep power of the body is that of `σ`, and
the power of the loads is `n + 1` times as large. -/
theorem real_least {B : Type*} [MeasurableSpace B] {vol : Measure B} {K : Set (Motion B Tensor)}
    {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) {σ : B → Tensor} (hσ : Balances vol K σ)
    {m : Motion B Tensor} (hm : m ∈ K) (real : ∀ x, m.rate x = flow A n (σ x)) :
    (∀ r, Balances vol K r → Integrable (fun x => norton A n (r x)) vol →
      ∫ x, norton A n (σ x) ∂vol ≤ ∫ x, norton A n (r x) ∂vol) ∧
    creepPower vol (norton A n) K = ∫ x, norton A n (σ x) ∂vol ∧
    m.load = (n + 1) * creepPower vol (norton A n) K := by
  obtain ⟨i1, h1⟩ := hσ m hm
  have e : (fun x => inner ℝ (σ x) (m.rate x)) = fun x => (n + 1) * norton A n (σ x) := by
    funext x
    rw [real, inner_flow hn]
  rw [e] at i1 h1
  have i0 : Integrable (fun x => norton A n (σ x)) vol := by
    have := i1.const_mul (n + 1)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    field_simp
  have least : ∀ r, Balances vol K r → Integrable (fun x => norton A n (r x)) vol →
      ∫ x, norton A n (σ x) ∂vol ≤ ∫ x, norton A n (r x) ∂vol := by
    intro r hr ir
    obtain ⟨i2, h2⟩ := hr m hm
    have t : ∫ x, (inner ℝ (r x) (m.rate x) - n * norton A n (σ x)) ∂vol
        ≤ ∫ x, norton A n (r x) ∂vol := by
      refine integral_mono (i2.sub (i0.const_mul n)) ir fun x => ?_
      have := norton_tangent hA hn (r x) (σ x)
      rw [inner_sub_left, inner_flow hn] at this
      simp only [real]
      linarith
    rw [integral_sub i2 (i0.const_mul n), h2, integral_const_mul, ← h1, integral_const_mul] at t
    linarith
  have c : creepPower vol (norton A n) K = ∫ x, norton A n (σ x) ∂vol := by
    refine le_antisymm (creepPower_le (norton_nonneg hA hn.le) hσ i0) ?_
    refine le_csInf ⟨_, σ, hσ, i0, rfl⟩ ?_
    rintro _ ⟨r, hr, ir, rfl⟩
    exact least r hr ir
  exact ⟨least, c, by rw [c, ← h1, integral_const_mul]⟩

/-! ## Two parallel bars -/

/-- **Two parallel bars.** Bar 1 has the share `f` of the section and carries the share `b` of the
load. The creep power, relative to the intact pair with equal stresses, is at least 1. It is 1 for
`b = f`, and `(1/f)^n` for `b = 1`, if bar 2 is cut. -/
theorem two_bars {n f b : ℝ} (hn : 0 < n) (f0 : 0 < f) (f1 : f < 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    1 ≤ f * (b / f) ^ (n + 1) + (1 - f) * ((1 - b) / (1 - f)) ^ (n + 1) ∧
      f * (f / f) ^ (n + 1) + (1 - f) * ((1 - f) / (1 - f)) ^ (n + 1) = 1 ∧
      f * (1 / f) ^ (n + 1) + (1 - f) * ((1 - 1) / (1 - f)) ^ (n + 1) = (1 / f) ^ n := by
  have g0 : 0 < 1 - f := by linarith
  have t : ∀ y : ℝ, 0 ≤ y → 1 + (n + 1) * (y - 1) ≤ y ^ (n + 1) := fun y hy => by
    have := one_add_mul_self_le_rpow_one_add (s := y - 1) (by linarith) (p := n + 1) (by linarith)
    simpa using this
  refine ⟨?_, by rw [div_self f0.ne', div_self g0.ne']; simp, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (t (b / f) (by positivity)) f0.le
    have h2 := mul_le_mul_of_nonneg_left
      (t ((1 - b) / (1 - f)) (div_nonneg (by linarith) g0.le)) g0.le
    have e1 : f * (1 + (n + 1) * (b / f - 1)) = f + (n + 1) * (b - f) := by field_simp
    have e2 : (1 - f) * (1 + (n + 1) * ((1 - b) / (1 - f) - 1)) = (1 - f) + (n + 1) * (f - b) := by
      field_simp
      ring
    rw [e1] at h1
    rw [e2] at h2
    linarith
  · rw [sub_self, zero_div, Real.zero_rpow (by linarith), mul_zero, add_zero,
      Real.rpow_add (by positivity), Real.rpow_one]
    field_simp

/-- The volume of two bars of the length `L` with the sections `F₁` and `F₂`. -/
def bars (L F₁ F₂ : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (L * F₁) • Measure.dirac 0 + ENNReal.ofReal (L * F₂) • Measure.dirac 1

/-- Motions of the two bars: the ends part at the rate `δ`. If bar 2 is cut, it may stretch at any
rate. -/
def joint (L P : ℝ) (cut : Prop) : Set (Motion (Fin 2) Tensor) :=
  {m | ∃ δ, m.load = P * δ ∧ m.rate 0 (2, 2) = δ / L ∧ (cut ∨ m.rate 1 (2, 2) = δ / L)}

/-- Uniaxial stresses, if bar 1 carries the share `b` of the load. -/
def barStress (P F₁ F₂ b : ℝ) (i : Fin 2) : Tensor :=
  tension (if i = 0 then b * P / F₁ else (1 - b) * P / F₂)

/-- The integral over both bars is the sum of their volumes times the values in them. -/
theorem integral_bars {L F₁ F₂ : ℝ} (hL : 0 < L) (h1 : 0 < F₁) (h2 : 0 < F₂) (f : Fin 2 → ℝ) :
    Integrable f (bars L F₁ F₂) ∧ ∫ i, f i ∂bars L F₁ F₂ = L * F₁ * f 0 + L * F₂ * f 1 := by
  have i : ∀ (c : ℝ) (k : Fin 2), Integrable f (ENNReal.ofReal c • Measure.dirac k) := fun c k =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(i _ _).add_measure (i _ _), ?_⟩
  rw [bars, integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul]

/-- **Creep power of two bars.** Every share `b` of the load is in equilibrium if the ends move
together, and only `b = 1` if bar 2 is cut. The creep power is that of the intact pair under equal
stresses times the function of `two_bars`. -/
theorem two_bars_power {A n L P F₁ F₂ b : ℝ} (hn : 0 < n) (hL : 0 < L) (hP : 0 < P) (h1 : 0 < F₁)
    (h2 : 0 < F₂) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    Balances (bars L F₁ F₂) (joint L P False) (barStress P F₁ F₂ b) ∧
      (Balances (bars L F₁ F₂) (joint L P True) (barStress P F₁ F₂ b) ↔ b = 1) ∧
      ∫ i, norton A n (barStress P F₁ F₂ b i) ∂bars L F₁ F₂
        = L * (F₁ + F₂) * norton A n (tension (P / (F₁ + F₂)))
          * (F₁ / (F₁ + F₂) * (b / (F₁ / (F₁ + F₂))) ^ (n + 1)
            + (1 - F₁ / (F₁ + F₂)) * ((1 - b) / (1 - F₁ / (F₁ + F₂))) ^ (n + 1)) := by
  have F0 : 0 < F₁ + F₂ := by positivity
  have work : ∀ m : Motion (Fin 2) Tensor,
      ∫ i, inner ℝ (barStress P F₁ F₂ b i) (m.rate i) ∂bars L F₁ F₂
        = L * P * (b * m.rate 0 (2, 2) + (1 - b) * m.rate 1 (2, 2)) := fun m => by
    rw [(integral_bars hL h1 h2 _).2]
    simp only [barStress, inner_tension, ite_eq_left, one_ne_zero, ite_false]
    field_simp
  refine ⟨?_, ⟨fun h => ?_, ?_⟩, ?_⟩
  · rintro m ⟨δ, hl, e0, e1⟩
    refine ⟨(integral_bars hL h1 h2 _).1, ?_⟩
    rw [work, hl, e0, e1.resolve_left id]
    field_simp
    ring
  · have := (h ⟨fun i => if i = 0 then 0 else tension 1, 0⟩ ⟨0, by simp, by simp, Or.inl trivial⟩).2
    rw [work] at this
    have e : L * P * (1 - b) = 0 := by simpa [tension] using this
    have : 1 - b = 0 := by
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h (by positivity)
      · exact h
    linarith
  · rintro rfl m ⟨δ, hl, e0, -⟩
    refine ⟨(integral_bars hL h1 h2 _).1, ?_⟩
    rw [work, hl, e0]
    field_simp
    ring
  · have f2 : 1 - F₁ / (F₁ + F₂) = F₂ / (F₁ + F₂) := by
      field_simp
      ring
    have s0 : 0 ≤ P / (F₁ + F₂) := by positivity
    have p1 : b * P / F₁ = P / (F₁ + F₂) * (b / (F₁ / (F₁ + F₂))) := by field_simp
    have p2 : (1 - b) * P / F₂ = P / (F₁ + F₂) * ((1 - b) / (F₂ / (F₁ + F₂))) := by field_simp
    have q1 : 0 ≤ b / (F₁ / (F₁ + F₂)) := by positivity
    have q2 : 0 ≤ (1 - b) / (F₂ / (F₁ + F₂)) := div_nonneg (by linarith) (by positivity)
    rw [(integral_bars hL h1 h2 _).2, f2]
    simp only [barStress, norton, ite_eq_left, one_ne_zero, ite_false]
    rw [p1, p2, mises_tension (mul_nonneg s0 q1), mises_tension (mul_nonneg s0 q2),
      mises_tension s0, Real.mul_rpow s0 q1, Real.mul_rpow s0 q2]
    have g1 : F₁ = (F₁ + F₂) * (F₁ / (F₁ + F₂)) := by field_simp
    have g2 : F₂ = (F₁ + F₂) * (F₂ / (F₁ + F₂)) := by field_simp
    generalize (b / (F₁ / (F₁ + F₂))) ^ (n + 1) = X
    generalize ((1 - b) / (F₂ / (F₁ + F₂))) ^ (n + 1) = Y
    generalize (P / (F₁ + F₂)) ^ (n + 1) = Z
    field_simp

/-! ## A bar in plane strain -/

section Bar
variable {Y : Type*} [MeasurableSpace Y] (F : Measure Y) [IsFiniteMeasure F] (H P : ℝ)

/-- **Plane strain.** A bar without cracks, whose walls prevent all strain along the second axis.
The uniform stretching without this strain is a motion that the supports allow. Then the creep power
is `(√3/2)^(n+1)` times that of the bar with free contraction. -/
theorem plane_strain {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 < P)
    (hF : 0 < F.real univ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hK : ∀ m ∈ K, IsAxial F H P ∅ m ∧ ∀ x, m.rate x (1, 1) = 0)
    (free : ∀ e : ℝ, (⟨fun _ => squeeze e, P * (2 * H * e)⟩ : Motion (Y × ℝ) Tensor) ∈ K) :
    creepPower (bar F H) (norton A n) K = (√3 / 2) ^ (n + 1) * barPower H P A n (F.real univ) := by
  have hF' : 0 < F.real (∅ : Set Y)ᶜ := by rwa [compl_empty]
  have hm : wallMotion F H P A n ∅ ∈ K := by
    have := free (wallRate F P A n ∅)
    rwa [wallMotion, compl_empty, univ_prod_univ, indicator_univ]
  obtain ⟨up, ne⟩ := creepPower_walled_le hA.le hn.le hH hP.le MeasurableSet.empty hF' hK
  have low := le_creepPower_intact hA hn hH hP.le hF hm ne
  rw [compl_empty] at up
  rw [← wallFactor, ← barPower_scale]
  exact le_antisymm up low

/-- The conditions of `plane_strain` are met by the set of all axial motions without strain along
the second axis. -/
theorem plane_strain_all {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 < P)
    (hF : 0 < F.real univ) :
    creepPower (bar F H) (norton A n) {m | IsAxial F H P ∅ m ∧ ∀ x, m.rate x (1, 1) = 0}
      = (√3 / 2) ^ (n + 1) * barPower H P A n (F.real univ) :=
  plane_strain F H P hA hn hH hP hF (fun _ h => h) fun e =>
    ⟨intact_axial ∅ (squeeze_axial e), fun _ => squeeze_wall e⟩

/-- The factor of plane strain is below 1. -/
theorem plane_strain_lower {n : ℝ} (hn : 0 < n) : (√3 / 2) ^ (n + 1) < 1 := by
  refine Real.rpow_lt_one (by positivity) ?_ (by linarith)
  have : √3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end Bar

end CrackLifeNotes
