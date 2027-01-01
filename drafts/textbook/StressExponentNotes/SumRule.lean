module

public import Mathlib

/-!
# Sum rule for the exponent

The sensitivities of laws with a strength, a length or a threshold, the sum rule with its
conditions, and its additional term for a process with a fixed frequency.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponentNotes

/-- **Law with one strength**, `B σ^k (σ/s)^β`. The sensitivities are `k + β` for the stress and
`-β` for the strength. `c` times the stress changes the rate by `c^(k+β)`, `c` times the strength by
`c^(-β)`, and both together by `c^k`. -/
theorem oneStrength {B k β x z : ℝ} (hB : 0 < B) :
    let R := fun σ s : ℝ => B * σ ^ k * (σ / s) ^ β
    HasDerivAt (fun x => log (R (exp x) (exp z))) (k + β) x ∧
    HasDerivAt (fun z => log (R (exp x) (exp z))) (-β) z ∧
    ∀ c > 0, ∀ σ > 0, ∀ s > 0, R (c * σ) s = c ^ (k + β) * R σ s ∧
      R σ (c * s) = c ^ (-β) * R σ s ∧ R (c * σ) (c * s) = c ^ k * R σ s := by
  intro R
  have e : ∀ x z, log (R (exp x) (exp z)) = log B + k * x + β * (x - z) := fun x z => by
    simp only [R]
    rw [← exp_sub, log_mul (by positivity) (by positivity), log_mul hB.ne' (by positivity),
      log_rpow (exp_pos _), log_exp, log_rpow (exp_pos _), log_exp]
  refine ⟨?_, ?_, fun c hc σ hσ s hs => ⟨?_, ?_, ?_⟩⟩
  · simp only [e]
    exact ((((hasDerivAt_id' x).const_mul k).const_add (log B)).fun_add
      (((hasDerivAt_id' x).sub_const z).const_mul β)).congr_deriv (by ring)
  · simp only [e]
    exact ((((hasDerivAt_id' z).const_sub x).const_mul β).const_add (log B + k * x)).congr_deriv
      (by ring)
  · simp only [R]
    rw [mul_rpow hc.le hσ.le, mul_div_assoc, mul_rpow hc.le (by positivity), rpow_add hc]; ring
  · simp only [R]
    rw [show σ / (c * s) = c⁻¹ * (σ / s) by field_simp, mul_rpow (by positivity) (by positivity),
      inv_rpow hc.le, rpow_neg hc.le]
    ring
  · simp only [R]
    rw [mul_div_mul_left _ _ hc.ne', mul_rpow hc.le hσ.le]; ring

/-- **Definition.** The function `y z (y + z)/(y² + z²)`, and 0 at the origin. `partialOnly` uses
it. -/
def kink (y z : ℝ) : ℝ := y * z * (y + z) / (y ^ 2 + z ^ 2)

/-- **Definition.** The logarithm of a rate with two entries of the list. The arguments are the
logarithms of the stress and of the entries. The sign `a` or `b` is 1 for a length and -1 for a
strength. -/
def kinkRate (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := 3 * p.1 + kink (p.1 + a * p.2.1) (p.1 + b * p.2.2)

/-- **Partial derivatives alone are not sufficient**, for two lengths, two strengths, or one of
each. The rate obeys the scaling law with `m + 2 = 3`. At the origin its exponent is 4 and the two
sensitivities are 0. It is not totally differentiable there. -/
theorem partialOnly {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (∀ x y z u, kinkRate a b (x + u, y - a * u, z - b * u) = kinkRate a b (x, y, z) + 3 * u) ∧
    HasDerivAt (fun x => kinkRate a b (x, 0, 0)) 4 0 ∧
    HasDerivAt (fun y => kinkRate a b (0, y, 0)) 0 0 ∧
    HasDerivAt (fun z => kinkRate a b (0, 0, z)) 0 0 ∧
    ¬DifferentiableAt ℝ (kinkRate a b) (0, 0, 0) := by
  have ha' : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb' : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  have h₀ : ∀ x y z u, kinkRate a b (x + u, y - a * u, z - b * u)
      = kinkRate a b (x, y, z) + 3 * u := fun x y z u => by
    have e₁ : x + u + a * (y - a * u) = x + a * y := by linear_combination -u * ha'
    have e₂ : x + u + b * (z - b * u) = x + b * z := by linear_combination -u * hb'
    simp only [kinkRate, e₁, e₂]; ring
  have h₁ : HasDerivAt (fun x => kinkRate a b (x, 0, 0)) 4 0 := by
    have e : (fun x : ℝ => kinkRate a b (x, 0, 0)) = fun x => 4 * x := by
      funext x
      rcases eq_or_ne x 0 with rfl | h
      · simp [kinkRate, kink]
      · simp only [kinkRate, kink, mul_zero, add_zero]; field_simp; ring
    rw [e]; simpa using (hasDerivAt_id (0 : ℝ)).const_mul 4
  have h₂ : HasDerivAt (fun y => kinkRate a b (0, y, 0)) 0 0 := by
    have e : (fun y : ℝ => kinkRate a b (0, y, 0)) = fun _ => 0 := by
      funext y
      simp [kinkRate, kink]
    rw [e]; exact hasDerivAt_const _ _
  have h₃ : HasDerivAt (fun z => kinkRate a b (0, 0, z)) 0 0 := by
    have e : (fun z : ℝ => kinkRate a b (0, 0, z)) = fun _ => 0 := by
      funext z
      simp [kinkRate, kink]
    rw [e]; exact hasDerivAt_const _ _
  refine ⟨h₀, h₁, h₂, h₃, fun h => ?_⟩
  obtain ⟨D, hD⟩ := h
  have along {p : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} (h0 : p 0 = (0, 0, 0)) (hp : HasDerivAt p v 0) :
      HasDerivAt (fun t => kinkRate a b (p t)) (D v) 0 :=
    (show HasFDerivAt (kinkRate a b) D (p 0) by rw [h0]; exact hD).comp_hasDerivAt 0 hp
  have i := hasDerivAt_id' (0 : ℝ)
  have c := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have m (q : ℝ) : HasDerivAt (fun t : ℝ => -q * t) (-q) 0 := by simpa using i.const_mul (-q)
  have d₁ := (along rfl (i.prodMk (c.prodMk c))).unique h₁
  have d₂ := (along rfl (c.prodMk (i.prodMk c))).unique h₂
  have d₃ := (along rfl (c.prodMk (c.prodMk i))).unique h₃
  have d₄ : D (1, -a, -b) = 3 := by
    refine (along (by simp) (i.prodMk ((m a).prodMk (m b)))).unique ?_
    have e : (fun t : ℝ => kinkRate a b (t, -a * t, -b * t)) = fun t => 3 * t := by
      funext t
      have := h₀ 0 0 0 t
      simpa [kinkRate, kink] using this
    rw [e]; simpa using i.const_mul 3
  have s : ((1, -a, -b) : ℝ × ℝ × ℝ) = (1, 0, 0) + (-a) • (0, 1, 0) + (-b) • (0, 0, 1) := by simp
  rw [s, map_add, map_add, map_smul, map_smul, d₁, d₂, d₃] at d₄
  norm_num at d₄

/-- **A list with a single entry.** `a` is 1 for a length and -1 for a strength, and `f x y` is the
logarithm of the rate. If the scaling law holds and the exponent `n` exists, the sensitivity to the
entry exists too, and it is `a (n - m - 2)`. Total differentiability is not needed. -/
theorem singleEntry {f : ℝ → ℝ → ℝ} {a m n x y : ℝ} (ha : a = 1 ∨ a = -1)
    (h : ∀ x y u, f (x + u) (y - a * u) = f x y + (m + 2) * u)
    (hn : HasDerivAt (fun x => f x y) n x) : HasDerivAt (fun y => f x y) (a * (n - (m + 2))) y := by
  have ha' : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have e : (fun z => f x z) = fun z => f (x + a * (z - y)) y + (m + 2) * (-a * (z - y)) := by
    funext z
    have := h (x + a * (z - y)) y (-a * (z - y))
    rw [show x + a * (z - y) + -a * (z - y) = x by ring,
      show y - a * (-a * (z - y)) = z by linear_combination (z - y) * ha'] at this
    exact this
  have l : HasDerivAt (fun z : ℝ => x + a * (z - y)) a y := by
    simpa using (((hasDerivAt_id' y).sub_const y).const_mul a).const_add x
  have c : HasDerivAt (fun z => f (x + a * (z - y)) y) (n * a) y := by
    have hn' : HasDerivAt (fun x => f x y) n (x + a * (y - y)) := by simpa using hn
    exact hn'.comp y l
  rw [e]
  exact (c.fun_add
    ((((hasDerivAt_id' y).sub_const y).const_mul (-a)).const_mul (m + 2))).congr_deriv (by ring)

/-- **Spacing of particles**, `B σ^k (σ l/(G b))^p`: the sensitivity is `k + p` for the stress and
`p` for the length. -/
theorem particles {B k p M x y : ℝ} (hB : 0 < B) (hM : 0 < M) :
    HasDerivAt (fun x => log (B * exp x ^ k * (exp x * exp y / M) ^ p)) (k + p) x ∧
      HasDerivAt (fun y => log (B * exp x ^ k * (exp x * exp y / M) ^ p)) p y := by
  have e : ∀ x y, log (B * exp x ^ k * (exp x * exp y / M) ^ p)
      = log B + k * x + p * (x + y - log M) := fun x y => by
    rw [← exp_add, log_mul (by positivity) (by positivity), log_mul hB.ne' (by positivity),
      log_rpow (exp_pos _), log_exp, log_rpow (by positivity), log_div (by positivity) hM.ne',
      log_exp]
  constructor
  · simp only [e]
    exact ((((hasDerivAt_id' x).const_mul k).const_add (log B)).fun_add
      ((((hasDerivAt_id' x).add_const y).sub_const (log M)).const_mul p)).congr_deriv (by ring)
  · simp only [e]
    exact (((((hasDerivAt_id' y).const_add x).sub_const (log M)).const_mul p).const_add
      (log B + k * x)).congr_deriv (by ring)

/-- **Threshold stress.** The sensitivity of `B (σ - s)^k` to the threshold `s` is `-k s/(σ - s)`.
Together with the exponent `k σ/(σ - s)` it gives `k`. -/
theorem thresholdStrength {B k σ z : ℝ} (hB : 0 < B) (h : exp z < σ) :
    HasDerivAt (fun z => log (B * (σ - exp z) ^ k)) (-k * exp z / (σ - exp z)) z ∧
      k * σ / (σ - exp z) + -k * exp z / (σ - exp z) = k := by
  have p : 0 < σ - exp z := sub_pos.2 h
  constructor
  · have d := ((((hasDerivAt_exp z).const_sub σ).log p.ne').const_mul k).const_add (log B)
    refine (d.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [(continuous_exp.tendsto z).eventually_lt_const h] with y hy
    have q : 0 < σ - exp y := sub_pos.2 hy
    rw [log_mul hB.ne' (rpow_pos_of_pos q k).ne', log_rpow q]
  · field_simp; ring

/-- **Fixed number of sources.** `N` sources per volume have the distance `l = N^(-1/3)`. The law
`σ^4.5 N^(-1/2)` is `σ^4.5 l^1.5`, and it is cubic if `N` is proportional to the cube of the
stress. -/
theorem sources {N C σ : ℝ} (hN : 0 < N) (hC : 0 < C) (hσ : 0 < σ) :
    N ^ (-(1 / 2) : ℝ) = (N ^ (-(1 / 3) : ℝ)) ^ (3 / 2 : ℝ) ∧
      σ ^ (4.5 : ℝ) * (C * σ ^ (3 : ℝ)) ^ (-(1 / 2) : ℝ) = C ^ (-(1 / 2) : ℝ) * σ ^ (3 : ℝ) := by
  constructor
  · rw [← rpow_mul hN.le]; norm_num
  · rw [mul_rpow hC.le (by positivity), ← rpow_mul hσ.le, mul_left_comm, ← rpow_add hσ]; norm_num

/-- **Threshold for a given exponent.** The exponent `k σ/(σ - s)` has the value `n` if
`s/σ = 1 - k/n`. -/
theorem thresholdRatio {k n σ s : ℝ} (hn : n ≠ 0) (hσ : 0 < σ) (hs : s < σ) :
    k * σ / (σ - s) = n ↔ s / σ = 1 - k / n := by
  have p : σ - s ≠ 0 := (sub_pos.2 hs).ne'
  rw [div_eq_iff p, div_eq_iff hσ.ne', sub_mul, one_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq,
    ← eq_sub_iff_add_eq', div_eq_iff hn]
  constructor <;> intro h <;> linarith

/-- **Half the threshold.** In the law `(σ - s)^3` half the threshold multiplies the rate by `1/2³`
of the factor that twice the stress gives. For `s/σ = 0.7` this is 10.2, and the mean exponent from
`σ` to `2σ` is 6.3. -/
theorem thresholdHalved :
    (∀ σ s : ℝ, ((σ - s / 2) / (σ - s)) ^ 3 = ((2 * σ - s) / (σ - s)) ^ 3 / 2 ^ 3) ∧
    |((1 - 0.7 / 2) / (1 - 0.7) : ℝ) ^ 3 - 10.2| < 0.05 ∧
    |log (((2 * 1 - 0.7) / (1 - 0.7) : ℝ) ^ 3) / log 2 - 6.3| < 0.05 := by
  have l : 0 < log 2 := log_pos (by norm_num)
  refine ⟨fun σ s => by rw [← div_pow, div_div, mul_comm (σ - s) 2, ← div_div]; congr 2; ring,
    ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · have e : log (((2 * 1 - 0.7) / (1 - 0.7) : ℝ) ^ 3) = 3 * log (13 / 3) := by
      rw [show ((2 * 1 - 0.7) / (1 - 0.7) : ℝ) = 13 / 3 by norm_num, log_pow]; norm_num
    have key (x y : ℝ) (i j : ℕ) (hx : 0 < x) (h : x ^ i < y ^ j) : i * log x < j * log y := by
      rw [← log_pow, ← log_pow]; exact log_lt_log (pow_pos hx i) h
    have a := key 2 (13 / 3) 25 12 two_pos (by norm_num)
    have b := key (13 / 3) 2 43 91 (by norm_num)
      (by rw [div_pow, div_lt_iff₀ (by positivity)]; norm_num)
    push_cast at a b
    have a' : 6.25 < 3 * log (13 / 3) / log 2 := by rw [lt_div_iff₀ l]; linarith
    have b' : 3 * log (13 / 3) / log 2 < 6.35 := by rw [div_lt_iff₀ l]; linarith
    rw [e, abs_lt]; constructor <;> linarith

/-- **One obstacle, two descriptions.** `M = G b`. The strength `M/l` has the logarithm
`ln M - ln l`. If the logarithm `f` of the rate has the sensitivity `q` to this strength, it has the
sensitivity `-q` to the length. -/
theorem sameObstacle {f : ℝ → ℝ} {M q y : ℝ} (hM : 0 < M) (h : HasDerivAt f q (log (M / exp y))) :
    HasDerivAt (fun y => f (log (M / exp y))) (-q) y := by
  have e : (fun y => log (M / exp y)) = fun y => log M - y := by
    funext y; rw [log_div hM.ne' (exp_pos y).ne', log_exp]
  have d : HasDerivAt (fun y => log (M / exp y)) (-1) y := by
    rw [e]
    simpa using (hasDerivAt_id' y).const_sub (log M)
  exact (h.comp y d).congr_deriv (by ring)

/-- **Sensitivity to a ratio.** `Φ` is the logarithm of a rate as a function of the logarithms of
the ratios `σ/s_j`. If it has the sensitivity `β` to the ratio `j`, the rate has the sensitivity
`-β` to the strength `j`. -/
theorem ratio {K : Type*} [DecidableEq K] {Φ : (K → ℝ) → ℝ} {ζ : K → ℝ} {x β : ℝ} (j : K)
    (h : HasDerivAt (fun u => Φ (Function.update (fun i => x - ζ i) j u)) β (x - ζ j)) :
    HasDerivAt (fun z => Φ (fun i => x - Function.update ζ j z i)) (-β) (ζ j) := by
  have e : (fun z => Φ (fun i => x - Function.update ζ j z i))
      = (fun u => Φ (Function.update (fun i => x - ζ i) j u)) ∘ fun z => x - z := by
    funext z
    simp only [Function.comp_def]
    congr 1
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [Function.update_of_ne hi]
  rw [e]
  exact (HasDerivAt.comp (ζ j) h ((hasDerivAt_id' (ζ j)).const_sub x)).congr_deriv (by ring)

/-- **Sum rule solved for the exponent**, with the sensitivities `p` to the lengths, `q` to the
strengths and `β = -q` to the ratios. -/
theorem solved {I K : Type*} [Fintype I] [Fintype K] {n m : ℝ} {p : I → ℝ} {q β : K → ℝ}
    (h : n + ∑ j, q j - ∑ i, p i = m + 2) :
    n = m + 2 + ∑ i, p i - ∑ j, q j ∧ ((∀ j, β j = -q j) → n = m + 2 + ∑ i, p i + ∑ j, β j) := by
  refine ⟨by linarith, fun hβ => ?_⟩
  simp only [hβ, Finset.sum_neg_distrib]; linarith

/-- **Hyperbolic sine, sensitivity to the strength.** `ln (σ^k sinh(σ/s))` with `s = exp z` has the
slope `-y coth y`, `y = σ/s`. -/
theorem sinhStrength {k σ z : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun z => k * log σ + log (sinh (σ / exp z)))
      (-(σ / exp z * cosh (σ / exp z) / sinh (σ / exp z))) z := by
  have p : 0 < sinh (σ / exp z) := sinh_pos_iff.2 (by positivity)
  have e : (fun z => σ / exp z) = fun z => σ * exp (-z) := by funext z; rw [exp_neg]; rfl
  have d : HasDerivAt (fun z => σ / exp z) (-(σ / exp z)) z := by
    rw [e, show -(σ / exp z) = σ * (exp (-z) * -1) by rw [exp_neg]; ring]
    exact ((hasDerivAt_neg z).exp).const_mul σ
  exact ((d.sinh.log p.ne').const_add (k * log σ)).congr_deriv (by ring)

/-- **Process with a fixed frequency.** `f` is the logarithm of the rate. Its arguments are the
logarithms of the stress, the lengths, the strengths and the frequency. In the scaled history the
frequency is `c^(m+1)` times as high. The sum rule has the additional term `(m+1) a`. If the rate is
proportional to the frequency, `a = 1`, and the other terms have the sum 1. -/
theorem frequency {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {f : ℝ × (I → ℝ) × (K → ℝ) × ℝ → ℝ} {m x w : ℝ} {l : I → ℝ} {s : K → ℝ}
    {D : ℝ × (I → ℝ) × (K → ℝ) × ℝ →L[ℝ] ℝ}
    (a : ∀ᶠ u in 𝓝 (0 : ℝ), f (x + u, fun i => l i - u, fun j => s j + u, w + (m + 1) * u) =
      f (x, l, s, w) + (m + 2) * u)
    (hD : HasFDerivAt f D (x, l, s, w)) :
    D (1, 0, 0, 0) + ∑ j, D (0, 0, Pi.single j 1, 0) - ∑ i, D (0, Pi.single i 1, 0, 0) +
      (m + 1) * D (0, 0, 0, 1) = m + 2 ∧
    ((∃ g : ℝ × (I → ℝ) × (K → ℝ) → ℝ, ∀ x l s w, f (x, l, s, w) = g (x, l, s) + w) →
      D (0, 0, 0, 1) = 1 ∧
      D (1, 0, 0, 0) + ∑ j, D (0, 0, Pi.single j 1, 0) - ∑ i, D (0, Pi.single i 1, 0, 0) = 1) := by
  have along {p : ℝ → ℝ × (I → ℝ) × (K → ℝ) × ℝ} {v} (h0 : p 0 = (x, l, s, w))
      (hp : HasDerivAt p v 0) : HasDerivAt (fun t => f (p t)) (D v) 0 :=
    (show HasFDerivAt f D (p 0) by rw [h0]; exact hD).comp_hasDerivAt 0 hp
  have i := hasDerivAt_id' (0 : ℝ)
  have h₁ : HasDerivAt (fun u : ℝ => ((x + u, fun i => l i - u, fun j => s j + u, w + (m + 1) * u) :
      ℝ × (I → ℝ) × (K → ℝ) × ℝ)) (1, fun _ => -1, fun _ => 1, m + 1) 0 := by
    refine (i.const_add x).prodMk
      ((hasDerivAt_pi.2 fun j => ?_).prodMk ((hasDerivAt_pi.2 fun j => i.const_add _).prodMk ?_))
    · simpa using i.const_sub (l j)
    · simpa using (i.const_mul (m + 1)).const_add w
  have h₂ : HasDerivAt (fun u : ℝ => f (x, l, s, w) + (m + 2) * u) (m + 2) 0 := by
    simpa using (i.const_mul (m + 2)).const_add (f (x, l, s, w))
  have e := (along (by simp) h₁).unique (h₂.congr_of_eventuallyEq a)
  have v : ((1, fun _ => -1, fun _ => 1, m + 1) : ℝ × (I → ℝ) × (K → ℝ) × ℝ) = (1, 0, 0, 0)
      + ∑ j, ((0, 0, Pi.single j 1, 0) : ℝ × (I → ℝ) × (K → ℝ) × ℝ)
      - ∑ i, ((0, Pi.single i 1, 0, 0) : ℝ × (I → ℝ) × (K → ℝ) × ℝ) + (m + 1) • (0, 0, 0, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [Prod.fst_sum]
    · funext j; simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · funext j; simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  have r : D (1, 0, 0, 0) + ∑ j, D (0, 0, Pi.single j 1, 0) - ∑ i, D (0, Pi.single i 1, 0, 0) +
      (m + 1) * D (0, 0, 0, 1) = m + 2 := by
    rw [← e, v, map_add, map_sub, map_add, map_sum, map_sum, map_smul, smul_eq_mul]
  refine ⟨r, fun ⟨g, hg⟩ => ?_⟩
  have one : D (0, 0, 0, 1) = 1 := by
    have h : HasDerivAt (fun u : ℝ => ((x, l, s, w + u) : ℝ × (I → ℝ) × (K → ℝ) × ℝ))
        (0, 0, 0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (i.const_add w)))
    refine (along (by simp) h).unique ?_
    simp only [hg, ← add_assoc]
    exact i.const_add _
  exact ⟨one, by rw [one] at r; linarith⟩

end StressExponentNotes
