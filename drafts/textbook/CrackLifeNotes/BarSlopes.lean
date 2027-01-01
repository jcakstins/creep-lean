module

public import CrackLife.Bar
public import CrackLifeNotes.Steps

/-!
# Slopes of the bound in `bar_life`

`bar_life` uses the slopes of `barPower` against the grown area. They rise by themselves, and the
sum over the steps tends to an integral with a closed form.

* `barPower_eq`, `slope`, `slope_deriv`, `slope_integral`: the bound and its derivative.
* `slopes_rise`: the slopes of equal or unequal steps do not fall.
* `slope_closed`, `bar_limit`, `bar_sums`: the limit of many steps.
* `margin`: a factor on the constant `A` of the creep law.
* `slope_root`: a bound of a power for the numbers of the text.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-! ## The bound and its derivative -/

section Slopes
variable {H P A n : ℝ}

/-- The bound as a power of the uncracked area. -/
theorem barPower_eq (hP : 0 < P) {a : ℝ} (ha : 0 < a) :
    barPower H P A n a = 2 * H * A * P ^ (n + 1) / (n + 1) * a ^ (-n) := by
  unfold barPower
  rw [Real.div_rpow hP.le ha.le, Real.rpow_add ha, Real.rpow_one, Real.rpow_neg ha.le]
  field_simp

/-- The crack tip parameter that belongs to the bound: the derivative of `barPower` with respect to
the grown area, for the area `B - x`. It has this sense for `x < B` only. -/
def slope (H P A n B x : ℝ) : ℝ := n / (n + 1) * (2 * H * A * P ^ (n + 1)) * (B - x) ^ (-(n + 1))

/-- `slope` is the derivative of the bound with respect to the grown area `x < B`. -/
theorem slope_deriv (hn : 0 < n) (hP : 0 < P) {B x : ℝ} (hx : x < B) :
    HasDerivAt (fun x => barPower H P A n (B - x)) (slope H P A n B x) x := by
  have hb : 0 < B - x := by linarith
  have h1 : HasDerivAt (fun x => B - x) (-1) x := (hasDerivAt_id' x).const_sub B
  have h2 := (h1.rpow_const (p := -n) (Or.inl hb.ne')).const_mul (2 * H * A * P ^ (n + 1) / (n + 1))
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds hx] with y hy
    rw [barPower_eq hP (by linarith)]
  · rw [slope, show -(n + 1) = -n - 1 by ring]
    field_simp

theorem slope_pos (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A) {B x : ℝ} (hx : x < B) :
    0 < slope H P A n B x := by
  have : 0 < B - x := by linarith
  unfold slope
  positivity

/-- `slope` rises with the grown area. -/
theorem slope_mono (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A) {B x y : ℝ} (hxy : x ≤ y)
    (hy : y < B) : slope H P A n B x ≤ slope H P A n B y := by
  unfold slope
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

theorem slope_cont {B b : ℝ} (hb : b < B) : ContinuousOn (slope H P A n B) (Icc 0 b) := by
  unfold slope
  refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ?_)
  exact (sub_pos.2 (hx.2.trans_lt hb)).ne'

theorem slope_int {B x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y < B) :
    IntervalIntegrable (slope H P A n B) volume x y := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hxy]
  exact (slope_cont hy).mono (Icc_subset_Icc_left h0)

/-- The integral of `slope` is the rise of the bound. -/
theorem slope_integral (hn : 0 < n) (hP : 0 < P) {B x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y < B) :
    ∫ z in x..y, slope H P A n B z = barPower H P A n (B - y) - barPower H P A n (B - x) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => barPower H P A n (B - x))
    (fun z hz => ?_) (slope_int h0 hxy hy)
  rw [uIcc_of_le hxy] at hz
  exact slope_deriv hn hP (hz.2.trans_lt hy)

/-- **The slopes of the bound rise by themselves.** For three grown areas `x < y < z` the slope
between `y` and `z` is not lower than that between `x` and `y`. `B` is the area `F - F_c`. -/
theorem slopes_rise (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A) {B x y z : ℝ} (h0 : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) (hz : z < B) :
    0 < (barPower H P A n (B - y) - barPower H P A n (B - x)) / (y - x) ∧
    (barPower H P A n (B - y) - barPower H P A n (B - x)) / (y - x)
      ≤ (barPower H P A n (B - z) - barPower H P A n (B - y)) / (z - y) := by
  have hy0 : 0 ≤ y := by linarith
  have hy : y < B := hyz.trans hz
  have ix := slope_int (H := H) (P := P) (A := A) (n := n) h0 hxy.le hy
  rw [← slope_integral hn hP h0 hxy.le hy, ← slope_integral hn hP hy0 hyz.le hz]
  have up := intervalIntegral.integral_mono_on hxy.le ix
    (intervalIntegrable_const (c := slope H P A n B y))
    fun t ht => slope_mono hn hP hH hA ht.2 hy
  have lo := intervalIntegral.integral_mono_on hyz.le
    (intervalIntegrable_const (c := slope H P A n B y)) (slope_int hy0 hyz.le hz)
    fun t ht => slope_mono hn hP hH hA ht.1 (ht.2.trans_lt hz)
  rw [intervalIntegral.integral_const, smul_eq_mul] at up lo
  have d1 : 0 < y - x := by linarith
  have d2 : 0 < z - y := by linarith
  have a := (div_le_iff₀ d1).2 (up.trans_eq (mul_comm _ _))
  have b := (le_div_iff₀ d2).2 ((mul_comm _ _).trans_le lo)
  refine ⟨div_pos ?_ d1, a.trans b⟩
  exact intervalIntegral.intervalIntegral_pos_of_pos_on ix
    (fun t ht => slope_pos hn hP hH hA (ht.2.trans hy)) hxy

/-! ## The limit of many steps -/

/-- **Closed form of the integral** of `slope^(-q)` over the grown area `a < B`. -/
theorem slope_closed {q a B : ℝ} (hq : 0 < q) (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A)
    (a0 : 0 < a) (hB : a < B) :
    ∫ x in (0 : ℝ)..a, slope H P A n B x ^ (-q) = (n / (n + 1) * (2 * H * A * P ^ (n + 1))) ^ (-q)
      * ((B ^ ((n + 1) * q + 1) - (B - a) ^ ((n + 1) * q + 1)) / ((n + 1) * q + 1)) := by
  set κ := n / (n + 1) * (2 * H * A * P ^ (n + 1)) with hκ
  have κ0 : 0 < κ := by positivity
  set m := (n + 1) * q + 1 with hm
  have m1 : 0 < m := by positivity
  have pos : ∀ x ∈ Icc 0 a, 0 < slope H P A n B x := fun x hx =>
    slope_pos hn hP hH hA (hx.2.trans_lt hB)
  have d : ∀ x ∈ uIcc 0 a, HasDerivAt (fun x => κ ^ (-q) * (-(B - x) ^ m / m))
      (slope H P A n B x ^ (-q)) x := by
    intro x hx
    rw [uIcc_of_le a0.le] at hx
    have hb : 0 < B - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun x => B - x) (-1) x := (hasDerivAt_id' x).const_sub B
    have h2 := (((h1.rpow_const (p := m) (Or.inl hb.ne')).neg).div_const m).const_mul (κ ^ (-q))
    refine h2.congr_deriv ?_
    rw [slope, ← hκ, Real.mul_rpow κ0.le (by positivity), ← Real.rpow_mul hb.le,
      show -(n + 1) * -q = m - 1 by
        rw [hm]
        ring]
    field_simp
  have cont : ContinuousOn (fun x => slope H P A n B x ^ (-q)) (uIcc 0 a) := by
    rw [uIcc_of_le a0.le]
    exact (slope_cont hB).rpow_const fun x hx => Or.inl (pos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d cont.intervalIntegrable, sub_zero]
  ring

/-- All steps `i < k` of the width `a / k` end at `a` or before. -/
theorem step_le {a : ℝ} (ha : 0 ≤ a) {i k : ℕ} (hi : i < k) : ((i + 1 : ℕ) : ℝ) * (a / k) ≤ a := by
  have h : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi
  have k0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  calc ((i + 1 : ℕ) : ℝ) * (a / k) ≤ k * (a / k) := by gcongr
    _ = a := by field_simp

/-- With equal steps the slope of the bound in step `i` is the mean value of `slope` there. -/
theorem slope_mean (hn : 0 < n) (hP : 0 < P) {a B : ℝ} (a0 : 0 < a) (hB : a < B) {i k : ℕ}
    (hi : i < k) :
    (barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k))) / (a / k)
        * ((i + 1 : ℕ) * (a / k) - i * (a / k))
      = ∫ x in i * (a / k)..(i + 1 : ℕ) * (a / k), slope H P A n B x := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have w0 : 0 < a / k := by positivity
  rw [slope_integral hn hP (by positivity) (by push_cast; linarith)
    ((step_le a0.le hi).trans_lt hB), step_width, div_mul_cancel₀ _ w0.ne']

/-- **Limit of many steps.** `M` is `D S T`. If the sum of `bar_life` with `F_c = 0` is at most `M`
for every number of equal steps up to the grown area `a < B`, then the integral over the grown area
is at most `M` too, and it is equal to the closed form on the left. -/
theorem bar_limit {q a B M : ℝ} (hq : 0 < q) (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A)
    (a0 : 0 < a) (hB : a < B)
    (sums : ∀ k : ℕ, 0 < k → ∑ i ∈ Finset.range k, a / k *
      ((barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k)))
        / (a / k)) ^ (-q) ≤ M) :
    (n / (n + 1) * (2 * H * A * P ^ (n + 1))) ^ (-q)
      * ((B ^ ((n + 1) * q + 1) - (B - a) ^ ((n + 1) * q + 1)) / ((n + 1) * q + 1)) ≤ M := by
  have mono : MonotoneOn (slope H P A n B) (Icc 0 a) := fun x _ y hy h =>
    slope_mono hn hP hH hA h (hy.2.trans_lt hB)
  rw [← slope_closed hq hn hP hH hA a0 hB]
  -- the sum differs from the integral by less than any number
  set R := slope H P A n B 0 ^ (-q) - slope H P A n B a ^ (-q) with hR
  have err : ∀ k : ℕ, 0 < k → ∫ x in (0 : ℝ)..a, slope H P A n B x ^ (-q) ≤ M + a * R / k := by
    intro k hk
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have w0 : 0 < a / k := by positivity
    have h := partition_error hq (slope_cont (H := H) (P := P) (A := A) (n := n) hB) mono k
      (fun i => i * (a / k))
      (fun i => (barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k)))
        / (a / k))
      (by simp) (fun i j h => mul_lt_mul_of_pos_right (by exact_mod_cast h) w0) (by field_simp)
      (slope_pos hn hP hH hA (a0.trans hB)) (fun i _ => (step_width i _).le)
      (fun i hi => slope_mean hn hP a0 hB hi)
    simp only [step_width, ← hR] at h
    have h2 := (abs_le.1 h).1
    have := sums k hk
    rw [mul_div_right_comm]
    linarith
  have lim : Filter.Tendsto (fun k : ℕ => M + a * R / k) Filter.atTop (nhds (M + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).const_add M
  rw [add_zero] at lim
  exact ge_of_tendsto lim (Filter.eventually_atTop.2 ⟨1, fun k hk => err k hk⟩)

/-- No number of steps gives more than the closed form. So the conditions of `bar_limit` can be met,
and the closed form is the least upper bound of the sums. -/
theorem bar_sums {q a B : ℝ} (hq : 0 < q) (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A)
    (a0 : 0 < a) (hB : a < B) (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ Finset.range k, a / k *
      ((barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k)))
        / (a / k)) ^ (-q)
    ≤ (n / (n + 1) * (2 * H * A * P ^ (n + 1))) ^ (-q)
      * ((B ^ ((n + 1) * q + 1) - (B - a) ^ ((n + 1) * q + 1)) / ((n + 1) * q + 1)) := by
  rw [← slope_closed hq hn hP hH hA a0 hB]
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have w0 : 0 < a / k := by positivity
  have h := sum_le_integral hq (slope_cont (H := H) (P := P) (A := A) (n := n) hB)
    (fun x hx => slope_pos hn hP hH hA (hx.2.trans_lt hB)) k (fun i => i * (a / k))
    (fun i => (barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k)))
      / (a / k))
    (by simp) (fun i j h => mul_lt_mul_of_pos_right (by exact_mod_cast h) w0) (by field_simp)
    (fun i hi => slope_mean hn hP a0 hB hi)
  simpa only [step_width] using h

end Slopes

/-! ## Factors and powers -/

/-- **A factor `r` on the constant `A`** of the creep law is a factor on the bounds of the creep
power and so on all slopes, and a factor `r^(-q)` on the guaranteed time. -/
theorem margin {r q P H A n c : ℝ} (hr : 0 < r) (k : ℕ) (δ p : ℕ → ℝ) (hp : ∀ i < k, 0 ≤ p i) :
    barPower H P (r * A) n c = r * barPower H P A n c ∧
      ∑ i ∈ Finset.range k, δ i * (r * p i) ^ (-q)
        = r ^ (-q) * ∑ i ∈ Finset.range k, δ i * p i ^ (-q) :=
  ⟨barPower_scale r c, sum_scale hr k δ p hp⟩

/-- A lower bound of `p^(-0.85)`. -/
theorem slope_root {p u s : ℝ} (hp : 0 < p) (hu : p ≤ u) (hs : 0 < s) (h : s ^ 20 * u ^ 17 ≤ 1) :
    s ≤ p ^ (-(0.85 : ℝ)) := by
  have a := root_le (x := p) (r := s⁻¹) hp.le (by positivity) 17 20 (by norm_num) (by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 17) (by positivity)).trans h)
  rw [Real.rpow_neg hp.le]
  refine (le_inv_comm₀ hs (by positivity)).2 (le_trans (le_of_eq ?_) a)
  norm_num

end CrackLifeNotes
