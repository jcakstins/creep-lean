module

public import Mathlib

/-!
# Energy and strain at the tip of a growing crack

The energy flux through a small circle, the size of a fracture zone that it supplies, the creep
strain that reaches the tip, and the limit of the flux.
-/

open Set Real Filter
open scoped Topology

@[expose] public noncomputable section

namespace OpenNotes

/-! ## Fracture zone in the field of a growing crack -/

/-- **Flux by scaling.** In the field of a growing crack the stress at the distance `r` is
`(v/(A E r))^(1/(n-1))` times a number, and the energy flux through the circle is a number `β` times
`σ² r/E`. The flux is then proportional to `r^((n-3)/(n-1))`. -/
theorem fluxScaling {β v A E r n : ℝ} (hA : 0 < A) (hE : 0 < E) (hv : 0 < v) (hr : 0 < r)
    (hn : 1 < n) :
    β * ((v / (A * E * r)) ^ (1 / (n - 1))) ^ 2 * r / E
      = β / E * (v / (A * E)) ^ (2 / (n - 1)) * r ^ ((n - 3) / (n - 1)) := by
  have n1 : n - 1 ≠ 0 := by linarith
  have h : ((v / (A * E * r)) ^ (1 / (n - 1))) ^ 2 =
      (v / (A * E)) ^ (2 / (n - 1)) * r ^ (-(2 / (n - 1))) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity),
      show v / (A * E * r) = v / (A * E) * r⁻¹ by field_simp,
      mul_rpow (by positivity) (by positivity), inv_rpow hr.le, ← rpow_neg hr.le]
    norm_num
    congr 2 <;> ring
  have h' : r ^ (-(2 / (n - 1))) * r = r ^ ((n - 3) / (n - 1)) := by
    rw [← rpow_add_one hr.ne']; congr 1; field_simp; ring
  rw [h, ← h']; ring

/-- **Smallest fracture zone.** A flux that follows `r^((n-3)/(n-1))` supplies the energy `Γ` at the
radius `r₀` exactly if `r₀` is `r₁ (Γ/Φ₁)^((n-1)/(n-3))`, where `Φ₁` is the flux at `r₁`. -/
theorem smallestZone {Φ₁ Γ r₀ r₁ n : ℝ} (hΦ : 0 < Φ₁) (hΓ : 0 < Γ) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (hn : 3 < n) :
    Φ₁ * (r₀ / r₁) ^ ((n - 3) / (n - 1)) = Γ ↔ r₀ = r₁ * (Γ / Φ₁) ^ ((n - 1) / (n - 3)) := by
  have a : n - 1 ≠ 0 := by linarith
  have b : n - 3 ≠ 0 := by linarith
  have c : (n - 3) / (n - 1) * ((n - 1) / (n - 3)) = 1 := by field_simp
  have c' : (n - 1) / (n - 3) * ((n - 3) / (n - 1)) = 1 := by field_simp
  constructor
  · intro h
    have : Γ / Φ₁ = (r₀ / r₁) ^ ((n - 3) / (n - 1)) := by rw [← h]; field_simp
    rw [this, ← rpow_mul (by positivity), c, rpow_one]; field_simp
  · intro h
    have : r₀ / r₁ = (Γ / Φ₁) ^ ((n - 1) / (n - 3)) := by rw [h]; field_simp
    rw [this, ← rpow_mul (by positivity), c', rpow_one]; field_simp

/-- **One speed.** If a zone of fixed size `r₀` inside this field needs the fixed energy `Γ`, the
speed is determined. The load does not occur in the result. -/
theorem oneSpeed {β v A E r₀ n Γ : ℝ} (hβ : 0 < β) (hA : 0 < A) (hE : 0 < E) (hv : 0 < v)
    (hr : 0 < r₀) (hn : 1 < n)
    (hΓ : β / E * (v / (A * E)) ^ (2 / (n - 1)) * r₀ ^ ((n - 3) / (n - 1)) = Γ) :
    v = A * E * (Γ * E / β) ^ ((n - 1) / 2) * r₀ ^ (-((n - 3) / 2)) := by
  have n1 : n - 1 ≠ 0 := by linarith
  have e : Γ * E / β = (v / (A * E)) ^ (2 / (n - 1)) * r₀ ^ ((n - 3) / (n - 1)) := by
    rw [← hΓ]
    field_simp
  rw [e, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity), ← rpow_mul hr.le,
    show 2 / (n - 1) * ((n - 1) / 2) = 1 by field_simp,
    show (n - 3) / (n - 1) * ((n - 1) / 2) = (n - 3) / 2 by field_simp, rpow_one, rpow_neg hr.le]
  have : r₀ ^ ((n - 3) / 2) ≠ 0 := by positivity
  field_simp

/-- **Creep rate in the field of a growing crack.** For the stress `[v/(A E r)]^(1/(n-1))` the creep
rate `A σ^n` varies as `r^(-n/(n-1))`, with a factor that contains the speed and not the load. -/
theorem growingRate {v A E r n : ℝ} (hA : 0 < A) (hE : 0 < E) (hv : 0 < v) (hr : 0 < r) :
    A * ((v / (A * E * r)) ^ (1 / (n - 1))) ^ n
      = A * (v / (A * E)) ^ (n / (n - 1)) * r ^ (-(n / (n - 1))) := by
  rw [← rpow_mul (by positivity), show 1 / (n - 1) * n = n / (n - 1) by ring,
    show v / (A * E * r) = v / (A * E) / r by field_simp, div_rpow (by positivity) hr.le,
    rpow_neg hr.le]
  ring

/-- **Creep strain that the field of a stationary crack would leave at a growing tip.** A material
point comes closer to the tip at the speed `v`, and the creep rate at the distance `s` is
`k s^(-n/(n+1))`. Between the distances `L` and `r` the creep strain grows by
`(n+1) k/v (L^(1/(n+1)) - r^(1/(n+1)))`, which stays finite for `r → 0`. -/
theorem stationaryStrain {k v n r L : ℝ} (hn : 0 < n) :
    ∫ s in r..L, k * s ^ (-(n / (n + 1))) / v
      = (n + 1) * k / v * (L ^ (1 / (n + 1)) - r ^ (1 / (n + 1))) := by
  have h : -(n / (n + 1)) + 1 = 1 / (n + 1) := by field_simp; ring
  have h0 : -1 < -(n / (n + 1)) := by
    have : 0 < 1 / (n + 1) := by positivity
    linarith
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl h0), h]
  field_simp

/-- **Opening of a strip far ahead of the tip.** The stress falls as `x^(-1/(n+1))` and the strip
opens at a rate proportional to the power `N` of the stress. The opening collected from all
distances beyond `X` is finite only for `N > n + 1`. -/
theorem stripOpening {n N X : ℝ} (hn : 0 < n) (hX : 0 < X) :
    MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(N / (n + 1)))) (Ioi X) ↔ n + 1 < N := by
  rw [integrableOn_Ioi_rpow_iff hX, neg_lt_neg_iff, one_lt_div (by positivity)]

/-! ## Adaptation in the zone at the tip -/

/-- **Adaptation that is needed.** In the zone where elastic and creep strain rates are of the same
size the group is `ω h σ/E` (`CrackTipExponentNotes.groupElastic`). It exceeds ten times the
difference `d` of the exponents exactly if `h` exceeds `10 d E/(ω σ)`. -/
theorem adaptedZone {ω h σ E d : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hE : 0 < E) :
    10 * d < ω * h * σ / E ↔ 10 * d * E / (ω * σ) < h := by
  rw [lt_div_iff₀ hE, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-! ## Energy flux at the tip -/

/-- **Limit of the flux at the tip.** The flux `Φ` does not increase towards the tip, and two of its
values differ by at most `M`, the whole dissipation in the disc per area of new crack. Then the flux
has a limit. -/
theorem fluxLimit {Φ : ℝ → ℝ} {R M : ℝ} (hR : 0 < R) (mono : MonotoneOn Φ (Ioo 0 R))
    (finite : ∀ r₁ ∈ Ioo 0 R, ∀ r₂ ∈ Ioo 0 R, Φ r₂ - Φ r₁ ≤ M) : ∃ L, Tendsto Φ (𝓝[>] 0) (𝓝 L) := by
  have h : BddBelow (Φ '' Ioo 0 R) := by
    refine ⟨Φ (R / 2) - M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    linarith [finite r hr (R / 2) ⟨by linarith, by linarith⟩]
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hR) h⟩

end OpenNotes
