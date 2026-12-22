module

public import Part2

/-!
# Multiaxial stress and ductility

The von Mises stress of three principal stresses, and Spindler's factor from uniaxial to
multiaxial ductility. The round bar (`RoundBar.lean`) and the cylinder of Part IV use them.
-/

@[expose] public section

namespace Part3

/-- The von Mises stress of three principal stresses. -/
noncomputable def vonMises (σ₁ σ₂ σ₃ : ℝ) : ℝ :=
  Real.sqrt (((σ₁ - σ₂) ^ 2 + (σ₂ - σ₃) ^ 2 + (σ₃ - σ₁) ^ 2) / 2)

/-- Spindler's multiaxial creep ductility over the uniaxial ductility, for largest principal
stress `σ₁`, mean stress `σm` and von Mises stress `σe`. It is one in uniaxial tension. -/
noncomputable def spindler (p q σ₁ σm σe : ℝ) : ℝ :=
  Real.exp (p * (1 - σ₁ / σe) + q * (1 / 2 - 3 * σm / (2 * σe)))

end Part3
