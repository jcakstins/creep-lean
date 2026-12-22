module

public import Part2

/-!
# Multiaxial ductility

Spindler's factor from uniaxial to multiaxial ductility. The von Mises stress of three principal
stresses is that of Part I (`Part1.vonMises`). The round bar (`RoundBar.lean`) and the cylinder of
Part IV use both.
-/

@[expose] public section

namespace Part3

/-- Spindler's multiaxial creep ductility over the uniaxial ductility, for largest principal
stress `σ₁`, mean stress `σm` and von Mises stress `σe`. It is one in uniaxial tension. -/
noncomputable def spindler (p q σ₁ σm σe : ℝ) : ℝ :=
  Real.exp (p * (1 - σ₁ / σe) + q * (1 / 2 - 3 * σm / (2 * σe)))

end Part3
