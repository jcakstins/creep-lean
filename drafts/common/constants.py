"""Constants that several programs of the drafts use, and the shear modulus of steels."""

GAS = 8.314462618e-3  # kJ/(mol K)
KELVIN = 273.15  # 0 °C in K
# Frost and Ashby, Deformation-Mechanism Maps, Table 8.1: shear modulus at 300 K in MPa, and its
# slope times 1810 K over itself (footnote * of the table). "ferrite" is a 1 % Cr-Mo-V steel
MODULUS = {"austenite": (8.1e4, -0.85), "ferrite": (8.1e4, -1.09)}


def modulus(kelvin, steel="austenite"):
    """Shear modulus in MPa."""
    start, slope = MODULUS[steel]
    return start * (1 + slope * (kelvin - 300) / 1810)


def theta_modulus(kelvin, steel="austenite"):
    """How fast the modulus falls with the temperature, -R T² d ln G/dT in kJ/mol."""
    start, slope = MODULUS[steel]
    return -GAS * kelvin**2 * start * slope / 1810 / modulus(kelvin, steel)
