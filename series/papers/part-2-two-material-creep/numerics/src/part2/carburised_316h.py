"""An earlier set of values for Type 316H steel with a carburised surface layer at 550 °C,
and where each one comes from. The paper's study does not rest on them: it uses the published
tests of `precarburised_tests`, and takes from here only the earlier creep-rate ratio of the
layer, for comparison. The solver's tests use them as a convenient pair of materials.

Every value is taken from J. Cakstins, "Effect of a pressurised CO2 environment on deformation
and failure behaviour of Type 316H steel under creep conditions", PhD thesis, University of
Manchester, 2020 (cited below as "the thesis"). The thesis attributes the layer values to an
EDF Energy report by M. Chevalier (E/REP/BBGB/0202/GEN/16, 2018), which is not public and was
not consulted. They are averages over a layer treated as one uniform material, good for
showing the size of an effect. They are not assessment data.
"""

from __future__ import annotations

from part1 import CreepLaw, Ductility, Material

from .two_bar import RambergOsgood

_PER_SECOND = 3600.0  # multiply a rate per second by this to get a rate per hour

# Norton creep of the bulk: rate = 8.876e-35 * stress^10.18 (thesis Eq. 5.1; the listing in
# its Appendix A.2 multiplies the coefficient by 3600 to work in hours, so it is per second).
CREEP_EXPONENT = 10.18
BULK_CREEP_COEFFICIENT = 8.876e-35 * _PER_SECOND

# The layer creeps more slowly by this factor at a given stress, with the same exponent
# (thesis Eq. 2.33). The thesis varies it from 17.9 to 30.8 in its parametric study (Table 4.9).
CREEP_RATE_REDUCTION = 22.0
CREEP_RATE_REDUCTION_RANGE = (17.9, 30.8)

# Young's moduli in MPa: bulk (thesis Eq. 4.8), layer (thesis Section 2.2.4, with the range of
# its Table 4.9).
BULK_MODULUS = 157e3
LAYER_MODULUS = 205e3
LAYER_MODULUS_RANGE = (176e3, 239e3)
MODULUS_RATIO = LAYER_MODULUS / BULK_MODULUS

# Creep ductility: about 1 % in the layer, with 0.75 % advised for assessments, a factor of
# about 3.5 below the bulk (thesis Sections 2.2.4 and 3.5). Taken as constants here.
LAYER_DUCTILITY = 0.0075
DUCTILITY_REDUCTION = 3.5
BULK_DUCTILITY = LAYER_DUCTILITY * DUCTILITY_REDUCTION

# Monotonic tensile curves, strain = stress/E + (stress/strength)^exponent: bulk up to 270 MPa
# (thesis Eq. 4.8) and layer (thesis Eq. 2.32, a 0.2 % proof stress of 400 MPa).
BULK_TENSILE = RambergOsgood(BULK_MODULUS, 374.3, 8.7873)
LAYER_TENSILE = RambergOsgood(LAYER_MODULUS, 1304.0, 1.0 / 0.19)

# The pre-carburised hollow creep specimen of the thesis, Section 2.2.4: 6 mm bore, 7 mm outer
# diameter, a 0.25 mm layer on each surface (57 % of the section), tested at 260 MPa. Its
# minimum creep rate was 6.4 times lower than that of uncarburised material.
SPECIMEN_LAYER_SHARE = 0.57
SPECIMEN_STRESS = 260.0
SPECIMEN_RATE_REDUCTION = 6.4

# Share of the section of a 7 mm solid specimen that the same report takes as its layer: 0.25 mm
# deep, to where the hardness is 10 % above the bulk.
SOLID_SPECIMEN_LAYER_SHARE = 0.14

# Vickers hardness reported for carburised layers about 0.25 mm deep: bulk and near the oxide
# (thesis Section 2.2.3, from the same report). The depth of such a layer is defined
# (Section 2.2.4) as where the hardness is 10 % above the bulk. These are not measurements on
# the specimen above.
LAYER_HARDNESS_HV = (180.0, 450.0)
LAYER_DEPTH_HARDNESS_THRESHOLD = 1.1


def bulk(creep_factor: float = 1.0) -> Material:
    """The uncarburised steel. `creep_factor` multiplies every creep rate."""
    creep = CreepLaw.norton(BULK_CREEP_COEFFICIENT * creep_factor, CREEP_EXPONENT)
    return Material(BULK_MODULUS, creep, Ductility.constant(BULK_DUCTILITY))


def layer(
    *, modulus: float = LAYER_MODULUS, creep_rate_reduction: float = CREEP_RATE_REDUCTION
) -> Material:
    """The carburised layer as one uniform material."""
    creep = CreepLaw.norton(BULK_CREEP_COEFFICIENT / creep_rate_reduction, CREEP_EXPONENT)
    return Material(modulus, creep, Ductility.constant(LAYER_DUCTILITY))
