# Comparison with tests: the plan

Written and committed before the comparisons marked *new* were calculated. Those marked *seen* use
numbers that were known when the plan was written, so they are illustrations and not blind tests.

## Data

All tests are on casts of Type 304 steel at 593 °C.

| Name | What | Source |
|---|---|---|
| bars | 83 creep rupture tests of 20 casts at 207 and 241 MPa, as received and reannealed | Sikka, McCoy, Booker and Brinkman 1975, in the data set 10.24435/materialscloud:99-xr (CC BY 4.0) |
| mean laws | rupture life and minimum creep rate against stress, and two factors for each of 19 casts | ORNL-5604, Table 8 |
| long bars | minimum creep rates of five of the casts at 35 to 117 MPa, up to 117,000 h | ORNL/TM-9896, Table 8 |
| tubes | 11 pressurised tubes of the cast 9T2796, with and without an axial force | OSTI 5587717, Table 3.2 |
| holds | strain cycles of five of the casts with a hold at the highest strain | ANL-78-59, Tables III and IV; ANL-76-95 |

**The reference metal** is given by the two mean laws. The *life ratio* `k` of a test is its life over
the mean life at its stress. The *ductility ratio* `y` is its life times its minimum creep rate, over
the same product of the means.

## Model

1. A cast has one `k` and one `y` at every stress.
2. The casts are exchangeable: the next cast is one more draw from where the tested casts came from.
3. Damage is creep strain over ductility and does not affect creep.

## Comparisons, and what counts as agreement

**V1, one strength for each cast** (*seen*). The scatter of the life over that of the creep rate,
between the casts, against the ratio of the two exponents of stress.

**V2, the same ratios at two stresses** (*new*). For each cast and condition with tests at 207 and
241 MPa: the difference of `ln k`, and of `ln y`. The scatter of repeated tests, on the same cast in the
same condition at the same stress, says how large it may be. Agreement: the F ratio is below its 95 %
point, for both.

**V3, the untested cast** (*new*). Each cast in turn is the untested one. Its scatter factor, from its
test at 207 MPa, is compared with the factors of the other casts at 241 MPa. Different tests serve for the
two, since with the same tests the count is fixed by arithmetic. Agreement: for each rank `j` the number
of casts above the `(j+1)`-th highest factor is no more than the 95 % point of a binomial count with the
chance that the theorem allows. Each condition is a comparison of its own. Where a cast has two tests in
one place, the first in the file is taken.

**V4, tubes** (*seen in part*: some lives were compared with the mean law by hand). The time to rupture
under the von Mises stress at the mean diameter, over the mean life. Agreement: no tube has a higher
factor than the highest of the other casts' bars. The tubes are another product of the cast 9T2796, so
disagreement would say that the product counts as well as the cast.

**V5, holds at constant strain** (*lives seen, nothing calculated*). The creep damage of a cycle is taken
as `1/N - 1/N0`, where `N0` is the life in cycles without a hold. For two casts the ratio of the damage
should lie between the inverse ratios of the lives and of the ductilities. Agreement: it does so within
the scatter of repeated tests, at 95 %, for each of the four casts against 9T2796 and for both holds.

**V6, long tests** (*rates seen, nothing calculated*). The creep rate of a cast over that of 9T2796, at 69
to 117 MPa, against the same ratio at 207 and 241 MPa. Agreement as in V2.

A comparison that fails is reported with the others, and the text says which assumption it speaks against.

## Calculations that cannot fail if the theorems hold

These check the programs and show sizes. They say nothing about steel.

- Materials run one by one through a tube wall and a plate with a hole, against the scaling of one
  analysis.
- The pairs `(k, y)` of the bars carried through component points: scatter of the damage with the real
  pairs, with shuffled pairs, and the limits.
- 100,000 drawn casts: the share that fails against the bound from the two limits of strength.
- One component in CalculiX.
