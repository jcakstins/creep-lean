# Dependence of the creep exponent on composition, heat treatment, grain size and strength: plan

This plan was written and committed before any exponent of the data was computed. Only the number of
tests, stresses, temperatures and heats was known.

## Quantities

- **Creep-rate exponent** n = ∂ ln R / ∂ ln σ, with the minimum creep rate R, at constant temperature.
- **Life exponent** n_t = − ∂ ln t_r / ∂ ln σ, with the time to rupture t_r, at constant temperature.
- **Strength factor** s_h of heat h: the factor by which the stress is divided before it enters the
  creep equation of the steel. It has no dimension and is defined relative to the mean of the heats.
- **Time factor** K_h of heat h: the factor by which the creep rate at a given stress is multiplied.

## Statements to be proved

Let R_h(σ) be the minimum creep rate of heat h at one temperature, positive, differentiable and
strictly increasing in σ.

1. **Factor on time.** R_h(σ) = K_h F(σ) with one function F for all heats if and only if all heats
   have the same exponent at equal stress.
2. **Factor on strength.** R_h(σ) = F(σ/s_h) with one function F for all heats if and only if the
   exponent is one function of the creep rate for all heats, that is, all heats have the same exponent
   at equal creep rate. (Condition for the second direction: the exponent is positive and continuous
   as a function of the rate, and the ranges of creep rate overlap.)
3. **Both at once** only if the exponent does not depend on stress: then the two factors cannot be
   told apart.

The same holds for the life with 1/t_r in the place of R.

Consequence for the evaluation: the exponent of two heats at equal stress can differ although the
heats differ in nothing but their strength. A regression of exponents at equal stress on composition
then finds effects of composition on strength and takes them for effects on the exponent. The two are
separated by comparing heats at equal life or equal creep rate.

## Model

For test i of heat h at temperature T, with x = ln σ and z = 1/T − 1/T_0:

ln t_i = P(u, z) + k_h + q_h z + error,  u = (1 + d_h)(x − m_h)

P is one polynomial for all heats of a group. m_h is the logarithm of the strength factor, k_h that of
the time factor, q_h a departure of the activation energy. d_h is the relative departure of the
exponent that remains at equal reduced stress. It is the part of the exponent that neither factor
describes. The degree of P is chosen by AICc with m_h alone in the model. For the creep rate, ln t is
replaced by − ln R.

## Data and selection

| Group | Quantity | Source |
|---|---|---|
| 2.25Cr, 9Cr (8 to 10.5 %) and 12Cr (above 10.5 %) | life | `map-creeprupt` |
| 304 at 593 °C | creep rate | `ornl-5285`, `sikka-1975` |
| 2.25Cr-1Mo | creep rate | `ornl-tm-12429` (not aged), `conf-740606-9` |
| Modified 9Cr-1Mo | creep rate | `doe-id14712-5`, `ornl-tm-10504` |

Rupture tests: a heat is one composition with one heat treatment. Included are heats with at least
eight tests at five or more stresses. Heats in which a third or more of the lives are round decades
(100, 300, 500, 1,000, 3,000, 10,000, 30,000, 100,000 or 200,000 h) are left out, because such values
are interpolated or extrapolated strengths and not tests. Creep rates: heats with at least four tests
at two or more stresses, without the values excluded in `doubtful.csv`.

No value is predicted outside the range of stress, temperature and life of the heat it belongs to.

## Measured parameters

- Ferritic steels: C, Si, Mn, P, S, Cr, Mo, W, Ni, Cu, V, Nb, N, Al, B, Co; normalising temperature;
  tempering parameter T (20 + log10 t). A parameter with fewer than five different values in a group is
  left out.
- Derived for the ferritic steels: Mo + W/2 (solid solution and Laves phase); the mole fraction of
  nitrogen that V and Nb can bind, min((V/50.9 + Nb/92.9), N/14.0); C + N; Ni + Co + Cu + Mn/2.
- Type 304: C, N, C + N, Si, Mn, P, S, Ni, Cr, Mo, Nb, Ti, B, Cu, V, grain size, tensile strength at
  593 °C.

## Criteria

**P19, factor on time or factor on strength.** For each group, the models with k_h alone, m_h alone,
and both are compared by AICc. A factor is called the better single description if its AICc is lower
by more than 10. Otherwise the two are called not distinguished.

**P20, exponent not described by the factors.** The standard deviation of d_h between heats, without
the error of the estimates, is determined by maximum likelihood. The hypothesis d_h = 0 for all heats
is rejected if the likelihood ratio exceeds that of 99 % of 200 simulated data sets without d_h.

**P21, effect of a parameter.** The parameters are tested against m_h and against d_h, weighted with
the errors of the estimates. An effect is called established if (a) its t value exceeds the 95 %
quantile of the largest t value of all parameters when the parameters are permuted between
compositions, and (b) a prediction of heats of a composition left out of the fit has an error at least
5 % smaller with the parameter than without it. An effect that meets only (a) or is found only after
the data were seen is reported as such.

**P22, prediction.** The fraction of the variance of m_h and d_h between heats that composition and
treatment predict for compositions left out of the fit is determined with a linear model (ridge
regression) and a nonlinear one (Gaussian process). Zero or less means no predictive value.

**P23, independent data.** An effect established for the life is looked for in the creep rates of the
other sources. Agreement means the same sign with a t value above 2.

**Detectable effect.** For every group the effect on d_h is given that the evaluation would find with
a probability of 80 %. An effect that is not found is not called absent below this size.

**Sensitivity.** All criteria are evaluated again without lives below 100 h, with a polynomial of one
degree more, and with heats of at least twelve tests only.

## Logistic regression

Logistic regression describes the probability of an outcome that is yes or no. The exponent is a
continuous quantity, so that the models above are linear or nonlinear regressions. Logistic regression
is applied to one question with two outcomes: does the life exponent of a heat decrease towards long
life by more than the polynomial of its group, that is, does the strength of the heat break down
earlier than that of the group?

## Changes after the review of the statistics

The text above is the plan as it was written. The following changes were made after the evaluation, the
reviews and a check of every conclusion in Lean. The results were known. Earlier changes are listed in
[record.md](record.md#changes-to-the-plan).

1. **P21, permutation within the grades.** The planned permutation between all compositions assumes that the
   compositions of a group are exchangeable. Compositions of one grade are similar, and the test then declares
   effects that do not exist (table in record.md). The parameters are now permuted only between compositions of
   the same grade, and values and parameters are compared with the mean of the grade. The further criterion
   (b) refers to the mean of the other compositions of the grade. The permutation between all compositions is
   reported as a description.
2. **P21, parameters that cannot be examined.** A parameter is examined only if its standard deviation within the
   grades is at least half of that in the group. The rule was set after the results of the planned test were
   known. The result with a quarter instead of a half is reported beside it.
3. **P21, level.** An effect is called established if the criteria are met with p ≤ 0.05/15 as planned and in every
   variant. 15 is the number of pairs of group and quantity. The plan did not state for which set of tests the
   level of 5 % holds.
4. **P20, limit.** The limit is the fifth largest of 499 simulated ratios instead of the 99 % quantile of 200. The
   level under the conditions of the theorem is 1 % and not 1.5 %.
5. **Exact test of one strength.** Added. It compares the heats in pairs and needs neither a distribution of the
   constants of the heats nor known constants (T24 in `StatisticalInference.lean`). It is evaluated with one
   strength for all temperatures and with a strength for each temperature. The form in pairs was chosen after
   a test with one curve for all heats had shown several minima of the sum of squares. The latter rejected one
   strength also for Type 304. It is not reported as a result, because the smallest sum of squares is not
   certain. The largest permitted ratio of two strengths was 5 in a first evaluation of the pairs. It was
   set to 10 because two strengths of the 12Cr group differ by an estimated factor of 5.3. With 5, one
   strength with a ratio that depends on temperature was rejected for the 12Cr steels (p = 0.005). With 10 it
   is not.
6. **P23.** An effect is looked for in other data if it meets the criteria within the grades in every variant.
7. **Steels with at least 0.1 % V.** The comparison among these steels had been added after the data were seen. It
   was removed.

## Changes after an independent review

These changes were made after a review of the whole study by a reader who had not taken part in it. The
results were known.

8. **P19 and P20, covariance.** The constants of a heat are normally distributed with a general covariance,
   in the fits and in the simulated limits. The plan assumes them to be independent. The first fits had
   shown strong correlations, and the estimates of the strength and of the exponents used correlated
   constants already, but P19 and P20 did not. The ratios with independent constants are reported beside the
   others. For the 9Cr steels the results of both criteria change.
9. **P20, simulation.** Both models are fitted to each simulated set of data by the nonlinear regression,
   like to the observed data. Before, the simulated ratios came from the linear form of the likelihood.
10. **Tests of equal exponents.** The comparison of the models with m and q and with m, q and d, and that
    with k and q and with k, q and d, are not part of this plan. They had been reported under the name P20.
    They are now called the tests of equal exponents at equal life and at equal stress.
11. **Power.** Added for every test that does not reject and for the exact test. The spreads of 15, 30 and
    50 % and the limit of 50 %, below which a test is said to give no information, were chosen after the
    results of the tests were known.
12. **Repeated tests.** Further tests of Type 304 given by two sources were recognised, among them three
    that enter the group with different stresses in the two sources.
13. **P20, Type 304 with one degree more.** The ratio of P20 depends on the degree of the common curve. Among
    the four larger groups this is the only one in which the outcome can change. The limit and the power were
    therefore simulated for this variant too.

## Changes after an independent review of the textbook chapter

These changes were made after a reader who had not taken part in the study had computed the results again. The
results were known.

14. **Free constants for each heat.** Least squares with free constants for each heat is the principal test of an
    exponent for each heat. It is not part of this plan. It needs neither a distribution of the constants nor
    the independence between heats, which is doubtful for the 9Cr and 12Cr groups. It is evaluated for all three
    descriptions as planned and with one degree more, and for both factors together in every variant. The comparisons of item 10 with normally distributed constants are no
    longer reported.
15. **P20, search and likelihood.** The likelihood is integrated by quadrature. Before, its linear form was used.
    The search begins at the results of item 14 and at a covariance with a strong correlation between k and m.
    The former search had missed a maximum for Type 304 with the planned degree and for the 9Cr steels with
    independent constants. The most probable values of each heat are searched on a grid, and the two fits begin
    at each other until neither improves. For the data the search is repeated from 24 random first places until
    these give no gain.
16. **Number of simulations.** The limits of items 14 and 15 are the second largest of 199 simulated values, 2/200
    = 1 %, because every simulated set takes much longer than before.
17. **Exact test, factor on time.** The limit is simulated with the ratio 1 of the strengths. Before, it was
    simulated with a free ratio, which the description does not have. The test then rejects a factor on time for
    the 9Cr steels and for Type 304 too.
18. **Missing long tests.** Added. Both tests are applied to lives that are simulated under the condition that each
    is below the longest life of its heat, or of its heat at its temperature. These two assumptions were chosen
    without knowledge of the true times at which tests were stopped.

## Changes after a comparison of the sentences with the results

A reader who had not taken part compared every sentence of the chapter with `results.json`. The results of all
groups were known.

19. **Single grades.** The 9Cr and 12Cr groups contain 11 and 6 grades, and the descriptions had been tested for
    the groups only. Every grade of these groups with at least 8 heats is therefore tested as a group of its
    own, with the same tests and level, in two of the variants: free constants as planned and with one degree
    more, the exact test, and both for missing long tests. The smallest group that was evaluated before has 8 heats. The rule was
    written down before any result for a single grade was known. It gives three grades.
20. **Composition alone.** The parameters of Type 304 contain the grain size and the tensile strength at 593 °C. The
    fraction predicted from the contents of the elements alone is given beside that from all parameters, for
    every group.
21. **Grade 91 by its specification.** The grades of item 19 are classes of composition and wider than a
    specification. The class 9Cr-1Mo-V contains one heat of a rotor steel and heats with little nitrogen. The heats
    whose contents of C, Mn, Si, Cr, Mo, Ni, V, Nb and N lie in the ranges of ASTM A387 Grade 91 for product analysis
    are therefore tested as one more group, with the tests of item 19. The ranges are those printed in [14] of
    `record.md`. They leave 9 heats with at least 8 tests. When this rule was set, the results of item 19 were known, and
    so was a calculation of a reviewer with 11 heats of this class, which rejected both factors together with p =
    0.010. The results for the 9 heats were not known.
22. **Power for small differences.** For single grades the power of the tests with free constants that do not reject is
    also given for standard deviations of 5 and 10 %. The exponents of the 12Cr class at equal stress have an
    estimated standard deviation of 5 %.
23. **Prediction within one grade.** The predicted fractions of item 20 are given for the single grades too.
