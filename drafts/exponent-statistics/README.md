# Dependence of the creep exponent on composition, heat treatment and strength

Statistical analysis of <!-- =heats -->122<!-- = --> heats and <!-- =tests -->2,138<!-- = --> creep and creep-rupture tests of 2.25Cr, 9Cr and
12Cr steels and Type 304 stainless steel. The creep exponent is the slope of the logarithm of the creep
rate, or of the reciprocal life, against the logarithm of the stress. The analysis separates three causes
of a difference in exponent between two tests: the stress and the temperature, the strength of the heat,
and a property of the heat that neither of these describes.

The plan with the statements, the model and the criteria P19 to P23 was written before the exponents
were computed ([plan.md](plan.md)). The tests of single parameters and of one strength were replaced
after the results were known. All changes are listed [below](#changes-to-the-plan). The steps from the
assumptions to each conclusion are proved in Lean. [`assumptions.md`](assumptions.md) lists the
assumptions, the theorem and the remaining restriction for every conclusion.

## Principal results

The four larger groups are the 2.25Cr, 9Cr and 12Cr steels (lives) and Type 304 at 593 °C (creep rates).
A p value is that of the test named beside it. The conditions of each test are stated under
[Theorems](#statistical-inference).

1. **Stress and temperature.** Within each of the four larger groups the exponent of the regression varies
   between tests by a factor of <!-- =ratio -->2 to 8<!-- = --> (5 % to 95 % quantiles). A cubic polynomial of stress and
   temperature accounts for <!-- =share -->63 to 78<!-- = --> % of the variance of its logarithm in the tests evaluated, and one of
   life (or creep rate) and temperature for <!-- =lifeshare -->62 to 82<!-- = --> %. The heats were tested at different stresses.
   These shares can therefore contain a part that is due to the heats, and the remainder is not the share
   of the heats.
2. **One strength for each heat.** The description is: one strength for each heat, constant in time, and one
   common curve of the planned form.
   - *With the same strength ratio at all temperatures* and an activation energy of each heat, the exact test
     rejects it for the 2.25Cr (p = <!-- =p2hs -->0.001<!-- = -->), 9Cr (p = <!-- =p9hs -->0.002<!-- = -->) and 12Cr steels (p = <!-- =p12hs -->0.001<!-- = -->). For the
     2.25Cr and 12Cr steels this holds for each of the five forms of the curve and of the scatter. For the
     9Cr steels it does not hold for the curve with more terms (p = <!-- =p9hsmore -->1.000<!-- = -->) and for scatter with
     Student's t distribution (p = <!-- =p9hsheavy -->0.014<!-- = -->).
   - *With a strength ratio that may depend on temperature* it is rejected for the 2.25Cr steels
     (p = <!-- =p2ts -->0.001<!-- = -->, and at most <!-- =p2tsmax -->0.002<!-- = --> for the other forms). For the 12Cr steels it is not rejected with
     the planned curve (p = <!-- =p12ts -->0.050<!-- = -->), and it is rejected with the curve of fewer terms only
     (p = <!-- =p12tsfewer -->0.001<!-- = -->). For the 9Cr steels it is not rejected (p = <!-- =p9ts -->1.000<!-- = -->).
   - *For Type 304* at one temperature the exact test does not reject it (p = <!-- =p304ts -->0.945<!-- = -->). The planned test
     P20 does (p = <!-- =pl304 -->0.002<!-- = -->). It assumes in addition that the constants of the heats are normally
     distributed and that the constants of the simulation are exact.
3. **Further quantity.** Where one strength is rejected, at least one further quantity differs between heats.
   A factor on time beside the factor on strength, both free at each temperature, is not rejected by the exact
   test in any group and with any of the five forms (p ≥ <!-- =ptbmin -->0.770<!-- = -->). The data do not show what the quantity
   is. A decrease of strength with time, a second mechanism of deformation, a threshold stress and damage are
   possible. Where only the description with the same strength ratio at all temperatures is rejected, it can
   also be a strength ratio that depends on temperature.
4. **Exponent at equal life.** In the regression model heats of equal life at the reference temperature
   differ in exponent, with a standard deviation of <!-- =db2 -->9<!-- = --> % (2.25Cr), <!-- =db9 -->21<!-- = --> % (9Cr), <!-- =db12 -->30<!-- = --> % (12Cr)
   and <!-- =db304 -->15<!-- = --> % (Type 304, equal creep rate). A standard deviation of zero is rejected by P20 in each of
   the four groups (p ≤ <!-- =plmax -->0.002<!-- = -->), under the additional assumptions of this test.
5. **Single parameters.** The test compares only compositions of the same grade. An effect is established for
   two parameters, both in Type 304 and both on strength: the tensile strength at 593 °C (<!-- =UTS -->+10<!-- = --> % for one
   standard deviation, p ≤ <!-- =pUTS -->0.0004<!-- = -->) and the niobium content (<!-- =Nb -->+10<!-- = --> %, p ≤ <!-- =pNb -->0.0004<!-- = -->). The two are correlated
   with each other (correlation coefficient <!-- =corNb -->0.59<!-- = -->), and the test does not separate them. For the 2.25Cr,
   9Cr and 12Cr steels no effect of a single parameter on strength or exponent is established, and for
   Type 304 none on the exponent. Vanadium, molybdenum and tungsten define the grades of the 9Cr and 12Cr
   steels. Their effects cannot be examined with these data.
6. **Prediction of strength.** For a composition left out of the regression on composition, composition and
   heat treatment predict <!-- =s9 -->73<!-- = --> % (9Cr), <!-- =s12 -->88<!-- = --> % (12Cr) and <!-- =s304 -->74<!-- = --> % (Type 304) of the mean squared
   departure of the strength from the mean of the other compositions. The tests of this composition remain in
   the fit of the creep curves. The mean of the other compositions of the same grade alone predicts <!-- =g9 -->73<!-- = -->
   and <!-- =g12 -->79<!-- = --> % in the 9Cr and 12Cr groups. If a whole grade is left out, <!-- =o9 -->57<!-- = --> and <!-- =o12 -->20<!-- = --> % of the
   departure from the mean of the other grades are predicted. For the <!-- =n2 -->15<!-- = --> compositions of 2.25Cr steels no
   predictive value was found.
7. **Prediction of the exponent at equal life.** Composition and treatment predict <!-- =b9all -->45 to 74<!-- = --> % (9Cr) and
   <!-- =b12all -->19 to 73<!-- = --> % (12Cr) of the mean squared departure of the estimated exponents from the mean of the other
   compositions, depending on the variant of the evaluation, and <!-- =ob9 -->23<!-- = --> and <!-- =ob12 -->50<!-- = --> % of the departure from
   the mean of the other grades if a whole grade is left out.
8. **Basis of comparison.** An effect can raise the exponent at equal life and lower it at equal stress (T6).
   A statement on the effect of a parameter on the exponent therefore needs the quantity that is held equal.

## Definitions

- **Stress** σ, MPa. **Reference stress** σ₀: the geometric mean of the stresses of a group, <!-- =r2 -->117<!-- = --> MPa
  (2.25Cr), <!-- =r9 -->123<!-- = --> MPa (9Cr), <!-- =r12 -->160<!-- = --> MPa (12Cr) and <!-- =r304 -->198<!-- = --> MPa (Type 304). **Temperature** T, K.
  **Reference temperature**: the reciprocal of the mean of 1/T in the group.
- **Time to rupture** t, h. **Minimum creep rate** ε̇ᶜ, % per hour. The two are evaluated separately and
  not mixed.
- **Creep exponent** n: − ∂ ln t / ∂ ln σ at constant temperature, or ∂ ln ε̇ᶜ / ∂ ln σ with the minimum
  creep rate.
- **Strength of a heat**: the ratio of the stress at which the heat has a given life to the stress at which
  the average heat of the group has the same life. It is a ratio without dimension, and it can depend on
  the life.
- **Factor on strength**: a strength ratio that is the same at every life.
- **Factor on time**: a ratio of lives that is the same at every stress.
- **Exponent at equal stress, at equal life**: the exponents of two heats compared at the same stress,
  or at the stresses that give both heats the same life.
- **Heat**: one composition with one heat treatment. **Composition**: all heats with the same chemical
  analysis.
- **Grade**: in the 9Cr and 12Cr groups the compositions with the same answer to "at least 0.1 % V", the same
  molybdenum content rounded to 1 %, and the same range of tungsten (below 0.5 %, 0.5 to 1.4 %, above). The
  2.25Cr group and Type 304 are one grade each.
- **Predicted fraction**: 1 − (sum of the squared errors of prediction)/(sum of the squared departures from
  a reference), both weighted with the errors of the estimates. The reference is the mean of the other
  compositions.

## Theorems

The theorems on two heats are proved in [`HeatFactors.lean`](HeatFactors.lean) and the steps of the
statistics in [`StatisticalInference.lean`](StatisticalInference.lean), both without additional axioms.
"Theorem 1" to "Theorem 5" are those of the first file, T1 to T24 those of the second.

### Two heats

They are stated for the creep rate at one temperature. For the life, 1/t replaces ε̇ᶜ.

1. **Factor on time.** On an interval of stress, the exponents of two heats are equal at equal stress if
   and only if their creep rates differ by one factor. (Condition: both rates are differentiable.)
2. **Factor on strength.** On an interval of creep rate that both heats reach, the exponents are equal
   at equal rate if and only if the stresses for equal rate differ by one factor. (Conditions: the
   stress is a continuous function of the rate, and the exponents exist and are not zero.)
3. **Both descriptions at once.** If the exponent does not decrease with stress, and a factor on
   strength other than 1 leaves the exponent at equal stress unchanged on an interval of ln σ at least
   as long as the logarithm of the factor, then the exponent is the same at all stresses of the
   interval. Without the first condition the statement is false: an exponent that is periodic in ln σ is
   a counterexample.
4. **Stronger heat.** Let a heat B differ from a heat A on an interval of stress only by a factor on
   strength S ≥ 1. If the exponent of A does not decrease with stress from the lower end of the interval
   divided by S to its upper end, the exponent of B at equal stress is not larger than that of A.
5. **Change of the strength ratio.** Under the conditions of Theorem 2 on continuity and on the
   exponents, the derivative of ln(s_B/s_A) with respect to ln ε̇ᶜ is 1/n_B − 1/n_A at equal rate, where
   s_A and s_B are the stresses in MPa at which the two heats A and B creep with the rate ε̇ᶜ, and n_A and
   n_B are their exponents at this rate.

Theorem 5 states the meaning of the exponent at equal life. For one heat, 1/n is the relative decrease
of the rupture stress per unit of ln t. With constant exponents of <!-- =xn -->5 and 10<!-- = --> the rupture stress decreases
by <!-- =xfall -->37 and 21<!-- = --> % for each decade of life. This relation holds for every material and is no evidence of a
change of the material with time. An example without any change is

  ε̇ᶜ = (σ/S)¹² + 10⁻³ (σ/100 MPa)²

in relative units of ε̇ᶜ, with a constant strength S in MPa. For two heats with S = <!-- =xs -->150 and 200<!-- = --> MPa the ratio of
the stresses for equal rate is <!-- =xr1 -->1.33<!-- = --> at ε̇ᶜ = 1 and <!-- =xr2 -->1.21<!-- = --> at ε̇ᶜ = 10⁻³. At the lower rate their exponents
are <!-- =xe2 -->5.9 and 3.2<!-- = -->.

### Statistical inference

- **Sign of an effect (T6).** There are curves and heats for which an effect raises the exponent at equal
  life and lowers it at equal stress.
- **Permutation within the grades (T22).** Conditions: the estimates do not depend on the order in which
  the compositions are numbered, and the permutations are drawn with equal probability from those that
  leave every composition in its grade. Let N be a set of parameters, such that an exchange of the tests
  between compositions of one grade does not change the joint distribution of the tests and of the
  parameters in N. Then the probability that the program finds p ≤ α for any parameter in N is at most α.
  The grades may differ from each other in any way. With a single grade this is the permutation between all
  compositions (T10).
- **Several groups and quantities (T11).** For F pairs of group and quantity the probability of any false
  declaration is at most F α. The further criteria, and the demand that every variant meets them, do not
  increase it.
- **One strength for each heat (T23, T24).** Conditions: ln t is a polynomial of the reduced stress and of
  1/T with given terms and constants common to all heats, plus terms with constants of the heat, plus
  scatter. The scatter of the tests has one unknown standard deviation and otherwise the distribution of the
  simulated scatter. The observed and the simulated scatter are independent. The strengths of two heats
  differ by a factor of at most <!-- =strongest -->10<!-- = -->. Then the probability that the program finds p ≤ α is at most
  α. Nothing is assumed on the other constants of the heats or on the distribution of the strengths, and
  none of them has to be known. If the constants of the curve are common to one temperature only, they may
  differ between temperatures in any way.
- **Simulated limit (T12, T13).** If the constants of the simulation are exact, and the observed and the
  simulated ratio are the same function of the data, number <!-- =rank -->5<!-- = --> of the <!-- =samples -->499<!-- = --> simulated
  ratios in decreasing order is exceeded with a probability of at most <!-- =rank -->5<!-- = -->/<!-- =samplesone -->500<!-- = --> = 1 %.
- **Prediction (T14 to T17).** The predicted fraction is positive if and only if the prediction has a smaller
  weighted squared error than the reference. For a new composition from the same population the expected
  error is that of the compositions left out. This does not extend to a new grade. The errors of the
  estimates limit the expected fraction, if they are not correlated with the predictions.
- **One parameter at a time (T18).** The slope on a parameter contains the effects of the parameters that
  are correlated with it.

## Data

<!-- groups -->
| Group | Heats | Compositions | Tests | Temperature, °C | Stress, MPa | Exponent, 5 % to 95 % (median) | Variance from stress and temperature | Variance from life (or rate) and temperature | Scatter of ln life or ln rate (repeated tests) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | 15 | 15 | 410 | 450 to 650 | 26 to 530 | 2.6 to 15.2 (5.5) | 76 % | 82 % | 0.39 (0.22) |
| 9Cr, life | 46 | 43 | 709 | 482 to 704 | 18 to 408 | 4.2 to 20.0 (9.0) | 78 % | 75 % | 0.38 (0.53) |
| 12Cr, life | 27 | 23 | 509 | 450 to 700 | 20 to 510 | 2.2 to 18.7 (8.0) | 63 % | 66 % | 0.49 (0.32) |
| 304 at 593 °C, rate | 17 | 17 | 175 | 593 | 35 to 345 | 7.4 to 15.8 (11.9) | 72 % | 62 % | 0.49 (0.46) |
| 2.25Cr-1Mo, rate | 8 | 8 | 174 | 454 to 649 | 21 to 545 | 1.7 to 12.8 (9.3) | 92 % | 78 % | 0.97 (0.98) |
| modified 9Cr-1Mo, rate | 9 | 9 | 161 | 427 to 650 | 74 to 436 | 0.8 to 32.9 (16.2) | 64 % | 79 % | 0.70 (0.36) |
<!-- /groups -->

The lives of the 2.25Cr, 9Cr and 12Cr steels are those of the compilation of Brun and Yoshida [1]. The
creep rates are those of the collection [creep-data](../creep-data), from [2] to [7]. The exponent is that
of the regression at the stress and temperature of each test. The last column compares the scatter of the
regression with that of repeated tests of one heat at one stress and temperature.

## Method

### Regression

The logarithm of the life is a polynomial of the reduced stress and the temperature, common to all heats
of a group, with up to four constants for each heat: a factor on time k, a factor on strength m, a
departure of the activation energy q, and a relative departure of the exponent d. This is a nonlinear
mixed-effects regression. The heat constants are normally distributed, and their variances and
correlations are estimated by maximum likelihood ([`model.py`](model.py)).

- In the model with m, q and d, d is the relative difference of the exponent from that of the average heat
  at equal life, at the reference temperature (T1). m is the logarithm of the strength at the life that the
  average heat has at the reference stress (T2). These are the "exponent at equal life" and the "strength"
  of the tables.
- In the model with k, q and d, d is the relative difference of the exponent at the reference stress. This
  is the "exponent at equal stress" of the tables. At another stress σ the difference is about
  d (1 + ln(σ/σ₀) n′/n), where n is the common exponent and n′ its change per unit of ln σ (T4). Within 90 %
  of the tests of a group the factor beside d has a lower limit of <!-- =reduced -->−0.9 to 0.8<!-- = -->, depending on the group,
  and in the ferritic groups an upper limit of <!-- =amplified -->2.0 to 2.6<!-- = -->. It is negative for up to <!-- =opposite -->8<!-- = --> % of the
  tests, so that the difference then has the opposite sign.

### Exact test of one strength

The heats are compared in pairs. The program determines the smallest sum of squares about one curve for both
heats, over all ratios of their strengths up to a factor of <!-- =strongest -->10<!-- = -->. Q₁ is the sum over all pairs, with
each heat counted once. Q₀ is the sum of squares about a separate curve of the same form for each heat. The
limit of Q₁/Q₀ comes from <!-- =scatter -->999<!-- = --> sets of simulated scatter. Two heats at a time have a single unknown
ratio, so that the smallest sum is found on a grid and does not depend on a starting point.

Three descriptions are tested: a factor on strength alone, a factor on time alone, and both. Two kinds of unit
are evaluated.

- **Heat.** Each heat has one value of each factor for all temperatures, and an activation energy of its own.
- **Heat and temperature.** Each heat has its own value of each factor at each temperature, and the common
  curve may depend on the temperature in any way. This includes every dependence of the strength ratio on
  temperature.

The planned curve of the three groups with lives has <!-- =terms -->10<!-- = --> terms, up to the fourth degree in ln σ and the
second in 1/T. The curve with fewer terms has <!-- =fewer -->7<!-- = -->, the curve with more terms <!-- =more -->15<!-- = -->. If the curve depends on
the temperature in any way, and for Type 304 at one temperature, it is a polynomial of ln σ with the planned
degree, which is <!-- =power304 -->3<!-- = --> for Type 304, and with one degree less or more. Two further forms of the scatter are
Student's t distribution with four degrees of freedom, and a standard deviation that increases by a factor of 2
from the highest to the lowest stress. A description is called rejected if p ≤ 0.01. The level of 1 % holds
for each test by itself and not for all tests of the table together.

### Effects of single parameters

Effects are tested on the level of the compositions, with the error of each estimate
([`heatstats.py`](heatstats.py)). The number of independent cases is the number of compositions and not the
number of tests.

- The values and the parameters are compared with the mean of their grade, and the parameters are permuted
  within the grades only, in <!-- =draws -->5,000<!-- = --> random permutations. The p value refers to the largest t value of all
  parameters examined.
- A parameter is examined if its standard deviation within the grades is at least <!-- =within -->50<!-- = --> % of that in the
  whole group. Otherwise the data hardly separate it from the grade, and it **cannot be examined**.
- The **criteria** are p ≤ <!-- =level -->0.05<!-- = -->, and a decrease of the error of prediction for compositions left out by at
  least <!-- =gain -->5<!-- = --> % against the mean of the other compositions of the grade.
- An effect is **established** if it meets the criteria with p ≤ <!-- =level -->0.05<!-- = -->/<!-- =families -->15<!-- = --> = <!-- =strict -->0.0033<!-- = --> as planned
  and in every planned variant that can be evaluated. <!-- =families -->15<!-- = --> is the number of pairs of group and
  quantity: five groups with measured parameters and three quantities. The probability of any false
  declaration in the whole study is then at most 5 % (T11).
- The planned variants are: lives from 100 h only, a polynomial of one degree more, and heats with at
  least 12 tests only. For the creep rates the first does not apply, and the last leaves <!-- =few304 -->2<!-- = --> heats of
  Type 304.

This test replaces the planned permutation between all compositions. The planned test assumes that the
compositions of a group are exchangeable. If the values depend on the grade and on no parameter, it declares
an effect too often:

<!-- false -->
| Group | Part of the variance between the grades | Permutation between all compositions | Permutation within the grades |
| --- | --- | --- | --- |
| 9Cr, life | 0 % | 8 % | 5 % |
| 9Cr, life | 30 % | 28 % | 5 % |
| 9Cr, life | 50 % | 40 % | 4 % |
| 9Cr, life | 70 % | 55 % | 6 % |
| 12Cr, life | 0 % | 4 % | 6 % |
| 12Cr, life | 30 % | 30 % | 6 % |
| 12Cr, life | 50 % | 50 % | 5 % |
| 12Cr, life | 70 % | 66 % | 6 % |
<!-- /false -->

The table gives the fraction of <!-- =repeats -->400<!-- = --> simulated groups in which a test finds p ≤ 0.05 for any parameter,
for the parameters of the data and normally distributed values.

## Results

### Factor on time and factor on strength (P19, P20)

<!-- factors -->
| Group | AICc, strength minus time, as planned (P19) | The same with an activation energy for each heat | Better single factor in the second comparison | Free exponent at equal life | Free exponent at equal stress | Free exponent beside both factors (P20) |
| --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | −152 | −55 | strength | 39.1 (4.5), p = 0.002 | 89.8 (5.7), p = 0.002 | 95.7 (6.2), p = 0.002 |
| 9Cr, life | −69 | −4 | not distinguished | 189.7 (4.6), p = 0.002 | 186.7 (3.9), p = 0.002 | 0.0 (4.7), p = 0.366 |
| 12Cr, life | −121 | −98 | strength | 136.8 (4.1), p = 0.002 | 151.0 (5.8), p = 0.002 | 47.6 (5.4), p = 0.002 |
| 304 at 593 °C, rate | −4 | −4 | not distinguished | 19.0 (4.0), p = 0.002 | 23.6 (4.0), p = 0.002 | 21.7 (4.0), p = 0.002 |
| 2.25Cr-1Mo, rate | −4 | −6 | not distinguished | 1.9 (5.2), p = 0.034 | 5.4 (4.4), p = 0.010 | 1.9 (5.1), p = 0.044 |
| modified 9Cr-1Mo, rate | −27 | −25 | strength | 0.9 (4.7), p = 0.098 | 18.4 (4.9), p = 0.002 | 0.5 (6.3), p = 0.200 |
<!-- /factors -->

The second column is the difference of the information criterion AICc between the two single factors. The
last three columns give twice the gain in the logarithm of the likelihood when the exponent of each heat is
free, in brackets the limit from <!-- =samples -->499<!-- = --> simulations, and the p value. The constants of the simulation are
estimated and the model is linear in the constants of the heats, so that the level of 1 % is an approximation.

- A factor on strength is the better single description in <!-- =nstrength -->3<!-- = --> of <!-- =ngroups -->6<!-- = --> groups. The number of
  groups in which a factor on time is the better one is <!-- =ntime -->0<!-- = -->. A difference of AICc of more than 10 is a
  convention of the plan and has no probability (T21). In the 9Cr group the order is not stable: a factor on
  time is better in <!-- =ninetime -->2<!-- = --> of the four variants, by <!-- =ninegap -->18 and 19<!-- = -->.
- In the four larger groups the exponents of the heats differ both at equal stress and at equal life.
- For the creep rates of 2.25Cr-1Mo steel, <!-- =nr2 -->8<!-- = --> heats, equal exponents at equal stress are rejected with
  p = <!-- =plsr2 -->0.010<!-- = -->, and equal exponents at equal rate are not rejected.
- For modified 9Cr-1Mo steel, a single grade, a factor on strength is not rejected: no difference of
  exponents was found at equal creep rate, whereas they differ at equal stress. The <!-- =nm9 -->9<!-- = --> heats do not prove
  that the exponents are equal.

### One strength for each heat

<!-- strict -->
| Group | Unit | Units | Pairs | Degrees of freedom | Scatter of ln life or ln rate | One factor on time | One factor on strength | Both factors |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | heat | 15 | 105 | 260 | 0.25 | 4.50 (1.63), p = 0.001 | 3.95 (1.66), p = 0.001 | 2.31 (1.63), p = 0.001 |
| 2.25Cr, life | heat and temperature | 37 | 196 | 90 | 0.16 | 14.03 (3.60), p = 0.001 | 11.14 (3.84), p = 0.001 | 1.62 (3.60), p = 1.000 |
| 9Cr, life | heat | 38 | 703 | 277 | 0.33 | 2.13 (2.28), p = 0.116 | 2.60 (2.36), p = 0.002 | 1.59 (2.28), p = 1.000 |
| 9Cr, life | heat and temperature | 50 | 324 | 92 | 0.37 | 2.16 (4.17), p = 0.999 | 1.99 (4.57), p = 1.000 | 1.42 (4.17), p = 1.000 |
| 12Cr, life | heat | 25 | 300 | 248 | 0.29 | 3.79 (2.06), p = 0.001 | 3.84 (2.11), p = 0.001 | 2.42 (2.06), p = 0.001 |
| 12Cr, life | heat and temperature | 37 | 205 | 75 | 0.22 | 4.69 (4.13), p = 0.001 | 4.09 (4.57), p = 0.050 | 1.86 (4.13), p = 1.000 |
| 304 at 593 °C, rate | heat | 17 | 136 | 124 | 0.47 | 1.22 (1.52), p = 0.746 | 1.23 (1.60), p = 0.945 | 1.05 (1.52), p = 1.000 |
| 2.25Cr-1Mo, rate | heat | 8 | 28 | 118 | 0.87 | 1.37 (1.63), p = 0.388 | 1.33 (1.68), p = 0.699 | 1.19 (1.63), p = 0.981 |
| 2.25Cr-1Mo, rate | heat and temperature | 26 | 36 | 76 | 0.88 | 1.25 (2.51), p = 1.000 | 1.14 (2.80), p = 1.000 | 1.05 (2.51), p = 1.000 |
| modified 9Cr-1Mo, rate | heat | 7 | 21 | 91 | 0.70 | 1.37 (1.82), p = 0.818 | 1.25 (1.85), p = 0.998 | 1.19 (1.82), p = 1.000 |
| modified 9Cr-1Mo, rate | heat and temperature | 13 | 26 | 68 | 0.36 | 1.53 (2.06), p = 0.596 | 1.25 (2.17), p = 1.000 | 1.17 (2.06), p = 1.000 |
<!-- /strict -->

The columns give Q₁/Q₀, in brackets the limit at 1 %, and the p value, for the planned curve and normally
distributed scatter. Units whose tests do not exceed the number of terms, and units without a partner at their
temperature, do not enter.

<!-- conditions -->
| Group | Unit | Description | As planned | Scatter with a t distribution | Scatter larger at low stress | Curve with fewer terms | Curve with more terms | Lives from 100 h | From 12 tests |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | heat | one factor on strength | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |
| 2.25Cr, life | heat | both factors | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |
| 2.25Cr, life | heat and temperature | one factor on strength | **0.001** | **0.002** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |
| 2.25Cr, life | heat and temperature | both factors | 1.000 | 0.999 | 1.000 | 0.770 | 1.000 | 1.000 | 1.000 |
| 9Cr, life | heat | one factor on strength | **0.002** | 0.014 | **0.002** | **0.001** | 1.000 | **0.002** | **0.001** |
| 9Cr, life | heat | both factors | 1.000 | 0.993 | 1.000 | 0.778 | 1.000 | 1.000 | 0.996 |
| 9Cr, life | heat and temperature | one factor on strength | 1.000 | 1.000 | 1.000 | 0.965 | 1.000 | 1.000 | 1.000 |
| 9Cr, life | heat and temperature | both factors | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 |
| 12Cr, life | heat | one factor on strength | **0.001** | **0.002** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |
| 12Cr, life | heat | both factors | **0.001** | **0.004** | **0.001** | 0.509 | 0.430 | 0.764 | **0.001** |
| 12Cr, life | heat and temperature | one factor on strength | 0.050 | 0.112 | 0.048 | **0.001** | 0.335 | **0.001** | 0.034 |
| 12Cr, life | heat and temperature | both factors | 1.000 | 0.996 | 1.000 | 0.900 | 1.000 | 0.240 | 1.000 |
| 304 at 593 °C, rate | heat | one factor on strength | 0.945 | 0.913 | 0.957 | 0.958 | 1.000 |  | 0.236 |
| 304 at 593 °C, rate | heat | both factors | 1.000 | 0.999 | 1.000 | 1.000 | 1.000 |  | 1.000 |
<!-- /conditions -->

The table gives p values. **Bold**: rejected. An empty cell: no pair with enough tests. The selection of lives
from 100 h depends on the scatter itself. The conditions of T24 are then not met, and this column is a
description.

<!-- temperatures -->
| Group | Temperature | Heats | Degrees of freedom | One factor on time | One factor on strength | Both factors |
| --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | 500 °C | 10 | 25 | 5.68 (4.91), p = 0.003 | 5.45 (5.28), p = 0.006 | 1.47 (4.91), p = 1.000 |
| 2.25Cr, life | 550 °C | 10 | 34 | 33.63 (3.67), p = 0.001 | 23.16 (3.88), p = 0.001 | 1.95 (3.67), p = 0.722 |
| 2.25Cr, life | 600 °C | 15 | 25 | 44.19 (6.15), p = 0.001 | 37.59 (6.86), p = 0.001 | 2.72 (6.15), p = 0.868 |
| 9Cr, life | 550 °C | 10 | 17 | 1.88 (7.46), p = 0.993 | 1.80 (8.04), p = 0.999 | 1.56 (7.46), p = 1.000 |
| 9Cr, life | 600 °C | 17 | 30 | 2.73 (5.66), p = 0.755 | 2.40 (6.32), p = 0.975 | 1.63 (5.66), p = 1.000 |
| 9Cr, life | 650 °C | 17 | 33 | 1.75 (5.06), p = 1.000 | 1.74 (5.57), p = 1.000 | 1.15 (5.06), p = 1.000 |
| 12Cr, life | 500 °C | 13 | 24 | 6.97 (6.07), p = 0.004 | 5.64 (6.57), p = 0.030 | 2.38 (6.07), p = 0.918 |
| 12Cr, life | 550 °C | 15 | 37 | 4.03 (4.16), p = 0.015 | 3.49 (4.48), p = 0.147 | 1.71 (4.16), p = 0.995 |
| 12Cr, life | 600 °C | 7 | 11 | 3.90 (11.15), p = 0.419 | 5.78 (12.03), p = 0.196 | 1.71 (11.15), p = 0.999 |
<!-- /temperatures -->

The table gives Q₁/Q₀, the limit and the p value for the three temperatures with most tests. Few tests remain
at one temperature, and a description that is not rejected there is not shown to be correct.

A rejection with a curve of fewer terms can also show that this curve is not sufficient. The wider the
permitted range of the strength ratio, the less sensitive is the test, because two heats whose reduced
stresses do not overlap can share any curve.

The test in pairs can be less sensitive than a test with one curve for all heats. A group for which the exact test
does not reject a description can therefore still be rejected by P20, at the cost of the assumptions of P20.
This is the case for Type 304.

### Differences between heats and their prediction (P22)

<!-- spreads -->
| Group | Quantity | Standard deviation between heats | The same within the grades | Detectable effect within the grades | Predicted, linear | Predicted, nonlinear | Linear, all variants | Largest possible | Mean of the other heats of the grade | Grade left out, linear |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | strength | 6 % |  | 5 % | 0.01 | 0.12 | −0.04 to 0.06 | 0.90 |  |  |
| 2.25Cr, life | exponent at equal stress | 10 % |  | 8 % | −0.14 | −0.03 | −0.14 to −0.09 | 0.92 |  |  |
| 2.25Cr, life | exponent at equal life | 9 % |  | 7 % | −0.05 | −0.19 | −0.10 to −0.00 | 0.85 |  |  |
| 9Cr, life | strength | 37 % | 10 % | 5 % | 0.73 | 0.78 | 0.72 to 0.91 | 1.00 | 0.73 | 0.57 |
| 9Cr, life | exponent at equal stress | 13 % | 11 % | 7 % | 0.20 | 0.23 | −0.07 to 0.22 | 0.88 | −0.04 | 0.12 |
| 9Cr, life | exponent at equal life | 21 % | 11 % | 7 % | 0.54 | 0.63 | 0.45 to 0.74 | 0.93 | 0.46 | 0.23 |
| 12Cr, life | strength | 43 % | 18 % | 11 % | 0.88 | 0.86 | 0.84 to 0.88 | 1.00 | 0.79 | 0.20 |
| 12Cr, life | exponent at equal stress | 19 % | 8 % | 7 % | 0.73 | 0.68 | 0.61 to 0.73 | 0.94 | 0.64 | 0.26 |
| 12Cr, life | exponent at equal life | 30 % | 14 % | 12 % | 0.73 | 0.71 | 0.19 to 0.73 | 0.96 | 0.57 | 0.50 |
| 304 at 593 °C, rate | strength | 12 % |  | 8 % | 0.74 | 0.74 | 0.74 to 0.76 | 0.97 |  |  |
| 304 at 593 °C, rate | exponent at equal stress | 14 % |  | 14 % | −0.05 | −0.11 | −0.05 to −0.03 | 0.57 |  |  |
| 304 at 593 °C, rate | exponent at equal life | 15 % |  | 15 % | 0.33 | 0.31 | 0.03 to 0.33 | 0.57 |  |  |
<!-- /spreads -->

"Predicted" is the predicted fraction for a composition left out of the regression on composition. Zero or less
means no predictive value. "Largest possible" is the expected fraction that the errors of the estimates
permit, if they are not correlated with the errors of the prediction. "Detectable effect" is the effect of one
standard deviation within the grades that exceeds the permutation limit for p = 0.05 with a probability of
about 80 %. The reference of the last column is the mean of the other grades. A nonlinear regression (Gaussian
process) predicts no better than a linear one within the differences between the variants.

### Effects of single parameters within the grades (P21)

<!-- grades -->
| Group | Grades | Compositions with another one of their grade | Parameters examined | Parameters that cannot be examined |
| --- | --- | --- | --- | --- |
| 2.25Cr, life | 1 | 15 of 15 | 15 | none |
| 9Cr, life | 11 | 39 of 43 | 14 | Mo, W, V, N, Co, normalising temperature, Mo + W/2, N bound by V and Nb |
| 12Cr, life | 6 | 21 of 23 | 11 | C, Mo, W, V, N, normalising temperature, Mo + W/2, N bound by V and Nb, C + N |
| 304 at 593 °C, rate | 1 | 17 of 17 | 16 | none |
| modified 9Cr-1Mo, rate | 1 | 9 of 9 | 7 | none |
<!-- /grades -->

<!-- parameters -->
| Group | Parameter | Standard deviation within the grades | strength | exponent at equal stress | exponent at equal life |
| --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | Al | 0.0095 | +5 %, p = 0.040, 2 of 4 | (−7 %, p = 0.058) | (−6 %, p = 0.129) |
| 9Cr, life | C | 0.028 | (+3 %, p = 0.627) | −7 %, p = 0.006, 2 of 4 | −7 %, p = 0.011, 2 of 4 |
| 9Cr, life | Cr | 0.35 | (+4 %, p = 0.039) | −6 %, p = 0.0094, 2 of 4 | (−6 %, p = 0.066) |
| 9Cr, life | C + N | 0.03 | (+2 %, p = 0.865) | −6 %, p = 0.020, 2 of 4 | −6 %, p = 0.022, 2 of 4 |
| 12Cr, life | Ni | 0.32 | (−6 %, p = 0.805) | −6 %, p = 0.063, 1 of 4 | −11 %, p = 0.082, 1 of 4 |
| 12Cr, life | tempering parameter | 0.55 | −9 %, p = 0.033, 4 of 4 | (+2 %, p = 1.000) | (−3 %, p = 1.000) |
| 304 at 593 °C, rate | Mo | 0.091 | (0 %, p = 1.000) | +12 %, p = 0.089, 1 of 2 | (+11 %, p = 0.249) |
| 304 at 593 °C, rate | Nb | 0.0056 | **+10 %, p = 0.0004, 2 of 2** | (+9 %, p = 0.524) | (+12 %, p = 0.065) |
| 304 at 593 °C, rate | tensile strength | 14 | **+10 %, p = 0.0004, 2 of 2** | (+3 %, p = 0.998) | (+8 %, p = 0.592) |
| modified 9Cr-1Mo, rate | Mo | 0.031 | (+16 %, p = 0.368) | −28 %, p = 0.169, 1 of 3 | (−11 %, p = 0.578) |
<!-- /parameters -->

The table contains the parameters that meet the criteria for at least one quantity in at least one variant. The
last three columns give the change for an increase by one standard deviation within the grades, the p value as
planned, and the number of variants in which the criteria are met. **Bold**: established. Brackets: criteria
not met in any variant. Contents are in mass %, the tempering parameter T (20 + log t) in 1,000 K with t in
hours, the tensile strength in MPa at 593 °C.

- **Type 304.** The effects of tensile strength and niobium on strength are established.
- **9Cr steels.** Carbon and C + N meet the criteria for both exponents, and chromium for the exponent at equal
  stress, as planned and with one degree more. They do not meet them for lives from 100 h and for heats from 12
  tests. No effect is established.
- **12Cr steels.** The tempering parameter meets the criteria for strength in every variant, but not with
  p ≤ <!-- =strict -->0.0033<!-- = -->. Nickel meets them for each of the two exponents in one variant. No effect is established.
- **2.25Cr steels.** Aluminium meets the criteria for strength in two variants with identical data, as all heats
  have at least 12 tests. No effect is established.
- **Molybdenum** meets the criteria for the exponent at equal stress in one variant in Type 304 and in modified
  9Cr-1Mo steel. No effect is established.

If a parameter is examined from <!-- =wider -->25<!-- = --> % of the standard deviation on instead of <!-- =within -->50<!-- = --> %, the same
effects are established. An effect that is not established can exist. The detectable effect is given in the
table above.

A relation within a grade need not be an effect of the parameter itself. It can come from a correlated
parameter (T18), from the product form or the producer, or from a relation between the parameter and the
stresses and temperatures of the tests.

### Effects in the regression of the tests

<!-- onestep -->
| Group | Quantity | Parameter | Effect from the values of the compositions | Effect in the regression of the tests |
| --- | --- | --- | --- | --- |
| 2.25Cr, life | strength | Al | +5 % | +4 ± 1 % |
| 9Cr, life | exponent at equal stress | C | −7 % | −4 ± 1 % |
| 9Cr, life | exponent at equal stress | Cr | −6 % | −4 ± 1 % |
| 9Cr, life | exponent at equal stress | C + N | −6 % | −2 ± 1 % |
| 9Cr, life | exponent at equal life | C | −7 % | −5 ± 1 % |
| 9Cr, life | exponent at equal life | C + N | −6 % | −4 ± 1 % |
| 12Cr, life | strength | tempering parameter | −9 % | −6 ± 1 % |
| 304 at 593 °C, rate | strength | Nb | +10 % | +9 ± 2 % |
| 304 at 593 °C, rate | strength | tensile strength | +10 % | +8 ± 1 % |
<!-- /onestep -->

In the first method the strength and the exponent of each composition are estimated, and these values are
related to one parameter. In the second the parameter enters the regression of the tests, with a constant for
each grade. Both methods use the same data, and the parameters were selected with the first. The comparison is
therefore no independent test.

### Associations between all compositions

<!-- associations -->
| Group | Parameter | Range | Standard deviation | Part within the grades | strength | exponent at equal stress | exponent at equal life |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 9Cr, life | Si | 0.02 to 0.86 | 0.21 | 51 % | −21 % * | 0 % | −9 % |
| 9Cr, life | P | 0.001 to 0.025 | 0.0071 | 52 % | −17 % * | +1 % | −6 % |
| 9Cr, life | W | 0.01 to 3.93 | 0.88 | 26 % | +17 % | +3 % | +12 % * |
| 9Cr, life | V | 0.01 to 0.24 | 0.092 | 20 % | +31 % * | +3 % | +11 % * |
| 9Cr, life | Nb | 0.005 to 0.312 | 0.05 | 69 % | +19 % * | +1 % | +6 % |
| 9Cr, life | normalising temperature | 899.9 to 1180 | 71 | 32 % | +33 % * | 0 % | +9 % |
| 9Cr, life | Mo + W/2 | 0.105 to 2.1 | 0.44 | 38 % | +21 % * | 0 % | +7 % |
| 9Cr, life | N bound by V and Nb | 0.07143 to 7.995 | 1.9 | 40 % | +23 % * | +3 % | +10 % |
| 12Cr, life | Mo | 0.04 to 2.04 | 0.7 | 13 % | +31 % * | −11 % | +4 % |
| 12Cr, life | W | 0.01 to 2.6 | 0.75 | 15 % | +36 % * | −3 % | +24 % |
| 12Cr, life | V | 0.01 to 0.28 | 0.11 | 7 % | +48 % * | −12 % | +15 % |
| 12Cr, life | normalising temperature | 919.9 to 1080 | 39 | 20 % | +44 % * | −6 % | +23 % |
| 12Cr, life | Mo + W/2 | 0.045 to 2.045 | 0.77 | 11 % | +48 % * | −11 % | +15 % |
| 12Cr, life | N bound by V and Nb | 0.2503 to 4.702 | 1.3 | 20 % | +33 % * | −1 % | +25 % |
<!-- /associations -->

The table describes the 9Cr and 12Cr groups as a whole. It gives the change for an increase of the parameter
by one standard deviation of the group. The star marks slopes whose t value exceeds the limit of the
permutation between all compositions in every variant. This is a description and not a test of a single
parameter: most of these parameters vary mainly between the grades ("part within the grades"), and the
compositions of one grade are similar. In the 9Cr group vanadium, nitrogen, niobium and the normalising
temperature vary together (correlation coefficients <!-- =corV -->0.57 to 0.80<!-- = -->), because modified grades differ from plain
9Cr-1Mo steel in all of them.

Many of the contents in the source [1] are probably entered values and not analyses, because the same small
values of B, W and V occur in many heats.

An effect of grain size in Type 304 cannot be examined with these data. Most heats were tested in the
as-received and in the reannealed condition with different grain sizes, and the two are evaluated
together.

### Strength of the heats and duration

<!-- durations -->
| Group | Series | Short life | Long life |
| --- | --- | --- | --- |
| 2.25Cr, life | 37 | 0.13 | 0.13 |
| 9Cr, life | 34 | 0.38 | 0.44 |
| 12Cr, life | 41 | 0.39 | 0.42 |
| 304 at 593 °C, rate | 5 | 0.10 | 0.16 |
<!-- /durations -->

The table gives the standard deviation of ln strength between heats at two lives: 300 h and 10,000 h,
and for Type 304 creep rates of 0.1 and 0.001 % per hour. Only series of one heat at one temperature
that contain both lives are used, and the values are interpolated between neighbouring tests. By Theorem 5 a
strength ratio that changes with life and different exponents at equal life are one and the same statement.
The strength ratio of two heats can change although the spread of the group does not.

### Independent data (P23)

P23 looks for an effect on the life in the creep rates of other sources, if the effect meets the criteria in
every variant. In the 2.25Cr and 9Cr steels the number of such effects is <!-- =other -->0<!-- = -->. There is no case to
examine.

### Logistic regression

Logistic regression describes the probability of an outcome with two values. The exponent is a
continuous quantity, and the models above are therefore linear or nonlinear regressions. Logistic
regression was applied to one question with two outcomes: does the life of a heat fall below the common
curve at low stress, after its own strength and exponent are taken into account?

<!-- outcomes -->
| Group | Compositions with early loss of strength | Parameter with the largest score | Adjusted p value | Area under the curve, left out |
| --- | --- | --- | --- | --- |
| 2.25Cr, life | 5 of 15 | Mn | 0.88 | 0.04 |
| 9Cr, life | 9 of 43 | Mo + W/2 | 0.13 | 0.47 |
| 12Cr, life | 5 of 23 | Co | 0.44 | 0.27 |
| 304 at 593 °C, rate | 2 of 17 | tensile strength | 0.28 | 0.80 |
<!-- /outcomes -->

No relation of a parameter with this outcome was established. The p value is that of a permutation between all
compositions. The area under the curve is 0.5 for a prediction that is independent of the outcome. For
compositions left out, a prediction without value can give less.

## Interpretation

- **Position on the curve.** Stress and temperature account for most of the variation of the exponent within a
  group in these tests, and so do life and temperature. Neither pair is consistently the better one.
  Without the strength of a heat, its exponent at the reference stress of the group is known to within
  <!-- =da2 -->10<!-- = --> to <!-- =da12 -->19<!-- = --> % (one standard deviation between heats). At other stresses the difference can be larger
  by a factor of up to about <!-- =amplifiedmost -->3<!-- = --> in the ferritic groups.
- **Strength.** In three groups composition and heat treatment predict most of the departure of the strength
  from the mean of the other compositions. In the 9Cr and 12Cr groups the mean of the other compositions of
  the grade predicts <!-- =g9 -->73<!-- = --> and <!-- =g12 -->79<!-- = --> %. The exponent at the reference stress is predicted well only for the
  12Cr steels.
- **Further quantity.** Under the conditions of T24, a description of the 2.25Cr steels in which the stress enters only through the ratio to
  one strength of the heat, constant in time, is not sufficient, whether or not this strength ratio depends on
  temperature. An equation for the creep life of these heats has to contain a second quantity that differs
  between heats. For the 9Cr and 12Cr steels a strength ratio that depends on temperature is not excluded, and
  for Type 304 the conclusion depends on the assumptions of P20. The regression does not
  identify the quantity.
- **Single elements.** The data do not support a statement on the effect of a single element on strength or
  exponent within a grade of the 9Cr and 12Cr steels. The differences between the grades are large, but they
  cannot be assigned to one element.

## Assumptions on the steels

| Assumption | Basis |
|---|---|
| The scatter of ln t between tests of one heat is normally distributed | Ten tests of 1Cr-1Mo-0.25V steel at 823 K and 294 MPa are described best by the log-normal distribution [11]. The scatter of rupture data of Grade 91 about the master curve is normally distributed [12]. A t distribution with heavier tails is evaluated beside it |
| The standard deviation of ln t does not depend on stress and temperature | Not established. Scatter that increases towards low stress is evaluated beside it. For eight tests of Type 304 at 172 MPa and 593 °C the standard deviation is 0.066 in log₁₀ t, which is 0.15 in ln t [13] |
| The tests of a heat are independent | Assumed. Separate specimens of one product. Differences within a product form would violate it |
| The common curve is a polynomial of ln σ and 1/T of the stated degree | A choice of the plan. The degree was chosen from the same data. Curves with fewer and with more terms are evaluated beside it |
| The strength ratio of two heats is at most <!-- =strongest -->10<!-- = --> | The largest ratio of two estimated strengths is <!-- =widest -->5.3<!-- = --> |
| The constants of the heats are normally distributed (P20 and the estimates of the spread) | Assumed. The exact test does not need it |

## Changes to the plan

Changes made before the review:

- Statement 3 of the plan is false as written there. It needs the condition that the exponent does not
  decrease with stress.
- The plan assumed independent heat constants. The first fits showed strong correlations, and the result
  depends on the origin of ln σ if they are neglected. Correlated constants were added, and the strength
  and the exponents are taken from the models with correlated constants.
- The likelihood has several maxima. Fits from one starting point gave a larger model a smaller
  likelihood. Every fit now begins at several points. The likelihood was compared with importance
  sampling without linearisation. For the four larger groups as planned the two differ by at most <!-- =sampling -->2.7<!-- = -->
  in twice the logarithm. For the full model of modified 9Cr-1Mo steel, which did not converge, they differ by
  <!-- =samplingm9 -->30<!-- = -->, and the exponents of this group are taken from the converged model with the lowest AICc.
- The separation into strength, exponent at equal stress and exponent at equal life was made after the
  first fits, because in the full model the exponents at equal stress and at equal life both depend on
  d, k and m together.
- The limit for the outcome of the logistic regression (one standard error) was set after the plan.
- In Type 304 only <!-- =few304 -->2<!-- = --> heats have 12 tests, so that this variant is not evaluated.
- P19 was planned with one factor for each heat and nothing else. The table gives this comparison and a second
  one in which each heat also has its own activation energy. The preference for a factor on strength in the
  9Cr group is lost in the second.
- P20 was evaluated for the planned data set only and not for the variants.
- After the first reviews one of two 9Cr heats with the same tests was removed, seven tests of Types 304 and
  316 given by two sources were recognised as duplicates, and aged and mill-annealed tests of Type 304
  were left out. The prediction for grades left out, the spread at two lives from interpolation, and the share
  of variance from life and temperature were added.

Changes made after the review of the statistics, with the results known:

- The permutation between all compositions (P21) was replaced by the permutation within the grades. The rule
  for parameters that cannot be examined and the level for all groups and quantities together were set at this
  stage.
- The exact test of one strength was added. It needs no distribution of the constants of the heats. Its limit for
  the ratio of two strengths was raised from five to <!-- =strongest -->10<!-- = -->, because estimates in the 12Cr group differ by
  a factor of <!-- =widest -->5.3<!-- = -->. With the narrower limit, one strength with a ratio that depends on temperature was rejected
  for the 12Cr steels with the planned curve. With the wider limit it is not.
- The limits of P20 come from <!-- =samples -->499<!-- = --> simulations instead of 200, so that the level is 1 % and not 1.5 %
  under the conditions of T13.
- The comparison among steels with at least 0.1 % V was removed. It had been added after the data were seen, and
  the comparison within the grades replaces it.

## Limitations

- The study is observational. The composition of the heats was not varied on purpose, and the parameters
  are correlated.
- The grades are coarse. Compositions of one grade can still fall into subgroups, for example by producer or
  product form. The test within the grades does not separate them.
- The source of the lives [1] does not state the original reports of each test, and its grain size is
  not given. Values that were interpolated by the producers may remain among the tests.
- The number of heats is small for the number of parameters: <!-- =few -->15 to 46<!-- = --> heats and <!-- =many -->15 to 22<!-- = --> parameters in the four
  larger groups. Within the grades an effect below <!-- =detectable -->5 to 15<!-- = --> % for one standard deviation, depending on
  the group and the quantity, can remain undetected.
- The tests of each heat cover different ranges of stress and life.
- The fitted exponent is zero or negative at the lowest stresses, which is not physical. The number of such
  tests is <!-- =low12 -->1<!-- = --> for 12Cr and <!-- =low304 -->2<!-- = --> for Type 304. It decreases with stress at <!-- =down2 -->57<!-- = --> tests of 2.25Cr,
  <!-- =down12 -->9<!-- = --> tests of 12Cr and <!-- =down304 -->15<!-- = --> tests of Type 304, so that the condition of Theorems 3 and 4 is not
  met there.
- No value is predicted outside the range of the tests, and no result is a basis for extrapolation.

## Known results and contribution

Known: models of creep by dislocation motion predict exponents of about 3 to 5, and much larger values
are often measured [10, p. 15]. The strength of Type 304 heats increases with tensile strength [2] and
with residual niobium [8]. These results are found again here with a different method and serve as a
check. For Grade 91, the correlation of life with segregation of chromium has been reported to become
stronger at low stress [9].

No published regression was identified that separates the effects of composition on strength from those
on the exponent, or that states the comparison at equal stress and at equal life. The search covered
titles and abstracts only and was not exhaustive.

## Files

Errors found in the reviews, and their correction, are listed in [`corrections.md`](corrections.md).

| File | Content |
|---|---|
| [`plan.md`](plan.md) | Statements, model and criteria before the evaluation, and the later changes |
| [`assumptions.md`](assumptions.md) | Assumptions, theorem and restriction for each conclusion |
| [`HeatFactors.lean`](HeatFactors.lean) | Theorems 1 to 5 with examples |
| [`StatisticalInference.lean`](StatisticalInference.lean) | T1 to T24 with examples |
| [`groups.py`](groups.py) | Selection of the tests, the parameters and the grades |
| [`model.py`](model.py) | Mixed-effects regression |
| [`heatstats.py`](heatstats.py) | Permutation, left-out compositions, simulation, exact test, logistic regression |
| [`evaluate.py`](evaluate.py) | All groups and variants. Writes `results.json` |
| [`report.py`](report.py) | Writes the numbers into this page and into [`theory.html`](theory.html) |

Run [`../creep-data/fetch_map.py`](../creep-data/fetch_map.py), then `evaluate.py`, `report.py` and
[`draw.js`](draw.js), which writes the finished drawings into the page, so that they are visible without a
script. NumPy and SciPy are needed. The random numbers have fixed seeds, and a second run gives the same
`results.json`. `lake build ExponentStatistics --wfail` in the folder `series` checks the proofs. Every number of this page that is a result or a setting of the evaluation
stands between comments and is written by `report.py`.

## References

1. F. Brun and T. Yoshida, MAP_DATA_CREEP_RUPTURE, Materials Algorithms Project, University of
   Cambridge, <https://www.phase-trans.msm.cam.ac.uk/map/data/materials/creeprupt-b.html>.
2. V. K. Sikka, M. K. Booker and C. R. Brinkman, ORNL-5285, 1977, doi 10.2172/7087796.
3. V. K. Sikka, H. E. McCoy, M. K. Booker and C. R. Brinkman, J. Pressure Vessel Technol. 97, 1975,
   243–251, doi 10.1115/1.3454303.
4. H. E. McCoy, ORNL/TM-12429.
5. R. L. Klueh, CONF-740606-9.
6. T. Asayama and Y. Tachibana, DOE/ID14712-5.
7. C. R. Brinkman, ORNL/TM-10504. The full references of [2] to [7] are in
   [`references.bib`](../creep-data/references.bib).
8. V. K. Sikka, A. J. Moorhead and C. R. Brinkman, Influence of small amounts of niobium on mechanical
   and corrosion properties of Type 304 stainless steel, ASTM, 1979, 69–102, doi 10.1520/STP38354S
   (abstract).
9. K. Sawada et al., Effect of initial microstructure on creep strength of ASME Grade T91 steel, ISIJ
   Int. 60, 2020, 382–391, doi 10.2355/isijinternational.ISIJINT-2019-358.
10. G. A. Webster, R. A. Ainsworth, High Temperature Component Life Assessment, Chapman & Hall, London,
    1994.
11. M. Evans, Materials 10, 2017, 1190, doi 10.3390/ma10101190.
12. W.-G. Kim et al., Korean J. Met. Mater. 49, 2011, 275–280, doi 10.3365/KJMM.2011.49.4.275.
13. R. W. Swindeman, ORNL-5565, p. 9.
