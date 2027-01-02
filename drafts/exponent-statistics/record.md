# Dependence of the creep exponent on composition, heat treatment and strength

This is the record of the work, with its methods and evaluations. The [textbook](../textbook/README.md) presents
the results. A later change of the textbook is not repeated here.

**Draft.** Not a paper of the series. The theorems are proved in Lean 4. The corrected version has not been
reviewed again.

Statistical analysis of <!-- =heats -->122<!-- = --> heats and <!-- =tests -->2,130<!-- = --> creep and creep-rupture tests of 2.25Cr, 9Cr and
12Cr steels and Type 304 stainless steel. The creep exponent is the slope of the logarithm of the creep
rate, or of the reciprocal life, against the logarithm of the stress. The analysis separates three causes
of a difference in exponent between two tests: the stress and the temperature, the strength of the heat,
and a property of the heat that neither of these describes.

The plan with the statements, the model and the criteria P19 to P23 was written before the exponents were
computed ([plan.md](plan.md)). The tests of single parameters and of one strength were replaced after the
results were known, the heat constants were correlated in P19 and P20 after an independent review, and the
test with free constants of each heat was added after a second one. All changes are listed
[below](#changes-to-the-plan). The steps from the assumptions to each conclusion are
proved in Lean. [`assumptions.md`](assumptions.md) lists the assumptions, the theorem and the remaining
restriction for every conclusion.

## Principal results

The four larger groups are the 2.25Cr, 9Cr and 12Cr steels (lives) and Type 304 at 593 °C (creep rates).
A p value is that of the test named beside it. The conditions of each test are stated under
[Theorems](#statistical-inference).

1. **Stress and temperature.** Within each of the four larger groups the exponent of the regression varies
   between tests by a factor of <!-- =ratio -->2 to 8<!-- = --> (5 % to 95 % quantiles). A cubic polynomial of stress and
   temperature accounts for <!-- =share -->63 to 78<!-- = --> % of the variance of its logarithm in the tests evaluated, and one of
   life (or creep rate) and temperature for <!-- =lifeshare -->61 to 82<!-- = --> %. The heats were tested at different stresses.
   These shares can therefore contain a part that is due to the heats, and the remainder is not the share
   of the heats.
2. **One factor for each heat, the same at all temperatures.** Heats that differ only by a factor on
   strength, constant in time, have equal exponents at equal life. Heats that differ only by a factor on
   time have equal exponents at equal stress (Theorems 1 and 2). Each heat also has an activation energy of
   its own.
   - *Free constants for each heat.* Least squares with free constants for each heat reject both
     descriptions in each of the four larger groups (p ≤ <!-- =pfsmax -->0.005<!-- = -->). If the scatter has Student's t
     distribution, the factor on strength is not rejected for the 2.25Cr steels (p = <!-- =pf2sheavy -->0.015<!-- = -->), and
     all other results remain. This test was not in the plan. It
     assumes a polynomial as the common curve, independent and normally distributed scatter with one
     standard deviation, and tests that were not selected by their lives. It assumes nothing on the
     distribution of the constants of the heats. The limit is an approximation, because the simulated lives
     have the estimated constants.
   - *Exact test, factor on strength.* It is rejected for the 2.25Cr (p = <!-- =p2hs -->0.001<!-- = -->), 9Cr (p = <!-- =p9hs -->0.002<!-- = -->) and 12Cr steels (p
     = <!-- =p12hs -->0.001<!-- = -->). For the 2.25Cr and 12Cr steels this holds for each of the five forms of the curve and of the
     scatter. For the 9Cr steels it does not hold for the curve with more terms (p = <!-- =p9hsmore -->1.000<!-- = -->) and for scatter with
     Student's t distribution (p = <!-- =p9hsheavy -->0.014<!-- = -->).
   - *Exact test, factor on time.* It is rejected for the 2.25Cr (p = <!-- =p2ht -->0.001<!-- = -->), 9Cr (p = <!-- =p9ht -->0.001<!-- = -->) and 12Cr steels (p =
     <!-- =p12ht -->0.001<!-- = -->) and for Type 304 (p = <!-- =p304tt -->0.001<!-- = -->). For the 9Cr steels it is not rejected with the curve of more terms (p
     = <!-- =p9htmore -->0.095<!-- = -->).
   - *Exact test, Type 304.* A factor on strength is not rejected (p = <!-- =p304ts -->0.294<!-- = -->). If the exponents of the heats
     differ at equal creep rate with a standard deviation of 15, 30 or 50 %, the test rejects it in
     <!-- =w304ts -->0 / 31 / 82<!-- = --> % of the cases. It gives no information on differences of the size that the regression
     finds, <!-- =db304 -->16<!-- = --> %.
   - *Missing long tests.* The source of the lives contains ruptured tests only, so that the condition of an
     unselected sample is not met for the 2.25Cr, 9Cr and 12Cr steels, and the level of 1 % does not hold.
     If every life is observed only because it is below the longest one of its heat, or of its heat at its
     temperature, the exact test rejects a true description in up to <!-- =rselmost -->100<!-- = --> % of the cases. With free
     constants both descriptions are rejected also with the values that were simulated under either
     assumption (p ≤ <!-- =pselsmax -->0.010<!-- = -->). This is no proof for other rules by which tests were stopped.
3. **Factor on strength with a value for each temperature.** The exact test rejects it for the 2.25Cr steels
   (p = <!-- =p2ts -->0.001<!-- = -->, and at most <!-- =p2tsmax -->0.002<!-- = --> for the other forms). With the planned curve and a strength ratio of up to <!-- =strongest -->10<!-- = --> it is not rejected for the
   12Cr steels (p = <!-- =p12ts -->0.050<!-- = -->) and the 9Cr steels (p = <!-- =p9ts -->1.000<!-- = -->). With standard deviations of the exponents of 15,
   30 and 50 % the test rejects it in <!-- =w12ts -->1 / 14 / 37<!-- = --> % of the cases in the 12Cr group and in <!-- =w9ts -->0 / 0 / 1<!-- = --> % in the
   9Cr group. By the definition under [Power](#power) the test gives no information on such differences in
   either group. For the 12Cr steels it is rejected with a strength ratio of up to 5 (p = <!-- =p12tsfive -->0.005<!-- = -->) and with fewer
   terms (p = <!-- =p12tsfewer -->0.001<!-- = -->). A factor on time with a value for each temperature is rejected for the 2.25Cr (p = <!-- =p2tt -->0.001<!-- = -->) and
   12Cr steels (p = <!-- =p12tt -->0.001<!-- = -->), and with the planned curve not for the 9Cr steels (p = <!-- =p9tt -->0.198<!-- = -->).
4. **Both factors together.** A factor on strength together with a factor on time and an activation energy
   of each heat.
   - *Free constants for each heat.* The description is rejected for the 2.25Cr, 9Cr and 12Cr steels (p ≤
     <!-- =pfbmax -->0.005<!-- = -->), also with a curve of one degree more (p = <!-- =pf2bmore -->0.005<!-- = -->, <!-- =pf9bmore -->0.005<!-- = --> and <!-- =pf12bmore -->0.005<!-- = -->). Under the assumptions named in
     result 2 it follows, at the level of 1 % for each group, that at least one further quantity differs
     between the heats.
   - *Type 304.* The value of the data is <!-- =qf304b -->38<!-- = --> and the limit <!-- =lf304b -->26<!-- = --> (p = <!-- =pf304b -->0.005<!-- = -->) with the planned degree of the
     curve, <!-- =degree304 -->3<!-- = -->. With one degree more it is <!-- =qf304bmore -->29<!-- = --> against <!-- =lf304bmore -->38<!-- = --> (p = <!-- =pf304bmore -->0.020<!-- = -->), and
     with a scatter of Student's t distribution p = <!-- =pf304bheavy -->0.020<!-- = -->. The result depends on the degree of the curve
     and on the distribution of the scatter, and a further quantity is not established for Type 304.
   - *Normally distributed constants (P20).* With independent constants, as planned, P20 rejects the
     description for the 2.25Cr (p = <!-- =pi2 -->0.005<!-- = -->), 9Cr (p = <!-- =pi9 -->0.005<!-- = -->) and 12Cr steels (p = <!-- =pi12 -->0.005<!-- = -->) and for Type 304 (p =
     <!-- =pi304 -->0.005<!-- = -->). With correlated constants it does so as well (p = <!-- =pj2 -->0.005<!-- = -->, <!-- =pj9 -->0.005<!-- = -->, <!-- =pj12 -->0.005<!-- = --> and <!-- =pj304 -->0.005<!-- = -->). For
     Type 304 both hold also with one degree more (p = <!-- =pi304more -->0.005<!-- = --> and <!-- =pj304more -->0.005<!-- = -->). The correlation was
     introduced when the results were known, because the result with independent constants depends on the
     arbitrary reference stress (`otherReferenceDiffers`).
   - *Exact test.* It needs no assumption on the constants of the heats. It confirms the rejection for the
     2.25Cr steels (p = <!-- =p2hb -->0.001<!-- = -->, and at most <!-- =p2hbmax -->0.001<!-- = --> for the other forms). For the 12Cr steels it does so with the
     planned curve (p = <!-- =p12hb -->0.001<!-- = -->), and not with fewer terms (p = <!-- =p12hbfewer -->0.509<!-- = -->) or more terms (p = <!-- =p12hbmore -->0.430<!-- = -->).
     For the 9Cr steels it does not reject the description (p = <!-- =p9hb -->1.000<!-- = -->), and its power is low
     (<!-- =w9hb -->0 / 6 / 34<!-- = --> % for standard deviations of 15 / 30 / 50 %). The rejection for this group rests on the
     test with free constants and on P20.
     If both factors are free at each temperature, the test gives no information: even with a standard
     deviation of the exponents of 50 % it rejects in at most <!-- =bothmost -->9<!-- = --> % of the cases in every group.
   - *Missing long tests.* The values of the data are larger than all <!-- =samples -->199<!-- = --> values simulated under either
     assumption of result 2 (p = <!-- =pselbmax -->0.005<!-- = -->).
   - *Grades.* The 9Cr and 12Cr groups contain <!-- =grades9 -->11<!-- = --> and <!-- =grades12 -->6<!-- = --> grades, which are classes of composition. The classes
     with at least 8 heats were tested by themselves, and so were the heats with a composition within the ranges of Grade 91. Within 9Cr-1Mo-V steel (<!-- =heatsV -->14<!-- = --> heats, at least 0.1 %
     V) the test with free constants rejects the description (p ≤ <!-- =uVb -->0.005<!-- = -->), and the exact test does not
     (p = <!-- =xVb -->0.959<!-- = -->). Within 12Cr steel without Mo, V and W (<!-- =heatsC -->9<!-- = --> heats) both tests reject it (p ≤ <!-- =uCb -->0.005<!-- = --> and p =
     <!-- =xCb -->0.001<!-- = -->), the exact test not with more terms (p = <!-- =xmoreCb -->0.967<!-- = -->). Within 9Cr-1Mo steel without this content of V
     (<!-- =heatsP -->8<!-- = --> heats) neither test rejects it, and one factor on time alone is not rejected either (p = <!-- =uminPt -->0.165<!-- = --> to
     <!-- =uPt -->0.240<!-- = -->). With free constants this last test rejects it in <!-- =zPt -->100 / 100 / 100<!-- = --> % of the cases if the exponents at equal
     stress have a standard deviation of 15 / 30 / 50 %, and in <!-- =zsPt -->61 / 97<!-- = --> % for 5 / 10 %. Within the ranges of composition of Grade 91
     (<!-- =heatsG -->9<!-- = --> heats) a further quantity is not established: with free constants both factors together are rejected as
     planned (p = <!-- =plannedGb -->0.010<!-- = -->) and not with one degree more (p = <!-- =degreeGb -->0.045<!-- = -->). The exact test does not reject them (p = <!-- =xGb -->0.955<!-- = -->).
   - The data do not show what the quantity is. A strength ratio that depends on temperature, a decrease of
     strength with time, a second mechanism of deformation, a threshold stress and damage are possible.
5. **Better single factor (P19).** With correlated constants and an activation energy for each heat, a
   factor on strength describes the 2.25Cr and 12Cr steels better than a factor on time, and a factor on
   time describes the 9Cr steels better, in each of the four variants (differences of AICc of <!-- =ninegap -->41 to 59<!-- = -->). For the
   9Cr steels this is the reverse of the planned comparison, which has independent constants and no
   activation energy and gives a difference of <!-- =nineplan -->69<!-- = --> in favour of a factor on strength. For Type 304 the two are
   not distinguished.
6. **Exponent at equal life.** In the regression model heats of equal life at the reference temperature
   differ in exponent, with an estimated standard deviation of <!-- =db2 -->9<!-- = --> % (2.25Cr), <!-- =db9 -->21<!-- = --> % (9Cr), <!-- =db12 -->30<!-- = --> % (12Cr) and <!-- =db304 -->16<!-- = --> % (Type
   304, equal creep rate). Equal exponents are rejected under the assumptions of result 2. At other temperatures the model compares heats at equal reduced stress, and this is equal
   life only for heats with q = 0.
7. **Single parameters.** The test compares only compositions of the same grade. An association is
   established for two parameters, both in Type 304 and both with strength: the tensile strength at 593 °C
   (<!-- =UTS -->+10<!-- = --> % for one standard deviation, p ≤ <!-- =pUTS -->0.0006<!-- = -->) and the niobium content (<!-- =Nb -->+10<!-- = --> %, p ≤ <!-- =pNb -->0.001<!-- = -->). The two are correlated with
   each other (correlation coefficient <!-- =corNb -->0.59<!-- = -->), and the test does not separate them. It does not show a cause.
   For the 2.25Cr, 9Cr and 12Cr steels no association of a single parameter with strength or exponent is
   established, and for Type 304 none with the exponent. Vanadium, molybdenum and tungsten define the grades
   of the 9Cr and 12Cr steels, by a rule that was set after the results were known. They cannot be examined
   with this test. The same holds for nitrogen, the normalising temperature, Mo + W/2 and the nitrogen bound
   by V and Nb in both groups, for cobalt in the 9Cr steels, and for carbon and C + N in the 12Cr steels
   (table under [P21](#association-of-single-parameters-within-the-grades-p21)). A parameter that cannot be
   examined in every variant is not called established either.
8. **Prediction of strength.** For a composition left out of the regression on the parameters, composition and
   heat treatment predict <!-- =s9 -->73<!-- = --> % (9Cr) and <!-- =s12 -->88<!-- = --> % (12Cr) of the mean squared departure of the
   strength at the reference temperature from the mean of the other compositions. For Type 304 composition,
   grain size and tensile strength at 593 °C predict <!-- =s304 -->69<!-- = --> %, and composition alone <!-- =s304alone -->50<!-- = --> %. The tests of the
   composition that is left out remain in the fit of the creep curves. The mean of the other compositions of the same grade
   alone predicts <!-- =g9 -->73<!-- = --> and <!-- =g12 -->79<!-- = --> % in the 9Cr and 12Cr groups. Depending on the variant, this is <!-- =g9all -->68 to 73<!-- = --> % against
   <!-- =s9all -->72 to 91<!-- = --> % for all parameters in the 9Cr steels, and <!-- =g12all -->77 to 79<!-- = --> % against <!-- =s12all -->84 to 88<!-- = --> % in the 12Cr steels. If a whole grade is left out, <!-- =o9 -->57<!-- = --> and <!-- =o12 -->20<!-- = --> % of the
   departure from the mean of the other grades are predicted. For the <!-- =n2 -->15<!-- = --> compositions of 2.25Cr steels the
   fraction is at most <!-- =none2 -->12<!-- = --> % in every variant, for the strength and for the exponents.
   Within single grades all parameters predict <!-- =fpsV -->8<!-- = --> % (9Cr-1Mo-V), <!-- =fpsP -->77<!-- = --> % (9Cr-1Mo) and <!-- =fpsC -->33<!-- = --> % (12Cr without Mo, V and W) of the
   squared departure of the strength, and nothing for the heats with a composition within the ranges of Grade 91 (fraction <!-- =fsG -->−0.11<!-- = -->).
   Most of the predicted fraction of the 9Cr and 12Cr groups is due to differences between the grades.
9. **Prediction of the exponent at equal life.** The same parameters predict <!-- =b9all -->45 to 74<!-- = --> % (9Cr),
   <!-- =b12all -->19 to 73<!-- = --> % (12Cr) and <!-- =b304all -->69 to 70<!-- = --> % (Type 304, equal creep rate) of the mean squared departure of the estimated
   exponents from the mean of the other compositions, depending on the variant of the evaluation. For Type 304
   composition alone predicts <!-- =b304alone -->53<!-- = --> %. The parameters predict <!-- =ob9 -->23<!-- = -->
   (9Cr) and <!-- =ob12 -->50<!-- = --> % (12Cr) of the departure from the mean of the other grades if a whole grade is left out. Within single grades the
   fractions are <!-- =fbV -->−0.07<!-- = --> (9Cr-1Mo-V), <!-- =fbP -->0.46<!-- = --> (9Cr-1Mo), <!-- =fbC -->−0.04<!-- = --> (12Cr without Mo, V and W) and <!-- =fbG -->−0.05<!-- = --> (Grade 91).
10. **Basis of comparison.** A heat can have a higher exponent than the average heat at equal life and a
    lower one at equal stress (T6). A statement on the exponent of a heat therefore needs the quantity that
    is held equal.

## Definitions

- **Stress** σ, MPa. **Reference stress** σ₀: the geometric mean of the stresses of a group, <!-- =r2 -->117<!-- = --> MPa
  (2.25Cr), <!-- =r9 -->123<!-- = --> MPa (9Cr), <!-- =r12 -->160<!-- = --> MPa (12Cr) and <!-- =r304 -->197<!-- = --> MPa (Type 304). **Temperature** T, K.
  **Reference temperature**: the reciprocal of the mean of 1/T in the group.
- **Time to rupture** t, h. **Minimum creep rate** ε̇ᶜ, % per hour. The two are evaluated separately and
  not mixed.
- **Creep exponent** n: − ∂ ln t / ∂ ln σ at constant temperature, or ∂ ln ε̇ᶜ / ∂ ln σ with the minimum
  creep rate.
- **Strength of a heat**: the ratio of the stress at which the heat has a given life to the stress at which
  the average heat of the group has the same life, at the same temperature. It is a ratio without dimension,
  and it can depend on the life and on the temperature. The tables give it at the reference temperature and
  at the life that the average heat has at the reference stress.
- **Factor on strength**: a strength ratio that is the same at every life.
- **Factor on time**: a ratio of lives that is the same at every stress.
- **Exponent at equal stress, at equal life**: the exponents of two heats compared at the same stress,
  or at the stresses that give both heats the same life.
- **Heat**: for the lives, one composition with one heat treatment. For the creep rates, one melt. About half of the
  heats of Type 304 contain tests in the as-received and in the reannealed condition. **Composition**: all heats
  with the same chemical analysis.
- **Grade**: in the 9Cr and 12Cr groups the compositions with the same answer to "at least 0.1 % V", the same
  molybdenum content rounded to 1 %, and the same range of tungsten (below 0.5 %, 0.5 to 1.4 %, above). The
  2.25Cr group and Type 304 are one grade each.
- **Predicted fraction**: 1 − (sum of the squared errors of prediction)/(sum of the squared departures from
  a reference), both weighted with the errors of the estimates. The reference is the mean of the other
  compositions.

## Theorems

The theorems on two heats are proved in [`HeatFactors.lean`](HeatFactors.lean) and the steps of the
statistics in [`StatisticalInference.lean`](StatisticalInference.lean), both without additional axioms.
"Theorem 1" to "Theorem 5" are those of the first file, T1 to T25 those of the second.

### Two heats

They are stated for the creep rate at one temperature. For the life, 1/t replaces ε̇ᶜ.

1. **Factor on time.** On an interval of stress, the exponents of two heats are equal at equal stress if
   and only if their creep rates differ by one factor. (Condition: both rates are differentiable.)
2. **Factor on strength.** On an interval of creep rate that both heats reach, the exponents are equal
   at equal rate if and only if the stresses for equal rate differ by one factor. (Conditions: the
   stress is a continuous function of the rate, and the exponents exist and are not zero.)
3. **Both descriptions at once.** If the exponent does not decrease with stress, and a factor on strength
   above or below 1 leaves the exponent at equal stress unchanged on an interval of ln σ at least as long as
   the magnitude of the logarithm of the factor, then the exponent is the same at all stresses of the
   interval. Without the first condition the statement is false: an exponent that is periodic in ln σ is a
   counterexample.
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

- **Sign of a difference (T6).** There are curves and heats for which the exponent of the heat is higher
  than that of the average heat at equal life and lower at equal stress.
- **Permutation within the grades (T22).** Conditions: the estimates do not depend on the order in which the
  compositions are numbered, and the permutations are drawn with equal probability from those that leave
  every composition in its grade. Let N be a set of examined parameters, such that an exchange of the tests between
  compositions of one grade does not change the joint distribution of the tests and of the parameters in N.
  Then the probability that the program finds p ≤ α for any parameter in N is at most α. A parameter that is
  correlated within a grade with one that determines the values does not belong to N, although it may have
  no effect of its own. The grades may differ from each other in any way. With a single grade this is the
  permutation between all compositions (T10).
- **Several groups and quantities (T11).** For F pairs of group and quantity the probability of any
  declaration for a parameter in N is at most F α. The further criteria, and the demand that every variant
  meets them, do not increase it.
- **One strength for each heat (T23, T24).** Conditions: ln t is a polynomial of the reduced stress and of
  1/T with given terms and constants common to all heats, plus terms with constants of the heat, plus
  scatter. With a term uᵃzᵇ, where u is the logarithm of the reduced stress and z the variable of 1/T, the
  curve also has the terms uⁱzᵇ with all powers i below a and the same b. The terms with constants of the
  heat are terms of the curve. The tests that enter were not selected by
  their lives. The scatter of the tests has one unknown standard deviation and otherwise the distribution of
  the simulated scatter. The observed and the simulated scatter are independent. The strengths of two heats
  differ by a factor of at most <!-- =strongest -->10<!-- = -->. Then the probability that the program finds p ≤ α is at most α. Nothing
  is assumed on the other constants of the heats or on the distribution of the strengths, and none of them
  has to be known. If the constants of the curve are common to one temperature only, they may differ between
  temperatures in any way. For a factor on time alone the strengths are equal, and the bound of 10 is not
  needed.
- **Simulated limit (T12, T13, T25).** Conditions: the heats have no exponent of their own. The common curve
  is known, and the constants of the heats and the scatter have the known joint distribution from which the
  simulated data are drawn. Within a set of data they can be correlated in any way, and they can be fixed
  numbers. The observed and the simulated value are the same function of the data, which can be any function.
  Then number <!-- =rank -->2<!-- = --> of the <!-- =samples -->199<!-- = --> simulated values in decreasing order is exceeded with a probability of at most
  <!-- =rank -->2<!-- = -->/<!-- =samplesone -->200<!-- = --> = 1 %. T25 covers a factor on time, a factor on strength, and both.
- **Reference stress (`otherReference`, `otherReferenceDiffers`).** A change of the reference stress by the factor eᵇ changes the constant m
  of a heat to m − b d/(1 + d) and leaves its life and its exponent unchanged, if d ≠ −1. Two heats with
  m = 0 and different d therefore have different m after the change. Constants m and d that are
  independent for one reference stress are in general not independent for another.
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
| 304 at 593 °C, rate | 17 | 17 | 167 | 593 | 35 to 345 | 7.3 to 16.4 (12.0) | 72 % | 61 % | 0.38 (0.31) |
| 2.25Cr-1Mo, rate | 8 | 8 | 174 | 454 to 649 | 21 to 545 | 1.7 to 12.8 (9.3) | 92 % | 78 % | 0.97 (0.98) |
| modified 9Cr-1Mo, rate | 9 | 9 | 161 | 427 to 650 | 74 to 436 | 0.8 to 32.9 (16.2) | 64 % | 79 % | 0.70 (0.36) |
<!-- /groups -->

The lives of the 2.25Cr, 9Cr and 12Cr steels are those of the compilation of Brun and Yoshida [1]. The
creep rates are those of the collection [creep-data](../creep-data), from [2] to [7]. The exponent is that
of the regression at the stress and temperature of each test. The last column compares the scatter of the
regression with that of repeated tests of one heat at one stress and temperature.

## Method

### Regression

The logarithm of the life is a polynomial of the reduced stress and the temperature, common to all heats of
a group, with up to four constants for each heat: a factor on time k, a factor on strength m, a departure of
the activation energy q, and a relative departure of the exponent d. This is a nonlinear mixed-effects
regression. The heat constants are normally distributed with a general covariance, so that the constants of
one heat can be correlated, and the covariance is estimated by maximum likelihood ([`model.py`](model.py)).
The heats are taken as independent of each other. This holds for the estimates of this regression and for the comparisons of P19 and P20, and not for the
tests with free constants.

- In the model with m, q and d, d is the relative difference of the exponent from that of the average heat
  at equal life, at the reference temperature (T1). m is the logarithm of the strength at the reference
  temperature and at the life that the average heat has at the reference stress (T2). These are the
  "exponent at equal life" and the "strength" of the tables.
- In the model with k, q and d, d is the relative difference of the exponent at the reference stress. This
  is the "exponent at equal stress" of the tables. At another stress σ the difference is about
  d (1 + ln(σ/σ₀) n′/n), where n is the common exponent and n′ its change per unit of ln σ (T4). Within 90 %
  of the tests of a group the factor beside d has a lower limit of <!-- =reduced -->−0.9 to 0.8<!-- = -->, depending on the group,
  and in the ferritic groups an upper limit of <!-- =amplified -->2.0 to 2.6<!-- = -->. It is negative for up to <!-- =opposite -->9<!-- = --> % of the
  tests, so that the difference then has the opposite sign.

### Tests of an exponent for each heat

Three descriptions without an exponent of the heat are compared with the same description and a free d: a
factor on time with k and q, a factor on strength with m and q, and both with k, m and q. By Theorems 1 and
2 the first is the hypothesis of equal exponents at equal stress, and the second that of equal exponents at
equal life. For tests at several temperatures the equal life is that at the reference temperature, and at
any temperature for heats with q = 0. At a single temperature q is left out.

**Free constants for each heat** ([`separate.py`](separate.py)). The constants of each heat are free numbers
without a distribution. The smallest sum of squares is SS₀ without an exponent of the heats and SS_d with
it. The test quantity is

  λ = N ln(SS₀/SS_d)

with the number of tests N. The constants k and q and the common curve are eliminated by linear least
squares in every step of the search for m and d. The search begins at several places and is repeated from
the best place of each heat on a grid. For the data it is repeated with new first values until three rounds
give no gain. Two sequences of random numbers gave the same value for each single factor in the four larger
groups. The limit comes from <!-- =samples -->199<!-- = --> sets of lives that are simulated from the fit without d, with the scatter
SS₀/(degrees of freedom). The observed and the simulated lives are treated by the same function, which begins
at the same places. A minimum that the search misses changes the value, and this cannot be excluded.

**Normally distributed constants (P20)** ([`mixed.py`](mixed.py)). This is the planned test, for both
factors. The constants of a heat are normally distributed, and the likelihood is integrated over them. The
integral over k and q is exact, and that over m and d is computed by quadrature about the most probable
values of each heat. A heat can have more than one probable value, because a curve of the fourth degree can
fit its few tests in more than one way, and the largest is searched on a grid. The fit with d and the fit
without d begin at each other until neither improves. For the data the search is repeated from 24 random
first places until these give no gain. That the largest likelihood is found is not proved. The test quantity
is twice the gain of the logarithm of the likelihood by d, and it is the same function of the observed and of
the simulated lives. The limit comes from <!-- =samples -->199<!-- = --> sets of lives that are simulated from
the fit without d. The constants are independent, as planned, or have a general covariance.

**Missing long tests** ([`selection.py`](selection.py)). A test that was stopped before rupture is missing
in the source of the lives, and the time at which it was stopped is not known. Lives are therefore simulated
under the condition that each is below a time c. For c two assumptions are compared: the longest life of the
heat, and the longest life of the heat at the temperature. In the second the longest test of every series is
at its limit, which is an extreme case. The constants of the description under test are those of largest
likelihood under the same condition. The two tests are then applied to these lives like to the data.

### Exact test of one strength

The heats are compared in pairs. The program determines the smallest sum of squares about one curve for both
heats, over all ratios of their strengths up to a factor of <!-- =strongest -->10<!-- = -->. SS_p is the sum over all pairs, with each heat
counted once. SS_s is the sum of squares about a separate curve of the same form for each heat. The limit of
SS_p/SS_s comes from <!-- =scatter -->999<!-- = --> sets of simulated scatter. Two heats at a time have a single unknown ratio, so that the
smallest sum is found on a grid with a step of <!-- =step -->0.02<!-- = --> in ln strength, followed by a local search, and does not
depend on a starting point. With a step of <!-- =fine -->0.005<!-- = --> the ratios change by less than <!-- =gridmost -->10⁻¹⁰<!-- = --> and the p values do not
change.

Three descriptions are tested: a factor on strength alone, a factor on time alone, and both. For a factor
on time alone the ratio of the strengths is 1, in the data and in the simulated scatter. Two kinds of unit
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

### Power

A description that is not rejected is supported only if the test would reject it in the presence of a
difference that matters. The power is therefore computed for each test with free constants that does not
reject, and for all exact tests with the planned curve. For the exact test with fewer or more terms, with the
lives from 100 h and with the heats from 12 tests it is not known. Lives are simulated at the stresses and temperatures of the data from
the fit of the description under test. The exponents of the heats at equal reduced stress are 1 + d times the
common one, with d independent of the other constants. 1 + d has a log-normal distribution with the mean 1 and a standard
deviation of 15, 30 or 50 %. With a factor on strength this is the spread of the exponents at equal life,
with a factor on time that at equal stress. Beyond the reduced stresses of the data the curve is continued
with its tangent. For the exact test the scatter is that about separate curves of the heats, which the test
itself uses. The larger scatter about the common curve of the regression is used for comparison. The power is
the fraction of the simulated groups in which p ≤ 0.01, from <!-- =repeats -->400<!-- = --> groups for the exact test and <!-- =samples -->199<!-- = --> for
a test with free constants. Its standard error is at most <!-- =powererror -->3.6<!-- = --> percentage points. A test
with a power below 50 % at a given spread is said to give **no information** on this spread.

### Association of single parameters

The strength and the exponents are related to the parameters on the level of the compositions, with the
error of each estimate ([`heatstats.py`](heatstats.py)). The number of independent cases is the number of
compositions and not the number of tests.

- The values and the parameters are compared with the mean of their grade, and the parameters are permuted
  within the grades only, in <!-- =draws -->5,000<!-- = --> random permutations. The p value refers to the largest t value of all
  parameters examined.
- A parameter is examined if its standard deviation within the grades is at least <!-- =within -->50<!-- = --> % of that in the
  whole group. Otherwise the data hardly separate it from the grade, and it **cannot be examined**.
- The **criteria** are p ≤ <!-- =level -->0.05<!-- = -->, and a decrease of the error of prediction for compositions left out by at
  least <!-- =gain -->5<!-- = --> % against the mean of the other compositions of the grade.
- An association is **established** if it meets the criteria with p ≤ <!-- =level -->0.05<!-- = -->/<!-- =families -->15<!-- = --> = <!-- =strict -->0.0033<!-- = --> as planned and in
  every planned variant that can be evaluated. <!-- =families -->15<!-- = --> is the number of pairs of group and quantity: five groups
  with measured parameters and three quantities. The probability that the study declares any parameter that
  is not related to the values within a grade, in the sense of T22, is then at most 5 % (T11).
- The planned variants are: lives from 100 h only, a polynomial of one degree more, and heats with at
  least 12 tests only. For the creep rates the first does not apply, and the last leaves <!-- =few304 -->2<!-- = --> heats of
  Type 304.

This test replaces the planned permutation between all compositions. The planned test assumes that the
compositions of a group are exchangeable. If the values depend on the grade and on no parameter, it declares
a parameter too often:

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

### Factor on time and factor on strength (P19)

<!-- single -->
| Group | As planned | With an activation energy for each heat | The same with correlated constants | The same, all variants | Better single factor with correlated constants |
| --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | −152 | −55 | −49 | −62 to −13 | strength |
| 9Cr, life | −69 | −4 | 41 | 41 to 59 | time |
| 12Cr, life | −121 | −98 | −89 | −89 to −69 | strength |
| 304 at 593 °C, rate | −6 | −6 | −6 | −6 to −5 | not distinguished |
| 2.25Cr-1Mo, rate | −4 | −6 | −3 | −6 to −3 | not distinguished |
| modified 9Cr-1Mo, rate | −27 | −25 | −21 | −22 to −3 | strength |
<!-- /single -->

The table gives the difference of the information criterion AICc of the regression with normally distributed
constants, a factor on strength minus a factor on time. The first column is the comparison of the plan, with
one factor for each heat and nothing else. A difference of more than 10 is a convention of the plan and has
no probability (T21).

- With correlated constants a factor on strength is the better single description in <!-- =nstrength -->3<!-- = --> of <!-- =ngroups -->6<!-- = --> groups, and a factor
  on time in <!-- =ntime -->1<!-- = -->.
- In the 9Cr group the order of the two factors depends on the model. A factor on strength is better in the
  planned comparison, by <!-- =nineplan -->69<!-- = -->. With an activation energy for each heat and independent constants the difference
  is <!-- =ninebefore -->−4<!-- = -->. With correlated constants a factor on time is better in <!-- =nninetime -->4<!-- = --> of 4 variants, by <!-- =ninegap -->41 to 59<!-- = -->.

### Exponent for each heat (P20 and tests with free constants)

<!-- descriptions -->
| Group | Degrees of freedom of the three descriptions | One factor on time | One factor on strength | Both factors | Both factors, normally distributed constants, independent (P20 as planned) | The same with correlated constants |
| --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | 372, 372 and 358 | 111.6 (30.4), p = 0.005 | 55.8 (37.7), p = 0.005 | 115.2 (36.8), p = 0.005 | 67.3 (3.3), p = 0.005 | 90.2 (15.1), p = 0.005 |
| 9Cr, life | 609, 609 and 564 | 390.4 (91.5), p = 0.005 | 485.2 (82.9), p = 0.005 | 297.3 (121.8), p = 0.005 | 7.5 (4.8), p = 0.005 | 107.2 (12.6), p = 0.005 |
| 12Cr, life | 447, 447 and 421 | 283.9 (56.2), p = 0.005 | 285.8 (58.2), p = 0.005 | 209.9 (64.5), p = 0.005 | 53.2 (2.8), p = 0.005 | 110.9 (11.2), p = 0.005 |
| 304 at 593 °C, rate | 147, 147 and 131 | 99.5 (36.9), p = 0.005 | 92.0 (37.1), p = 0.005 | 37.6 (25.9), p = 0.005 | 41.4 (2.0), p = 0.005 | 25.1 (9.9), p = 0.005 |
| 2.25Cr-1Mo, rate | 153, 153 and 146 | 11.7 (21.2), p = 0.240 | 15.0 (24.2), p = 0.085 | 7.8 (25.7), p = 0.480 | 2.5 (5.0), p = 0.030 | 14.5 (10.6), p = 0.005 |
| modified 9Cr-1Mo, rate | 135, 135 and 127 | 80.3 (23.9), p = 0.005 | 44.5 (39.9), p = 0.010 | 35.5 (30.0), p = 0.010 | 0.7 (5.0), p = 0.160 | 39.5 (14.1), p = 0.005 |
<!-- /descriptions -->

The columns give the value of the test quantity, in brackets the limit from <!-- =samples -->199<!-- = --> simulations, and the p value. The
smallest possible p value is 1/<!-- =samplesone -->200<!-- = -->. The degrees of freedom are those of the fits without an exponent of the heats.

<!-- freeforms -->
| Group | Description | As planned | Scatter with a t distribution | One degree more | Lives from 100 h | From 12 tests |
| --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | one factor on time | **0.005** | **0.005** | **0.005** |  |  |
| 2.25Cr, life | one factor on strength | **0.005** | 0.015 | **0.005** |  |  |
| 2.25Cr, life | both factors | **0.005** | **0.005** | **0.005** | **0.005** | **0.005** |
| 9Cr, life | one factor on time | **0.005** | **0.005** | **0.005** |  |  |
| 9Cr, life | one factor on strength | **0.005** | **0.005** | **0.005** |  |  |
| 9Cr, life | both factors | **0.005** | **0.005** | **0.005** | **0.005** | **0.005** |
| 12Cr, life | one factor on time | **0.005** | **0.005** | **0.005** |  |  |
| 12Cr, life | one factor on strength | **0.005** | **0.005** | **0.005** |  |  |
| 12Cr, life | both factors | **0.005** | **0.005** | **0.005** | **0.005** | **0.005** |
| 304 at 593 °C, rate | one factor on time | **0.005** | **0.005** | **0.005** |  |  |
| 304 at 593 °C, rate | one factor on strength | **0.005** | **0.005** | **0.005** |  |  |
| 304 at 593 °C, rate | both factors | **0.005** | 0.020 | 0.020 |  | 0.735 |
| 2.25Cr-1Mo, rate | one factor on time | 0.240 | 0.235 | 0.045 |  |  |
| 2.25Cr-1Mo, rate | one factor on strength | 0.085 | 0.100 | 0.095 |  |  |
| 2.25Cr-1Mo, rate | both factors | 0.480 | 0.505 | 0.315 |  | 0.480 |
| modified 9Cr-1Mo, rate | one factor on time | **0.005** | **0.010** | **0.005** |  |  |
| modified 9Cr-1Mo, rate | one factor on strength | **0.010** | **0.005** | **0.005** |  |  |
| modified 9Cr-1Mo, rate | both factors | **0.010** | 0.030 | **0.010** |  | 0.635 |
<!-- /freeforms -->

The table gives the p values of the tests with free constants. **Bold**: rejected. A t distribution with four
degrees of freedom has the same variance as the normal one. An empty cell: not evaluated. Lives
from 100 h are selected by their length, so that this column is a description. The degree of the curve is
chosen again for these lives, and is <!-- =degrees100 -->4, 3 and 3<!-- = --> for the three groups. All heats of the 2.25Cr steels have 12 or more
tests, so that the last column repeats the first one.

- Each single factor is rejected in the four larger groups as planned (p ≤ <!-- =pfsmax -->0.005<!-- = -->).
- Both factors together are rejected for the 2.25Cr, 9Cr and 12Cr steels. The values are <!-- =qfb -->115 to 297<!-- = --> and the limits
  <!-- =lfb -->37 to 122<!-- = -->.
- For Type 304 both factors together give <!-- =qf304b -->38<!-- = --> with the planned degree of the curve (limit <!-- =lf304b -->26<!-- = -->, p = <!-- =pf304b -->0.005<!-- = -->) and
  <!-- =qf304bmore -->29<!-- = --> with one degree more (limit <!-- =lf304bmore -->38<!-- = -->, p = <!-- =pf304bmore -->0.020<!-- = -->). P20 with correlated constants gives <!-- =qj304 -->25<!-- = --> (limit <!-- =lj304 -->10<!-- = -->, p = <!-- =pj304 -->0.005<!-- = -->)
  and <!-- =qj304more -->18<!-- = --> (limit <!-- =lj304more -->11<!-- = -->, p = <!-- =pj304more -->0.005<!-- = -->).
- For the creep rates of 2.25Cr-1Mo steel, <!-- =nr2 -->8<!-- = --> heats, the test with free constants rejects no
  description, and its power for both factors together is low (<!-- =wfr2b -->13 / 41 / 70<!-- = --> %). For modified 9Cr-1Mo steel, <!-- =nm9 -->9<!-- = -->
  heats, it rejects both factors together at the limit of the level (p = <!-- =pfm9b -->0.010<!-- = -->), and not with a t
  distribution of the scatter (p = <!-- =pfm9bheavy -->0.030<!-- = -->). The exact test with one value for all
  temperatures rejects a factor on time for the 2.25Cr-1Mo steel (p = <!-- =pr2ht -->0.006<!-- = -->) and no description for the modified
  9Cr-1Mo steel (p = <!-- =pm9ht -->0.015<!-- = -->, <!-- =pm9hs -->0.998<!-- = --> and <!-- =pm9hb -->1.000<!-- = -->). No conclusion is drawn for the 2.25Cr-1Mo steel. For the
  modified 9Cr-1Mo steel the test with free constants rejects each single factor as planned, with one degree more and
  with a t distribution (p ≤ <!-- =pfm9most -->0.010<!-- = -->). As for Type 304, each factor alone is therefore not sufficient under the
  assumptions of this test, and a further quantity is not established. This steel is Grade 91: the contents of its heats lie
  within the ranges used for the group of lives with this composition, for which one factor on strength is not rejected.

For normally distributed scatter the power of the tests with free constants that do not reject is:

<!-- freepower -->
| Group | Description | Ratio (limit), p value | Rejected, % |
| --- | --- | --- | --- |
| 304 at 593 °C, rate | both factors, one degree more | 29.2 (37.7), p = 0.020 | 35 / 82 / 96 |
| 304 at 593 °C, rate | both factors, from 12 tests | 0.1 (7.5), p = 0.735 | 7 / 18 / 27 |
| 2.25Cr-1Mo, rate | one factor on time | 11.7 (21.2), p = 0.240 | 31 / 79 / 95 |
| 2.25Cr-1Mo, rate | one factor on strength | 15.0 (24.2), p = 0.085 | 27 / 76 / 96 |
| 2.25Cr-1Mo, rate | both factors | 7.8 (25.7), p = 0.480 | 13 / 41 / 70 |
| 2.25Cr-1Mo, rate | one factor on time, one degree more | 17.3 (22.0), p = 0.045 | 48 / 89 / 96 |
| 2.25Cr-1Mo, rate | one factor on strength, one degree more | 15.1 (26.2), p = 0.095 | 40 / 79 / 97 |
| 2.25Cr-1Mo, rate | both factors, one degree more | 12.0 (24.4), p = 0.315 | 21 / 57 / 78 |
| 2.25Cr-1Mo, rate | both factors, from 12 tests | 7.8 (25.7), p = 0.480 | 9 / 40 / 74 |
| modified 9Cr-1Mo, rate | both factors, from 12 tests | 3.5 (21.1), p = 0.635 | 11 / 32 / 51 |
<!-- /freepower -->

The last column gives the percentage of <!-- =samples -->199<!-- = --> simulated groups that the test rejects if the exponents of the
heats have a standard deviation of 15 / 30 / 50 %. A variant without a test that does not reject has no row.

The regression of the estimates uses a linear form of the likelihood. In the planned variant of the four larger
groups twice its logarithm differs from that of the quadrature by at most <!-- =linear -->4.6<!-- = -->, and the standard deviations of
m and d by at most <!-- =linearsd -->5<!-- = --> %. For modified 9Cr-1Mo steel the first difference is up to <!-- =linearm9 -->4.1<!-- = -->. The exponents at the
tests of a group are taken from the converged model with the lowest AICc among those with m and d.

### Lives of which the long ones are missing

<!-- selected -->
| Group | Lives are below the | Description | Free constants: observed ratio | Largest simulated ratio | p value | Exact test: observed ratio | Largest simulated ratio | Simulated groups rejected |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | longest life of the heat | one factor on time | 112 | 55 | **0.005** | 4.50 | 1.38 | 10 % |
| 2.25Cr, life | longest life of the heat | one factor on strength | 56 | 38 | **0.005** | 3.95 | 1.37 | 0 % |
| 2.25Cr, life | longest life of the heat | both factors | 115 | 51 | **0.005** | 2.31 | 1.40 | 0 % |
| 2.25Cr, life | of the heat at the temperature | one factor on time | 112 | 78 | **0.005** | 4.50 | 1.48 | 39 % |
| 2.25Cr, life | of the heat at the temperature | one factor on strength | 56 | 58 | **0.010** | 3.95 | 1.45 | 0 % |
| 2.25Cr, life | of the heat at the temperature | both factors | 115 | 82 | **0.005** | 2.31 | 1.74 | 8 % |
| 9Cr, life | longest life of the heat | one factor on time | 390 | 196 | **0.005** | 2.13 | 1.90 | 46 % |
| 9Cr, life | longest life of the heat | one factor on strength | 485 | 113 | **0.005** | 2.60 | 1.68 | 0 % |
| 9Cr, life | longest life of the heat | both factors | 297 | 149 | **0.005** | 1.59 | 1.60 | 0 % |
| 9Cr, life | of the heat at the temperature | one factor on time | 390 | 209 | **0.005** | 2.13 | 2.28 | 99 % |
| 9Cr, life | of the heat at the temperature | one factor on strength | 485 | 136 | **0.005** | 2.60 | 1.77 | 0 % |
| 9Cr, life | of the heat at the temperature | both factors | 297 | 242 | **0.005** | 1.59 | 1.74 | 0 % |
| 12Cr, life | longest life of the heat | one factor on time | 284 | 129 | **0.005** | 3.79 | 1.78 | 67 % |
| 12Cr, life | longest life of the heat | one factor on strength | 286 | 62 | **0.005** | 3.84 | 1.52 | 0 % |
| 12Cr, life | longest life of the heat | both factors | 210 | 121 | **0.005** | 2.42 | 1.55 | 0 % |
| 12Cr, life | of the heat at the temperature | one factor on time | 284 | 174 | **0.005** | 3.79 | 2.09 | 100 % |
| 12Cr, life | of the heat at the temperature | one factor on strength | 286 | 103 | **0.005** | 3.84 | 1.63 | 0 % |
| 12Cr, life | of the heat at the temperature | both factors | 210 | 182 | **0.005** | 2.42 | 1.68 | 0 % |
<!-- /selected -->

The table gives the values of both tests for the data, and those for lives that are simulated without a
difference between the exponents and under the condition that each life is below the longest one of the heat,
or of the heat at the temperature. The last column is the percentage of the simulated groups that the exact
test rejects with the limit for an unselected sample. Without a selection it is at most 1 %.

- With free constants the value of the data is larger than each of the <!-- =samples -->199<!-- = --> simulated values for both
  factors (p ≤ <!-- =pselbmax -->0.005<!-- = -->) and for the single factors, except for a factor on strength in the 2.25Cr steels, where
  one simulated value is larger (p = <!-- =ps2s -->0.010<!-- = -->).
- The exact test rejects a true description in up to <!-- =rselmost -->100<!-- = --> % of the simulated groups. Its p values for the
  2.25Cr, 9Cr and 12Cr steels are therefore not valid under such a selection, and the comparison with the
  largest simulated ratio replaces them.
- The simulation covers descriptions with one value of each factor for all temperatures. A factor on strength
  with a value for each temperature was not simulated.

### One strength for each heat

<!-- strict -->
| Group | Unit | Units | Pairs | Degrees of freedom | Scatter of ln life or ln rate | One factor on time | One factor on strength | Both factors |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | heat | 15 | 105 | 260 | 0.25 | 4.50 (1.34), p = 0.001 | 3.95 (1.66), p = 0.001 | 2.31 (1.63), p = 0.001 |
| 2.25Cr, life | heat and temperature | 37 | 196 | 90 | 0.16 | 14.03 (2.33), p = 0.001 | 11.14 (3.84), p = 0.001 | 1.62 (3.60), p = 1.000 |
| 9Cr, life | heat | 38 | 703 | 277 | 0.33 | 2.13 (1.67), p = 0.001 | 2.60 (2.36), p = 0.002 | 1.59 (2.28), p = 1.000 |
| 9Cr, life | heat and temperature | 50 | 324 | 92 | 0.37 | 2.16 (2.55), p = 0.198 | 1.99 (4.57), p = 1.000 | 1.42 (4.17), p = 1.000 |
| 12Cr, life | heat | 25 | 300 | 248 | 0.29 | 3.79 (1.56), p = 0.001 | 3.84 (2.11), p = 0.001 | 2.42 (2.06), p = 0.001 |
| 12Cr, life | heat and temperature | 37 | 205 | 75 | 0.22 | 4.69 (2.64), p = 0.001 | 4.09 (4.57), p = 0.050 | 1.86 (4.13), p = 1.000 |
| 304 at 593 °C, rate | heat | 17 | 136 | 116 | 0.35 | 1.40 (1.22), p = 0.001 | 1.42 (1.67), p = 0.294 | 1.09 (1.56), p = 1.000 |
| 2.25Cr-1Mo, rate | heat | 8 | 28 | 118 | 0.87 | 1.37 (1.35), p = 0.006 | 1.33 (1.68), p = 0.699 | 1.19 (1.63), p = 0.981 |
| 2.25Cr-1Mo, rate | heat and temperature | 26 | 36 | 76 | 0.88 | 1.25 (1.73), p = 0.927 | 1.14 (2.80), p = 1.000 | 1.05 (2.51), p = 1.000 |
| modified 9Cr-1Mo, rate | heat | 7 | 21 | 91 | 0.70 | 1.37 (1.38), p = 0.015 | 1.25 (1.85), p = 0.998 | 1.19 (1.82), p = 1.000 |
| modified 9Cr-1Mo, rate | heat and temperature | 13 | 26 | 68 | 0.36 | 1.53 (1.43), p = 0.004 | 1.25 (2.17), p = 1.000 | 1.17 (2.06), p = 1.000 |
<!-- /strict -->

The columns give SS_p/SS_s, in brackets the limit at 1 %, and the p value, for the planned curve and normally
distributed scatter with one standard deviation. Units whose tests do not exceed the number of terms, and
units without a partner at their temperature, do not enter. With a value of each factor for all temperatures
<!-- =pairheats -->110<!-- = --> of the <!-- =heats -->122<!-- = --> heats enter.

<!-- power -->
| Group | Standard deviation of d, estimated | Unit | Scatter | One factor on time | One factor on strength | Both factors |
| --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | 8 % | heat | 0.25 | 100 / 100 / 100 (rejected) | 92 / 100 / 100 (rejected) | 0 / 14 / 48 (rejected) |
|  |  |  | 0.39 | 100 / 100 / 100 | 36 / 98 / 100 | 0 / 4 / 24 |
| 2.25Cr, life | 8 % | heat and temperature | 0.16 | 100 / 100 / 100 (rejected) | 78 / 100 / 100 (rejected) | 0 / 0 / 4 (p = 1.000) |
|  |  |  | 0.39 | 78 / 100 / 100 | 0 / 14 / 40 | 0 / 0 / 0 |
| 9Cr, life | 22 % | heat | 0.33 | 68 / 100 / 100 (rejected) | 0 / 12 / 68 (rejected) | 0 / 6 / 34 (p = 1.000) |
|  |  |  | 0.38 | 49 / 100 / 100 | 0 / 5 / 48 | 0 / 4 / 25 |
| 9Cr, life | 22 % | heat and temperature | 0.37 | 14 / 84 / 98 (p = 0.198) | 0 / 0 / 1 (p = 1.000) | 0 / 0 / 0 (p = 1.000) |
|  |  |  | 0.38 | 12 / 82 / 98 | 0 / 0 / 1 | 0 / 0 / 0 |
| 12Cr, life | 32 % | heat | 0.29 | 96 / 100 / 100 (rejected) | 1 / 66 / 94 (rejected) | 2 / 36 / 72 (rejected) |
|  |  |  | 0.49 | 41 / 99 / 100 | 0 / 15 / 58 | 0 / 6 / 37 |
| 12Cr, life | 32 % | heat and temperature | 0.22 | 96 / 100 / 100 (rejected) | 1 / 14 / 37 (p = 0.050) | 0 / 0 / 6 (p = 1.000) |
|  |  |  | 0.49 | 29 / 89 / 99 | 0 / 0 / 3 | 0 / 0 / 0 |
| 304 at 593 °C, rate | 16 % | heat | 0.35 | 74 / 99 / 100 (rejected) | 0 / 31 / 82 (p = 0.294) | 0 / 1 / 8 (p = 1.000) |
|  |  |  | 0.38 | 65 / 99 / 100 | 0 / 22 / 71 | 0 / 1 / 6 |
| 2.25Cr-1Mo, rate | 16 % | heat | 0.87 | 2 / 22 / 62 (rejected) | 0 / 2 / 14 (p = 0.699) | 0 / 2 / 8 (p = 0.981) |
|  |  |  | 0.97 | 2 / 14 / 52 | 0 / 1 / 9 | 0 / 2 / 6 |
| 2.25Cr-1Mo, rate | 16 % | heat and temperature | 0.88 | 2 / 8 / 33 (p = 0.927) | 0 / 0 / 0 (p = 1.000) | 0 / 0 / 0 (p = 1.000) |
|  |  |  | 0.97 | 2 / 6 / 26 | 0 / 0 / 0 | 0 / 0 / 0 |
| modified 9Cr-1Mo, rate | 17 % | heat | 0.70 | 48 / 88 / 96 (p = 0.015) | 0 / 1 / 8 (p = 0.998) | 0 / 1 / 6 (p = 1.000) |
|  |  |  | 0.70 | 48 / 88 / 96 | 0 / 1 / 8 | 0 / 1 / 6 |
| modified 9Cr-1Mo, rate | 17 % | heat and temperature | 0.36 | 83 / 96 / 98 (rejected) | 0 / 0 / 0 (p = 1.000) | 0 / 0 / 0 (p = 1.000) |
|  |  |  | 0.70 | 35 / 76 / 89 | 0 / 0 / 0 | 0 / 0 / 0 |
<!-- /power -->

The table gives the percentage of <!-- =repeats -->400<!-- = --> simulated groups that the exact test rejects at p ≤ 0.01, if the
exponents of the heats have a standard deviation of 15 / 30 / 50 %, and in brackets the outcome for the
data. The first line of each group and unit holds for the scatter about separate curves, the second for the
scatter about the common curve. For a factor on strength and for both factors this is the spread at equal
life, for a factor on time that at equal stress. With equal exponents at most <!-- =falsemost -->1.8<!-- = --> % of the simulated groups
are rejected.

- The test of both factors gives no information if they are free at each temperature, and hardly any for
  Type 304 and the creep rates of the other steels.
- With a value for each temperature, the test of a factor on strength gives no information for the 9Cr and
  12Cr steels.
- The power depends on the scatter that is assumed. With the larger scatter about the common curve it is
  lower.
- For the creep rates, including those of Type 304, a factor on strength and both factors together are not
  supported at the differences of exponents that the regression finds (column "Standard deviation of d,
  estimated"), although the exact test does not reject them.

<!-- conditions -->
| Group | Unit | Description | As planned | Scatter with a t distribution | Scatter larger at low stress | Curve with fewer terms | Curve with more terms | Strength ratio up to 5 | Lives from 100 h | From 12 tests |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | heat | one factor on time | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |  | **0.001** | **0.001** |
| 2.25Cr, life | heat | one factor on strength | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |
| 2.25Cr, life | heat | both factors | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |
| 2.25Cr, life | heat and temperature | one factor on time | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |  | **0.001** | **0.001** |
| 2.25Cr, life | heat and temperature | one factor on strength | **0.001** | **0.002** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |
| 2.25Cr, life | heat and temperature | both factors | 1.000 | 0.999 | 1.000 | 0.770 | 1.000 | 1.000 | 1.000 | 1.000 |
| 9Cr, life | heat | one factor on time | **0.001** | **0.002** | **0.001** | **0.001** | 0.095 |  | **0.001** | **0.001** |
| 9Cr, life | heat | one factor on strength | **0.002** | 0.014 | **0.002** | **0.001** | 1.000 | **0.001** | **0.002** | **0.001** |
| 9Cr, life | heat | both factors | 1.000 | 0.993 | 1.000 | 0.778 | 1.000 | 1.000 | 1.000 | 0.996 |
| 9Cr, life | heat and temperature | one factor on time | 0.198 | 0.251 | 0.368 | **0.001** | 0.153 |  | 0.762 | 0.120 |
| 9Cr, life | heat and temperature | one factor on strength | 1.000 | 1.000 | 1.000 | 0.965 | 1.000 | 1.000 | 1.000 | 1.000 |
| 9Cr, life | heat and temperature | both factors | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 |
| 12Cr, life | heat | one factor on time | **0.001** | **0.002** | **0.001** | **0.001** | **0.001** |  | **0.001** | **0.001** |
| 12Cr, life | heat | one factor on strength | **0.001** | **0.002** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** | **0.001** |
| 12Cr, life | heat | both factors | **0.001** | **0.004** | **0.001** | 0.509 | 0.430 | **0.001** | 0.764 | **0.001** |
| 12Cr, life | heat and temperature | one factor on time | **0.001** | **0.002** | **0.001** | **0.001** | **0.001** |  | **0.001** | **0.001** |
| 12Cr, life | heat and temperature | one factor on strength | 0.050 | 0.112 | 0.048 | **0.001** | 0.335 | **0.005** | **0.001** | 0.034 |
| 12Cr, life | heat and temperature | both factors | 1.000 | 0.996 | 1.000 | 0.900 | 1.000 | 1.000 | 0.240 | 1.000 |
| 304 at 593 °C, rate | heat | one factor on time | **0.001** | **0.001** | **0.001** | **0.007** | **0.001** |  |  | **0.004** |
| 304 at 593 °C, rate | heat | one factor on strength | 0.294 | 0.296 | 0.345 | 0.627 | 0.996 | 0.288 |  | 0.019 |
| 304 at 593 °C, rate | heat | both factors | 1.000 | 0.998 | 1.000 | 1.000 | 1.000 | 1.000 |  | 1.000 |
<!-- /conditions -->

The table gives p values. **Bold**: rejected. An empty cell: no pair with enough tests, or no factor on
strength to limit. A strength ratio up to 5 instead of 10 is a stricter assumption. The selection of lives from 100 h depends on the scatter
itself. The conditions of T24 are then not met, and this column is a description. For this reason the
rejection of one factor on strength with a value for each temperature in this column is not counted for the
12Cr steels. The rejection with the curve of fewer terms can show that this curve is not sufficient.

<!-- temperatures -->
| Group | Temperature | Heats | Degrees of freedom | One factor on time | One factor on strength | Both factors |
| --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | 500 °C | 10 | 25 | 5.68 (2.86), p = 0.001 | 5.45 (5.28), p = 0.006 | 1.47 (4.91), p = 1.000 |
| 2.25Cr, life | 550 °C | 10 | 34 | 33.63 (2.37), p = 0.001 | 23.16 (3.88), p = 0.001 | 1.95 (3.67), p = 0.722 |
| 2.25Cr, life | 600 °C | 15 | 25 | 44.19 (3.70), p = 0.001 | 37.59 (6.86), p = 0.001 | 2.72 (6.15), p = 0.868 |
| 9Cr, life | 550 °C | 10 | 17 | 1.88 (3.99), p = 0.653 | 1.80 (8.04), p = 0.999 | 1.56 (7.46), p = 1.000 |
| 9Cr, life | 600 °C | 17 | 30 | 2.73 (3.23), p = 0.048 | 2.40 (6.32), p = 0.975 | 1.63 (5.66), p = 1.000 |
| 9Cr, life | 650 °C | 17 | 33 | 1.75 (3.05), p = 0.761 | 1.74 (5.57), p = 1.000 | 1.15 (5.06), p = 1.000 |
| 12Cr, life | 500 °C | 13 | 24 | 6.97 (3.59), p = 0.001 | 5.64 (6.57), p = 0.030 | 2.38 (6.07), p = 0.918 |
| 12Cr, life | 550 °C | 15 | 37 | 4.03 (2.65), p = 0.001 | 3.49 (4.48), p = 0.147 | 1.71 (4.16), p = 0.995 |
| 12Cr, life | 600 °C | 7 | 11 | 3.90 (6.17), p = 0.087 | 5.78 (12.03), p = 0.196 | 1.71 (11.15), p = 0.999 |
<!-- /temperatures -->

The table gives SS_p/SS_s, the limit and the p value for the three temperatures with most tests. Few tests remain
at one temperature, and a description that is not rejected there is not shown to be correct.

The wider the permitted range of the strength ratio, the less sensitive is the test, because two heats whose
reduced stresses do not overlap can share any curve.

The exact test is less sensitive than the test with free constants in groups with few tests for each heat.
Each pair of heats has a curve of its own, and the limit holds for all values of the constants. The test with
free constants uses one curve for all heats, and its limit holds for the estimated constants. A description
can therefore be rejected by the second and not by the first. With the planned curve this is the case for a factor on strength in
Type 304 and for both factors in the 9Cr steels and in Type 304. Within the class
9Cr-1Mo-V it is the case for a factor on strength and for both factors, for the composition of Grade 91 for both
factors, and for the creep rates of modified 9Cr-1Mo steel for all three descriptions with one value for all
temperatures. In these cases the exact test does not
confirm the rejection. For the creep rates of modified 9Cr-1Mo steel it rejects one factor on time if the factor can
have another value at each temperature (p = <!-- =pm9tt -->0.004<!-- = -->).

### Differences between heats and their prediction (P22)

<!-- spreads -->
| Group | Quantity | Standard deviation between heats | The same within the grades | Detectable slope within the grades | Predicted from composition alone, linear | Predicted from all parameters, linear | The same, nonlinear | Linear, all variants | Largest possible | Mean of the other heats of the grade | Grade left out, linear |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | strength | 6 % |  | 5 % | 0.00 | 0.01 | 0.12 | −0.04 to 0.06 | 0.90 |  |  |
| 2.25Cr, life | exponent at equal stress | 10 % |  | 8 % | −0.15 | −0.14 | −0.03 | −0.14 to −0.09 | 0.92 |  |  |
| 2.25Cr, life | exponent at equal life | 9 % |  | 7 % | −0.06 | −0.05 | −0.19 | −0.10 to −0.00 | 0.85 |  |  |
| 9Cr, life | strength | 37 % | 10 % | 5 % | 0.65 | 0.73 | 0.78 | 0.72 to 0.91 | 1.00 | 0.73 | 0.57 |
| 9Cr, life | exponent at equal stress | 13 % | 11 % | 7 % | 0.18 | 0.20 | 0.23 | −0.07 to 0.22 | 0.88 | −0.04 | 0.12 |
| 9Cr, life | exponent at equal life | 21 % | 11 % | 7 % | 0.54 | 0.54 | 0.63 | 0.45 to 0.74 | 0.93 | 0.46 | 0.23 |
| 12Cr, life | strength | 43 % | 18 % | 11 % | 0.81 | 0.88 | 0.86 | 0.84 to 0.88 | 1.00 | 0.79 | 0.20 |
| 12Cr, life | exponent at equal stress | 19 % | 8 % | 7 % | 0.75 | 0.73 | 0.68 | 0.61 to 0.73 | 0.94 | 0.64 | 0.26 |
| 12Cr, life | exponent at equal life | 30 % | 14 % | 12 % | 0.77 | 0.73 | 0.71 | 0.19 to 0.73 | 0.96 | 0.57 | 0.50 |
| 304 at 593 °C, rate | strength | 12 % |  | 8 % | 0.50 | 0.69 | 0.69 | 0.69 | 0.98 |  |  |
| 304 at 593 °C, rate | exponent at equal stress | 15 % |  | 14 % | 0.02 | 0.08 | −0.00 | 0.08 to 0.10 | 0.66 |  |  |
| 304 at 593 °C, rate | exponent at equal life | 16 % |  | 14 % | 0.53 | 0.69 | 0.70 | 0.69 to 0.70 | 0.67 |  |  |
<!-- /spreads -->

"Predicted" is the predicted fraction for a composition left out of the regression on the parameters. The
composition alone is the contents of the elements and the quantities calculated from them. All parameters are
these and the heat treatment, for Type 304 the grain size and the tensile strength at 593 °C. Zero or
less means no predictive value. "Largest possible" is the expected fraction that the errors of the estimates
permit, if they are not correlated with the errors of the prediction. A predicted fraction can exceed it by
chance, as for the exponent of Type 304 at equal creep rate, because both are estimates from few compositions. "Detectable slope" is the change for
one standard deviation within the grades that exceeds the permutation limit for p = 0.05 with a probability
of about 80 %. The reference of the last column is the mean of the other grades. The predicted
fractions of a nonlinear regression (Gaussian process) differ from those of the linear one by at most <!-- =nonlinear -->0.14<!-- = -->.

### Association of single parameters within the grades (P21)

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
| 2.25Cr, life | Al | 0.0095 | +5 %, p = 0.036, 2 of 4 | (−7 %, p = 0.055) | (−6 %, p = 0.134) |
| 9Cr, life | C | 0.028 | (+3 %, p = 0.636) | −7 %, p = 0.0018, 2 of 4 | −7 %, p = 0.012, 2 of 4 |
| 9Cr, life | Cr | 0.35 | (+4 %, p = 0.044) | −6 %, p = 0.0066, 2 of 4 | −6 %, p = 0.062, 1 of 4 |
| 9Cr, life | Ni | 0.11 | (+2 %, p = 0.812) | (−5 %, p = 0.075) | −6 %, p = 0.064, 1 of 4 |
| 9Cr, life | C + N | 0.03 | (+2 %, p = 0.859) | −6 %, p = 0.017, 2 of 4 | −6 %, p = 0.023, 2 of 4 |
| 12Cr, life | Ni | 0.32 | (−6 %, p = 0.818) | −6 %, p = 0.056, 1 of 4 | −11 %, p = 0.072, 1 of 4 |
| 12Cr, life | tempering parameter | 0.55 | −9 %, p = 0.030, 4 of 4 | (+2 %, p = 1.000) | (−3 %, p = 1.000) |
| 304 at 593 °C, rate | P | 0.0065 | (+1 %, p = 1.000) | +11 %, p = 0.050, 1 of 2 | (+11 %, p = 0.116) |
| 304 at 593 °C, rate | Mo | 0.091 | (0 %, p = 1.000) | +12 %, p = 0.053, 1 of 2 | (+11 %, p = 0.179) |
| 304 at 593 °C, rate | Nb | 0.0056 | **+10 %, p = 0.001, 2 of 2** | (+10 %, p = 0.249) | +13 %, p = 0.017, 2 of 2 |
| 304 at 593 °C, rate | tensile strength | 14 | **+10 %, p = 0.0006, 2 of 2** | (+3 %, p = 0.997) | (+7 %, p = 0.657) |
| modified 9Cr-1Mo, rate | Mo | 0.031 | (+16 %, p = 0.372) | −28 %, p = 0.165, 1 of 3 | (−11 %, p = 0.566) |
<!-- /parameters -->

The table contains the parameters that meet the criteria for at least one quantity in at least one variant. The
last three columns give the change for an increase by one standard deviation within the grades, the p value as
planned, and the number of variants in which the criteria are met. **Bold**: established. Brackets: criteria
not met in any variant. Contents are in mass %, the tempering parameter T (20 + log t) in 1,000 K with t in
hours, the tensile strength in MPa at 593 °C.

- **Type 304.** The associations of tensile strength and niobium with strength are established. Niobium meets
  the criteria also for the exponent at equal creep rate in both variants, but not with p ≤ <!-- =strict -->0.0033<!-- = -->. Phosphorus
  meets them for the exponent at equal stress in one variant.
- **9Cr steels.** Carbon and C + N meet the criteria for both exponents, and chromium for the exponent at
  equal stress, as planned and with one degree more. They do not meet them for lives from 100 h and for
  heats from 12 tests. With one degree more chromium and nickel meet them for the exponent at equal life. No
  association is established.
- **12Cr steels.** The tempering parameter meets the criteria for strength in every variant, but not with p
  ≤ <!-- =strict -->0.0033<!-- = -->. Nickel meets them for each of the two exponents in one variant. No association is established.
- **2.25Cr steels.** Aluminium meets the criteria for strength in two variants with identical data, as all
  heats have at least 12 tests. No association is established.
- **Molybdenum** meets the criteria for the exponent at equal stress in one variant in Type 304 and in
  modified 9Cr-1Mo steel. No association is established.

If a parameter is examined from <!-- =wider -->25<!-- = --> % of the standard deviation on instead of <!-- =within -->50<!-- = --> %, the same associations are
established. An association that is not established can exist. The detectable slope is given in the table
above.

The test shows an association and not an effect of the parameter itself. The association can come from a
correlated parameter (T18), from the product form or the producer, or from a relation between the parameter
and the stresses and temperatures of the tests.

### Associations in the regression of the tests

<!-- onestep -->
| Group | Quantity | Parameter | Slope from the values of the compositions | Slope in the regression of the tests |
| --- | --- | --- | --- | --- |
| 2.25Cr, life | strength | Al | +5 % | +4 ± 1 % |
| 9Cr, life | exponent at equal stress | C | −7 % | −4 ± 1 % |
| 9Cr, life | exponent at equal stress | Cr | −6 % | −4 ± 1 % |
| 9Cr, life | exponent at equal stress | C + N | −6 % | −2 ± 1 % |
| 9Cr, life | exponent at equal life | C | −7 % | −5 ± 1 % |
| 9Cr, life | exponent at equal life | C + N | −6 % | −4 ± 1 % |
| 12Cr, life | strength | tempering parameter | −9 % | −6 ± 1 % |
| 304 at 593 °C, rate | strength | Nb | +10 % | +8 ± 2 % |
| 304 at 593 °C, rate | strength | tensile strength | +10 % | +8 ± 1 % |
| 304 at 593 °C, rate | exponent at equal stress | P | +11 % | +10 ± 3 % |
| 304 at 593 °C, rate | exponent at equal life | Nb | +13 % | +14 ± 3 % |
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

A relation with the grain size of Type 304 cannot be examined with these data. About half of the heats
were tested in the as-received and in the reannealed condition, in all but one of them with different grain sizes, and
the two are evaluated together.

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

### Single grades

The 9Cr and 12Cr groups contain several grades. A further quantity that differs between two grades is no
evidence of one that differs between two heats of the same grade. A grade is here a class of composition,
defined by the contents of V, Mo and W. Every class of these groups with at least 8 heats is therefore tested by
itself, like a group. Three classes have as many heats: 9Cr-1Mo steel with at least 0.1 % V, 9Cr-1Mo steel
without this content, and 12Cr steel without molybdenum, vanadium and tungsten.

A class is wider than a specification. The class 9Cr-1Mo-V contains one heat with more C, Cr and Mo than Grade 91
permits, and others with more Ni or with less Si, Nb or N. The <!-- =heatsG -->9<!-- = --> heats of this class whose contents of C, Mn, Si,
Cr, Mo, Ni, V, Nb and N lie within the ranges of ASTM A387 Grade 91 for product analysis [14] are tested as a
further group. The heat treatment is no criterion: <!-- =coldheats -->3<!-- = --> of these <!-- =heatsG -->9<!-- = --> heats, with <!-- =coldtests -->49<!-- = --> of the <!-- =testsG -->107<!-- = --> tests, were
tempered below 730 °C, at 660 or 704 °C. So the group is one of composition and not of the specification. (ASTM
A387 is quoted in search results with a tempering range of 730 to 800 °C for this grade. The standard was not read.)

<!-- onegrade -->
| Grade | Heats | Tests | Temperature, °C | Stress, MPa | Degree of the curve | Standard deviation, strength | Standard deviation, exponent at equal stress | Standard deviation, exponent at equal life |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 9Cr-1Mo-V, life | 14 | 205 | 482 to 704 | 41 to 408 | 3 | 10 % | 15 % | 11 % |
| 9Cr-1Mo, life | 8 | 178 | 550 to 700 | 18 to 157 | 4 | 5 % | 3 % | 5 % |
| 12Cr without Mo, W and V, life | 9 | 220 | 450 to 600 | 41 to 373 | 4 | 16 % | 5 % | 10 % |
| Grade 91, life | 9 | 107 | 500 to 700 | 42 to 347 | 3 | 9 % | 9 % | 9 % |
<!-- /onegrade -->

<!-- onegradefree -->
| Grade | Description | As planned | p value with a t distribution | One degree more | Rejected, % |
| --- | --- | --- | --- | --- | --- |
| 9Cr-1Mo-V, life | one factor on time | 97.2 (31.1), p = 0.005 | **0.005** | 84.4 (34.5), p = 0.005 |  |
| 9Cr-1Mo-V, life | one factor on strength | 67.8 (40.5), p = 0.005 | **0.005** | 70.2 (37.6), p = 0.005 |  |
| 9Cr-1Mo-V, life | both factors | 68.6 (39.8), p = 0.005 | **0.005** | 61.7 (39.4), p = 0.005 |  |
| 9Cr-1Mo, life | one factor on time | 12.1 (24.9), p = 0.190 | 0.165 | 11.8 (26.6), p = 0.240 | 61 / 97 / 100 / 100 / 100 |
| 9Cr-1Mo, life | one factor on strength | 22.6 (24.0), p = 0.020 | 0.015 | 21.9 (26.7), p = 0.055 | 45 / 95 / 99 / 100 / 100 |
| 9Cr-1Mo, life | both factors | 10.9 (23.2), p = 0.380 | 0.385 | 13.3 (22.5), p = 0.260 | 13 / 47 / 66 / 92 / 96 |
| 12Cr without Mo, W and V, life | one factor on time | 39.6 (21.6), p = 0.005 | **0.010** | 38.7 (20.5), p = 0.005 |  |
| 12Cr without Mo, W and V, life | one factor on strength | 78.9 (24.2), p = 0.005 | **0.005** | 80.4 (23.7), p = 0.005 |  |
| 12Cr without Mo, W and V, life | both factors | 113.4 (39.2), p = 0.005 | **0.005** | 117.3 (37.6), p = 0.005 |  |
| Grade 91, life | one factor on time | 25.5 (22.9), p = 0.005 | 0.025 | 30.7 (27.1), p = 0.010 |  |
| Grade 91, life | one factor on strength | 23.7 (28.2), p = 0.035 | 0.075 | 26.8 (32.8), p = 0.030 | 3 / 26 / 53 / 93 / 100 |
| Grade 91, life | both factors | 33.3 (31.4), p = 0.010 | **0.010** | 27.5 (33.4), p = 0.045 |  |
<!-- /onegradefree -->

The tables of the tests have the form of those of the groups. "Rejected" is the percentage of simulated grades
that the test as planned rejects if the exponents of the heats have a standard deviation of 5 / 10 / 15 / 30 /
50 % in the table of the test with free constants, and of 15 / 30 / 50 % in that of the exact test.

<!-- onegradeexact -->
| Grade | Unit | Description | Units | As planned | Fewer terms | More terms | Rejected, % |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 9Cr-1Mo-V, life | heat | one factor on time | 14 | **0.001** | **0.001** | 0.107 | 51 / 98 / 100 |
| 9Cr-1Mo-V, life | heat | one factor on strength | 14 | 0.034 | 0.034 | 1.000 | 1 / 48 / 88 |
| 9Cr-1Mo-V, life | heat | both factors | 14 | 0.959 | 0.959 | 1.000 | 0 / 0 / 14 |
| 9Cr-1Mo-V, life | heat and temperature | one factor on time | 13 | **0.006** | **0.001** | 0.116 | 8 / 47 / 78 |
| 9Cr-1Mo-V, life | heat and temperature | one factor on strength | 13 | 0.963 | 0.796 | 0.999 | 0 / 0 / 4 |
| 9Cr-1Mo-V, life | heat and temperature | both factors | 13 | 1.000 | 1.000 | 1.000 | 0 / 0 / 0 |
| 9Cr-1Mo, life | heat | one factor on time | 8 | 0.723 | 0.436 | 1.000 | 96 / 100 / 100 |
| 9Cr-1Mo, life | heat | one factor on strength | 8 | 0.997 | 0.994 | 1.000 | 36 / 92 / 98 |
| 9Cr-1Mo, life | heat | both factors | 8 | 1.000 | 1.000 | 1.000 | 0 / 3 / 15 |
| 9Cr-1Mo, life | heat and temperature | one factor on time | 18 | 1.000 | 1.000 |  | 48 / 92 / 98 |
| 9Cr-1Mo, life | heat and temperature | one factor on strength | 18 | 1.000 | 1.000 |  | 1 / 14 / 36 |
| 9Cr-1Mo, life | heat and temperature | both factors | 18 | 1.000 | 1.000 |  | 0 / 0 / 0 |
| 12Cr without Mo, W and V, life | heat | one factor on time | 9 | **0.001** | **0.001** | **0.001** | 100 / 100 / 100 |
| 12Cr without Mo, W and V, life | heat | one factor on strength | 9 | **0.001** | **0.001** | **0.001** | 54 / 94 / 98 |
| 12Cr without Mo, W and V, life | heat | both factors | 9 | **0.001** | **0.001** | 0.967 | 2 / 15 / 26 |
| 12Cr without Mo, W and V, life | heat and temperature | one factor on time | 21 | **0.001** | **0.001** | **0.002** | 92 / 100 / 100 |
| 12Cr without Mo, W and V, life | heat and temperature | one factor on strength | 21 | 0.153 | 0.016 | 0.434 | 1 / 31 / 48 |
| 12Cr without Mo, W and V, life | heat and temperature | both factors | 21 | 1.000 | 0.994 | 1.000 | 0 / 0 / 1 |
| Grade 91, life | heat | one factor on time | 9 | **0.003** | **0.003** | 0.592 | 33 / 87 / 98 |
| Grade 91, life | heat | one factor on strength | 9 | 0.232 | 0.232 | 1.000 | 0 / 19 / 50 |
| Grade 91, life | heat | both factors | 9 | 0.955 | 0.955 | 1.000 | 0 / 0 / 4 |
| Grade 91, life | heat and temperature | one factor on time | 2 | 0.713 | 0.419 | 0.696 | 1 / 6 / 20 |
| Grade 91, life | heat and temperature | one factor on strength | 2 | 0.991 | 0.961 | 0.998 | 0 / 0 / 0 |
| Grade 91, life | heat and temperature | both factors | 2 | 0.990 | 1.000 | 0.998 | 0 / 0 / 0 |
<!-- /onegradeexact -->

<!-- onegradeselected -->
| Group | Lives are below the | Description | Free constants: observed ratio | Largest simulated ratio | p value | Exact test: observed ratio | Largest simulated ratio | Simulated groups rejected |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 9Cr-1Mo-V, life | longest life of the heat | one factor on time | 97 | 69 | **0.005** | 2.15 | 1.97 | 40 % |
| 9Cr-1Mo-V, life | longest life of the heat | one factor on strength | 68 | 47 | **0.005** | 2.04 | 1.84 | 0 % |
| 9Cr-1Mo-V, life | longest life of the heat | both factors | 69 | 47 | **0.005** | 1.44 | 1.65 | 0 % |
| 9Cr-1Mo-V, life | of the heat at the temperature | one factor on time | 97 | 67 | **0.005** | 2.15 | 2.13 | 92 % |
| 9Cr-1Mo-V, life | of the heat at the temperature | one factor on strength | 68 | 57 | **0.005** | 2.04 | 1.98 | 0 % |
| 9Cr-1Mo-V, life | of the heat at the temperature | both factors | 69 | 60 | **0.005** | 1.44 | 1.60 | 0 % |
| 9Cr-1Mo, life | longest life of the heat | one factor on time | 12 | 24 | 0.185 | 1.28 | 1.58 | 0 % |
| 9Cr-1Mo, life | longest life of the heat | one factor on strength | 23 | 23 | **0.010** | 1.35 | 1.51 | 0 % |
| 9Cr-1Mo, life | longest life of the heat | both factors | 11 | 34 | 0.515 | 1.18 | 1.51 | 0 % |
| 9Cr-1Mo, life | of the heat at the temperature | one factor on time | 12 | 20 | 0.095 | 1.28 | 1.47 | 0 % |
| 9Cr-1Mo, life | of the heat at the temperature | one factor on strength | 23 | 23 | **0.005** | 1.35 | 1.48 | 0 % |
| 9Cr-1Mo, life | of the heat at the temperature | both factors | 11 | 30 | 0.805 | 1.18 | 1.47 | 0 % |
| 12Cr without Mo, W and V, life | longest life of the heat | one factor on time | 40 | 37 | **0.005** | 2.77 | 1.57 | 5 % |
| 12Cr without Mo, W and V, life | longest life of the heat | one factor on strength | 79 | 31 | **0.005** | 3.32 | 1.57 | 0 % |
| 12Cr without Mo, W and V, life | longest life of the heat | both factors | 113 | 38 | **0.005** | 2.36 | 1.50 | 0 % |
| 12Cr without Mo, W and V, life | of the heat at the temperature | one factor on time | 40 | 38 | **0.005** | 2.77 | 1.68 | 37 % |
| 12Cr without Mo, W and V, life | of the heat at the temperature | one factor on strength | 79 | 64 | **0.005** | 3.32 | 1.67 | 0 % |
| 12Cr without Mo, W and V, life | of the heat at the temperature | both factors | 113 | 95 | **0.005** | 2.36 | 1.88 | 1 % |
| Grade 91, life | longest life of the heat | one factor on time | 26 | 35 | 0.075 | 2.47 | 2.97 | 10 % |
| Grade 91, life | longest life of the heat | one factor on strength | 24 | 34 | 0.030 | 2.40 | 2.40 | 0 % |
| Grade 91, life | longest life of the heat | both factors | 33 | 31 | **0.005** | 1.61 | 2.66 | 0 % |
| Grade 91, life | of the heat at the temperature | one factor on time | 26 | 35 | 0.045 | 2.47 | 2.73 | 17 % |
| Grade 91, life | of the heat at the temperature | one factor on strength | 24 | 42 | 0.330 | 2.40 | 2.78 | 0 % |
| Grade 91, life | of the heat at the temperature | both factors | 33 | 33 | **0.010** | 1.61 | 2.27 | 0 % |
<!-- /onegradeselected -->

- **9Cr-1Mo-V steel.** The test with free constants rejects each factor and both together, as planned, with a
  t distribution of the scatter, with one degree more, and for missing long tests. The exact test rejects one
  factor on time only, and not with more terms. It has little power for both factors together. The planned
  curve of this grade has the third degree, so that the curve with fewer terms is the same.
- **Composition of Grade 91.** With free constants both factors together are rejected as planned, at the limit of the level (p = <!-- =plannedGb -->0.010<!-- = -->), with a t
  distribution of the scatter (p = <!-- =heavyGb -->0.010<!-- = -->) and for missing long tests (p ≤ <!-- =yGb -->0.010<!-- = -->), and not with one degree more (p =
  <!-- =degreeGb -->0.045<!-- = -->). The result depends on the degree of the curve, and a further quantity is not established, as for Type
  304. One factor on time is rejected as planned (p = <!-- =plannedGt -->0.005<!-- = -->) and with one degree more (p = <!-- =degreeGt -->0.010<!-- = -->), and
  neither with a t distribution (p = <!-- =heavyGt -->0.025<!-- = -->) nor for missing long tests. One factor on strength is not rejected (p
  between <!-- =uminGs -->0.030<!-- = --> and <!-- =uGs -->0.075<!-- = -->), and this test rejects in only <!-- =zsGs -->3 / 26<!-- = --> % of the cases for a standard deviation of
  5 / 10 %, where <!-- =dbG -->9<!-- = --> % was found. The exact test rejects one factor on time only (p = <!-- =xGt -->0.003<!-- = -->). The group has <!-- =testsG -->107<!-- = --> tests, the
  class <!-- =testsV -->205<!-- = -->. Its result can differ from that of the class because of the heats outside the ranges or
  because of the smaller number of tests.
- **9Cr-1Mo steel.** One factor on time is not rejected (p between <!-- =uminPt -->0.165<!-- = --> and <!-- =uPt -->0.240<!-- = -->), and neither are both
  factors (p between <!-- =uminPb -->0.260<!-- = --> and <!-- =uPb -->0.385<!-- = -->). One factor on strength is not rejected at the level of 1 % either (p
  between <!-- =uminPs -->0.015<!-- = --> and <!-- =uPs -->0.055<!-- = -->). It is rejected with the values that were simulated for missing long tests (p ≤
  <!-- =yPs -->0.010<!-- = -->). If the exponents at equal stress had a standard deviation of 15 %, the test of one factor on time
  would have rejected it in nearly every case. For 5 and 10 % it would have rejected it in <!-- =zsPt -->61 / 97<!-- = --> % of the cases.
- **12Cr steel without Mo, V and W.** Both tests reject each factor and both together. Exceptions are both
  factors in the exact test with more terms (p = <!-- =xmoreCb -->0.967<!-- = -->), and, with values
  for each temperature, one factor on strength and both factors.

<!-- onegradepredicted -->
| Grade | Quantity | composition alone | all parameters | all parameters, nonlinear | composition alone, one degree more | all parameters, one degree more | all parameters, nonlinear, one degree more |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 9Cr-1Mo-V, life | strength | 0.06 | 0.08 | 0.08 | 0.07 | 0.08 | 0.08 |
| 9Cr-1Mo-V, life | exponent at equal stress | −0.09 | −0.09 | −0.09 | −0.10 | −0.10 | −0.10 |
| 9Cr-1Mo-V, life | exponent at equal life | −0.07 | −0.07 | −0.12 | −0.08 | −0.09 | −0.12 |
| 9Cr-1Mo, life | strength | 0.77 | 0.77 | 0.71 | 0.77 | 0.77 | 0.72 |
| 9Cr-1Mo, life | exponent at equal stress | 0.37 | 0.37 | 0.28 | 0.36 | 0.36 | 0.24 |
| 9Cr-1Mo, life | exponent at equal life | 0.46 | 0.46 | 0.50 | 0.46 | 0.46 | 0.50 |
| 12Cr without Mo, W and V, life | strength | 0.33 | 0.33 | 0.35 | 0.33 | 0.33 | 0.35 |
| 12Cr without Mo, W and V, life | exponent at equal stress | −0.03 | −0.03 | −0.08 | −0.03 | −0.03 | −0.08 |
| 12Cr without Mo, W and V, life | exponent at equal life | −0.04 | −0.04 | 0.24 | −0.05 | −0.05 | 0.23 |
| Grade 91, life | strength | −0.15 | −0.11 | −0.04 | −0.20 | −0.16 | −0.14 |
| Grade 91, life | exponent at equal stress | −0.11 | −0.12 | −0.12 | −0.06 | −0.06 | −0.03 |
| Grade 91, life | exponent at equal life | −0.07 | −0.05 | −0.02 | −0.05 | −0.03 | −0.01 |
<!-- /onegradepredicted -->

The table gives the predicted fractions within a grade, for a composition left out. The strength is predicted well
for the 9Cr-1Mo steel only. The compositions of each grade are few.

The level of 1 % holds for each test by itself. The names of the grades are those of this study. A heat of
another product form or producer belongs to the same grade if its contents agree with the definition.

### Independent data (P23)

P23 looks for an association with the life in the creep rates of other sources, if it meets the criteria in
every variant. In the 2.25Cr and 9Cr steels the number of such associations is <!-- =other -->0<!-- = -->. There is no case to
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
| 304 at 593 °C, rate | 3 of 17 | tensile strength | 0.70 | 0.52 |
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
- **Strength.** In the 9Cr and 12Cr groups composition and heat treatment predict most of the departure of the
  strength at the reference temperature from the mean of the other compositions. In Type 304 composition alone
  predicts about half of it, and a larger part together with the grain size and the tensile strength. In the 9Cr and 12Cr groups the mean
  of the other compositions of the grade predicts <!-- =g9 -->73<!-- = --> and <!-- =g12 -->79<!-- = --> %. The exponent at the reference stress is
  predicted well only for the 12Cr steels.
- **Further quantity.** For the 2.25Cr steels a description in which the stress enters only through the
  ratio to one strength of the heat, constant in time, is rejected by the exact test, whether or not this
  strength ratio depends on temperature. Under the conditions of T24 an equation for the creep life of these
  heats has to contain a second quantity that differs between heats. Under the assumptions of the test with
  free constants the same holds for the 9Cr and 12Cr steels, and a factor on time is not sufficient as this
  quantity in the three groups. The regression does not identify it. For Type 304 each factor alone is
  rejected under these assumptions. Whether both together are sufficient depends on the degree of the common
  curve and on the distribution of the scatter, and is not established.
- **Selection of the lives.** For the lives the conditions of these tests are not met, because tests without
  rupture are missing. Under the two assumptions that were simulated the missing tests do not account for the
  results of the tests with one value of each factor for all temperatures. Lives of tests that were stopped would decide this question.
- **9Cr steels.** The evidence for a factor on strength as the single difference between heats does not hold
  for this group. Its heats are described better by a factor on time if the constants of a heat can be
  correlated, and neither is sufficient under the assumptions of the test with free constants.
- **Single elements.** The data do not support a statement on the relation of a single element with strength
  or exponent within a grade of the 9Cr and 12Cr steels. The differences between the grades are large, but
  they cannot be assigned to one element.
- **Single grades.** The 9Cr and 12Cr groups contain several grades, and a quantity can differ between two
  grades only. Within the classes 12Cr without Mo, V and W and 9Cr-1Mo-V a further quantity differs
  between heats, under the assumptions of the test with free constants. For the lives of the heats with a composition
  within the ranges of Grade 91 neither this nor the insufficiency of one factor on strength is established. Within 9Cr-1Mo steel one factor on time and an activation energy of each heat
  are not rejected, and the test would find a standard deviation of the exponents at equal stress of 15 % in
  nearly every case. By the same rule of composition the 2.25Cr steels are one class. Within the single
  grades of the 9Cr and 12Cr groups the composition predicts the strength for the 9Cr-1Mo steel only.
- **9Cr-1Mo-V and 9Cr-1Mo steel.** The results differ. The two grades differ in the contents of V, Nb and N, in
  the heat treatment and in the range of stress of their tests. The data do not show which of these is the
  reason.

## Assumptions on the steels

| Assumption | Basis |
|---|---|
| The scatter of ln t between tests of one heat is normally distributed | Ten tests of 1Cr-1Mo-0.25V steel at 823 K and 294 MPa are described best by the log-normal distribution [11]. The scatter of rupture data of Grade 91 about the master curve is normally distributed [12]. A t distribution with heavier tails is evaluated beside it |
| The standard deviation of ln t does not depend on stress and temperature | Not established. Scatter that increases towards low stress is evaluated beside it. For eight tests of Type 304 at 172 MPa and 593 °C the standard deviation is 0.066 in log₁₀ t, which is 0.15 in ln t [13] |
| The tests of a heat are independent | Assumed. Separate specimens of one product. Differences within a product form would violate it |
| The common curve is a polynomial of ln σ and 1/T of the stated degree | A choice of the plan. The degree was chosen from the same data. Curves with fewer and with more terms are evaluated beside it |
| A heat differs from the common curve only by k, m, q and d (the values of strength and exponent) | Assumed. A strength ratio that depends on temperature violates it. The tests of the descriptions do not need it. They examine whether k, m and q are sufficient |
| The strength ratio of two heats is at most <!-- =strongest -->10<!-- = --> | The largest ratio of two estimated strengths is <!-- =widestplanned -->4.8<!-- = --> as planned and <!-- =widest -->5.3<!-- = --> with one degree more |
| The constants of the heats are normally distributed, with any correlation between the constants of one heat (P19, P20 and the estimates of the spread) | Assumed. The tests with free constants and the exact test do not need it |
| The heats of a group are independent of each other (the same results) | Assumed. Heats of one grade resemble each other, so that the condition is doubtful for the 9Cr and 12Cr groups, which consist of several grades. The tests with free constants and the exact test do not need it |
| The tests were not selected by their lives (all tests of hypotheses) | Not met for the lives: the source [1] contains ruptured tests only. Tests that were stopped or still running are missing. Their influence is simulated for two assumptions |

## Changes to the plan

Changes made before the review:

- Statement 3 of the plan is false as written there. It needs the condition that the exponent does not
  decrease with stress.
- The plan assumed independent heat constants. The first fits showed strong correlations, and the result
  depends on the origin of ln σ if they are neglected. Correlated constants were added, and the strength and
  the exponents are taken from the models with correlated constants. P19 and P20 kept independent constants
  until the independent review.
- The likelihood has several maxima. Fits from one starting point gave a larger model a smaller
  likelihood. Every fit now begins at several points.
- The separation into strength, exponent at equal stress and exponent at equal life was made after the
  first fits, because in the full model the exponents at equal stress and at equal life both depend on
  d, k and m together.
- The limit for the outcome of the logistic regression (one standard error) was set after the plan.
- In Type 304 only <!-- =few304 -->2<!-- = --> heats have 12 tests, so that associations and predictions are not evaluated for this
  variant, and the test of both factors has little power there.
- P19 was planned with one factor for each heat and nothing else. The table gives this comparison and a
  second one in which each heat also has its own activation energy. The preference for a factor on strength
  in the 9Cr group is reversed in the second.
- The simulated limit of P20 was determined for the planned variant only. After the independent review the
  limit for Type 304 with one degree more was added.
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
  a factor of <!-- =widest -->5.3<!-- = --> with one degree more. With the narrower limit, one strength with a ratio that depends on temperature was rejected
  for the 12Cr steels with the planned curve. With the wider limit it is not.
- The limits of P20 came from 499 simulations instead of 200, so that the level is 1 % and not 1.5 %
  under the conditions of T13.
- The comparison among steels with at least 0.1 % V was removed. It had been added after the data were seen,
  and the comparison within the grades replaces it.

Changes made after an independent review of the whole study, with the results known:

- The constants of a heat have a general covariance in P19 and P20, both in the fits and in the simulated
  limits. Before, they were independent. Both models are fitted to every simulated set of data by the
  nonlinear regression. Before, the simulated ratios came from its linear form.
- The tests of equal exponents at equal life and at equal stress were reported as P20, although P20 is the
  test beside both factors. They have names of their own and are marked as not planned. The result of P20 is
  given for every group.
- The power of the tests was added, and no conclusion is drawn from a test without power.
- Tests of Type 304 and 316 that two sources print with different stresses, heats or digits were recognised
  as the same tests ([creep-data](../creep-data/README.md)). Type 304 at 593 °C has <!-- =n304 -->167<!-- = --> tests instead of
  175.
- The finer grid and the limit of five for the strength ratio are evaluated by the program.
- A declared relation of a parameter is called an association and no longer an effect.

Changes made after an independent review of the textbook chapter, with the results known:

- Least squares with free constants for each heat became the principal test of an exponent for each heat.
  It needs no distribution of the constants and no independence between heats. Both factors together are
  evaluated in every variant, each factor alone as planned and with one degree more.
- The likelihood of P20 is integrated by quadrature and no longer in its linear form, and its search begins
  at the results of the test with free constants and at random places. Before, the search had missed a maximum for Type 304 and
  for the 9Cr steels with independent constants. The most probable values of each heat are searched on a
  grid. The limits come from <!-- =samples -->199<!-- = --> simulations. The level is the same.
- The tests of a single factor with normally distributed constants were removed. Those with free constants
  replace them.
- The limit of the exact test for a factor on time was simulated with a free ratio of the strengths. It is
  now simulated with the ratio 1, as in the data. The limit is lower, and the test rejects a factor on time
  for the 9Cr steels and for Type 304 too.
- The simulation of lives of which the long ones are missing was added.

Changes made after a comparison of every sentence with the results, with the results of the groups known:

- Every grade of the 9Cr and 12Cr groups with at least 8 heats is tested by itself. The rule was written down
  before any result for a single grade was known.
- The fraction predicted from composition alone is given beside that from all parameters.
- The heats with a composition within the ranges of Grade 91 are tested as a further group. The rule was set when the results
  of the classes were known.
- For single grades the power is given for smaller differences too, and the predicted fractions are given.

## Limitations

- The study is observational. The composition of the heats was not varied on purpose, and the parameters
  are correlated.
- The grades are classes of composition and wider than a specification. Compositions of one grade can still fall into subgroups, for example by producer or
  product form. The test within the grades does not separate them.
- The source of the lives [1] contains only tests that ended in rupture. Tests without rupture are missing,
  so that the lives are selected by their length. T12 and T24 exclude such a selection. Its influence is
  simulated for two assumptions on the times at which tests were stopped. The true times are not known. For
  the creep rates the tests without rupture are included.
- Three tests of Type 304 have a value that could not be decided between two sources
  ([creep-data](../creep-data/README.md)). With the other possible values (<!-- =othertests -->166<!-- = --> tests) the values of
  the tests with free constants are <!-- =otherratio -->97, 90 and 37<!-- = --> for a factor on time, a factor on strength and both, and the p values of tensile strength and niobium for strength are <!-- =otherUTS -->0.0006<!-- = --> and
  <!-- =otherNb -->0.001<!-- = -->.
- The source [1] does not state the original reports of each test, and the grain size is not given. Values
  that were interpolated by the producers may remain among the tests.
- The number of heats is small for the number of parameters: <!-- =few -->15 to 46<!-- = --> heats and <!-- =many -->15 to 22<!-- = --> parameters in the
  four larger groups. Within the grades an association below <!-- =detectable -->5 to 14<!-- = --> % for one standard deviation, depending
  on the group and the quantity, can remain undetected.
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

## Reproduction

The files and the commands are listed in [`README.md`](README.md). Errors found in the reviews, and their
correction, are listed in [`corrections.md`](corrections.md). NumPy and SciPy are needed. The evaluation takes
some hours. The random numbers have fixed seeds, and a second run gives the same `results.json`. Every number
of this page that is a result or a setting of the evaluation stands between comments and is written by
`report.py`.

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
14. M. L. Santella and J. P. Shingledecker, Advanced Pressure Boundary Materials, Oak Ridge National
    Laboratory, undated, Table 1, <https://info.ornl.gov/sites/publications/files/Pub3173.pdf>.
