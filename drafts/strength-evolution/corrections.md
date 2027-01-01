# Corrections to the draft on stress relaxation and the change of microstructure

The table numbers are those of the present [README.md](README.md). The page `theory.html` still contains the text before these corrections.

**First review** (two reviewers, theorems and evaluation). No theorem was refuted. Corrected were:

1. the conclusion that the activation energy Q_r along relaxation curves exceeds that of self-diffusion and that of a strength proportional to the modulus. Theorem 10 requires that both tests pass one stress in the same state. No pair of tests is known to meet this. Q_r is a number calculated from two curves, and no activation energy at constant state is given;
2. the verdict on P14, "not excluded". The table of individual creep tests in source [2] had been overlooked. With it, one factor with a strength proportional to the modulus is excluded by the criterion for four of six heats;
3. the statement that the error of the stress after relaxation is small, about 15 %. The source contains calculated and measured stresses (Table 4). The deviations are −18 to −2 % in three tests and +105 % in the fourth with strain hardening, so that their sign also depends on the test;
4. the factor of 1.8 to 3.3 between n_i and the exponent of the minimum creep rate of P92, and the conclusion that the microstructure at the minimum creep rate depends on the stress in this steel. The creep tests at 40 to 100 MPa were interrupted, and their lowest rates are not minimum creep rates. Against completed tests on other P92 products the factor is 1.1 to 1.6. A difference is not established;
5. the exclusion of one state variable from nearly equal rates at 72 MPa. Theorem 9 needs equal rates. For unequal rates the exponent at constant strength must not decrease with the stress. The evaluation now determines the common point. The conditions of equal material functions, temperature and stiffness and of a recorded stress without drift are stated with the result;
6. the statement that the microstructure needs at least two variables, without these conditions;
7. the condition of one variable for P92, which is not verified;
8. missing conditions: constant temperature, an increase of the stress and no other state quantity in Theorem 5; the Lipschitz condition and the common path of stress against creep strain in Theorem 10; the mean value over 1/T, which was not proved. It is proved as `meanEnergy` in `StrengthNotes/Relaxation.lean`;
9. the missing references for the principle of Theorems 8 and 9 (Hart, Alden, Rohde and Swearengen) and for the correction for work hardening (White and Smith).

**Second review** (one further reviewer, evaluation of the data). The readings and calculations were reproduced. Corrected were:

10. the second crossing of relaxation curves, at total strains of 0.3 and 0.4535 %. The common point is found only if the points of the first hour are used. It is not established. A third pair has common points that depend on the evaluation. Table 6 contains all nine pairs, three first times and five widths of the fit;
11. the order of evaluation and data. Theorem 9, the widths of the fits and the first times were chosen after the data had been seen;
12. the outcome of P12a and P12b, which are not satisfied. The exponent n_r is below 10 at three of eleven points, and decreases with the stress;
13. the published exponents of P92. All five sources are given with their standard errors, two of them with values that are not determined well enough for a comparison;
14. the missing condition of Theorem 3, that ln σ has a derivative with respect to time. Without it the relation can fail. The counterexample is proved as `slopeNeeded` in `StrengthNotes/Relaxation.lean`;
15. the statement that the relaxation tests EFU-1 at 60 MPa and EFU-2 at 40 MPa creep more slowly than at the minimum creep rate. The creep tests at these stresses were interrupted, and their minimum creep rate is not known.

**Verification of the second review** (the same reviewer). Corrected were:

16. the common points of the pair at 0.2 and 0.4535 %. They had been searched on a grid of stress with steps of 2 %, which misses pairs of points that are close together. With points after 0.3 or 1 h two widths give two common points each, and not one width one. The program now finds all changes of the order of the rates without a grid;
17. the limit of 0.3 for the standard error of ln R, which was not named. Without it, the pair at 0.15 and 0.2 % at 500 °C has common points with slopes that are not determined;
18. the verdict on P14, which was given without the condition that the strength is proportional to the modulus.

**Check of the citations of the textbook** (an independent reader, 240 citations against the sources). Corrected were:

19. Alden, Rohde and Guguloth, cited as having applied Hart's principle. Alden rejected it for aluminium, Rohde found recovery during relaxation, and Guguloth's parameters from relaxation differ from those of creep tests;
20. the figure and the table of Khayatzadeh et al.: relaxation curves from Fig. 4 and creep tests from Table 2.
