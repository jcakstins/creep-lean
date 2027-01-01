# Corrections to the draft on the stress exponent of steels

The table numbers are those of the present [record.md](record.md).

**Before the first review.** A thermally activated obstacle was first proposed as the explanation of the high exponent; it failed P2. An agreement of the exponent calculated from the creep law of γ-iron with one cast was a coincidence (P8). Tests that the data set contains twice had been counted twice.

**First review** (two reviewers, theorems and data). No theorem was refuted, and all numbers were reproduced. Corrected were:

1. the exclusion of obstacles proportional to the modulus, stated without the condition that thermal activation does not contribute;
2. the application of Theorem 9 to regions with a constant reduction of the rate, for which its integral diverges;
3. a pair of temperatures without a common stress range, on which the exclusion of bypass had rested;
4. further extrapolations: the comparison with γ-iron, the activation energy of the Type 304 casts, Q at n = 3, and the prediction of slow tests from fast tests; a statement on molybdenum is withdrawn with them;
5. the outcome of P3, P4 and P6, reported too favourably;
6. the normalisation of the modulus (1810 K), and the unit of the rates of reference 35.

**Second review** (two other reviewers). No theorem was refuted. Corrected were:

7. the conclusion that the high exponent describes a transition between two regimes. It had been inferred from the rise of R/σ³, which only restates the mean exponent. It is withdrawn;
8. the conclusion on Type 316H, which holds only for the assumed activation energy of diffusion. A rate-controlling process with about 460 kJ/mol had not been named. Theorem 7 and the free activation energy in Table 1 replace this conclusion;
9. the values of θ of Grade 91 at the intersection of the two fits of the source. The source divides its data at 50 % of the 0.2 % proof stress, so that one fit was used outside its range. The evaluation at 200 MPa was also outside the tests of plate and pipe at 600 °C;
10. the simulation. Its values in the steep range depend on the size of the cell and the time step, which had not been stated. The comparison of its exponents with the Type 304 casts is withdrawn;
11. missing conditions: β_j ≥ 0 and its violation by bypass, m = 1, σ < s_m in Theorem 12, an error-free curve in Theorem 8, and the scaling of all lengths of the simulation with 1/σ;
12. undeclared or wrong selections: cast 796 was missing in the second interval of Table 7, two tests of alloy A709 at 850 °C in Table 1, and six tests with different times to rupture had been removed as duplicates. The pairs of alloy A709 had not been reported. The errors of θ had neglected the correlation between n and Q;
13. the description of all criteria as written in advance, although P6 and P7 had been tried on one case.

**Third review** (one further reviewer, Theorem 7 and Grade 91). Theorem 7 and the readings of the figure were confirmed. Corrected were:

14. the conclusion that the strength of Grade 91 decreases faster with temperature than the modulus. It is valid only for a strength that depends on temperature only. A strength that decreases with the duration of the test describes the data about equally well. Theorem 7 (e), description (v) and Table 3 were added;
15. the result for the pipe, which depends on the tests at 600 °C. Table 2 had shown only selections of temperatures that support the result;
16. the description of P9 as a test on data that had not been evaluated. Values of θ from the fits of the source to the same tests were known;
17. description (iv), which had k = 3 fixed and did not exclude an activation free energy that increases with stress;
18. the statement that a single activation energy is excluded, without the condition of constant stress;
19. missing conditions in the consequence of Theorem 7, and the temperature range of the values in Table 4.

**Fourth review** (one further reviewer, Theorem 7 (e), Table 3 and the complete text). The equations of Theorem 7 (e) were confirmed. Corrected were:

20. Q₀ in Table 3. It had been taken at constant ratio of stress and modulus, and the theorem defines it at constant stress. The ratio (Q₀ − Q_c)/n₀ is 22, 47 and 41 kJ/mol, and not 16, 41 and 35;
21. the number of constants of description (iv), which was one too high;
22. the temperature range of the plates, which were evaluated at 575 and 625 °C only;
23. the summary for the pipe, for which the strength that decreases with the duration of the test is the better description;
24. the list of remaining mechanisms, which had been given as complete;
25. the prediction for tests at constant microstructure, and the candidates for a strength that depends on temperature only;
26. missing conditions of Theorem 7 (e), a test of the tubes at 725 °C that had been left out without notice, and the title.

The corrections 20 to 26 have not been reviewed again. The simulation with several sizes of the cell was calculated after the reviews. For S = 100 and cells with L = 22 and 30 its values agree with the independent runs of the second review.

**Tests with changes of stress and with previous exposure** (Theorems 13 and 14, Tables 11 to 14, added after the fourth review):

27. a statement of the version before. It called Q_i and n_i of class (e) predictions of Theorem 7 (a) with ΔQ₀/Δn₀ = θ_μ. The exponent after increments of stress shows no significant trend with stress, so that this ratio is not determined.

**Fifth review** (two reviewers, one for Theorems 13 and 14 and the conclusions, one for the data). Theorems 7 (e), 13 and 14, all readings of Hayakawa et al. and the calculations were confirmed. Corrected were:

28. the exclusion of strengths that depend on temperature only, by n_i ≠ n_m. Theorem 7 concerns the minimum creep rate. Theorem 14 belongs to its class (a) and has n_i > n_m. Only a microstructure that is the same at all stresses is excluded. The sixth amendment of the plan contains the same error;
29. the exclusion of a strength that depends on temperature and duration only, class (e). Only description (v), with one exponent at constant microstructure, is excluded with the constants of pipe and tubes. A reviewer showed, and a fit in `changes.py` confirms, that an exponent increasing with stress describes the tests of heat 30394;
30. the missing condition of Theorems 13 (a) and 14 that the factor σ^k responds without delay. The values of γ derived with k = 3 are deleted, and the interpretation by the mobile dislocation density is added;
31. two rates at 593 °C and 110 MPa that were not minimum values, because the tests were in progress. The ratios at 124 MPa are at most 1.57 and 1.26, and not 1.8 and 1.9. The verdicts of P10c and P11 change;
32. data that had been left out: the test of heat 30176 at 649 °C and 103 MPa without exposure, the second published rate of the test at 649 °C and 76 MPa, the reference specimen exposed at 538 °C for 193 MPa, and the ratios at 145 and 159 MPa after 25,000 h;
33. the conclusions of the two ORNL reports, which state no or a minimum effect of exposure and had not been mentioned;
34. the conclusion from electron microscopy, which combined two heats that do not behave alike. It is deleted;
35. the description of the increments of stress. The rates were measured after a transient of about 100 s, and not immediately;
36. the error of the mean n_i, the composition and the Burgers vector given in the source, and the conditions of temperature and duration in the abstract.

**Sixth review** (one further reviewer, the evaluation of the data of Type 316H, of Table 11 and of Table 12). No reading was refuted, and all numbers were reproduced. Corrected were:

37. the exclusion of a microstructure that is the same at all stresses, and with it the verdict on P10a. It rested on the mean of n_i over all strains, which was chosen after the values had been read. Table 11a contains four other choices. n_i exceeds n_m in each, by 1.7 to 5.1 standard errors at one temperature. At the lowest creep rate alone, to which the theorem refers, the difference is 2.0 and 1.9 standard errors. The data speak against a constant microstructure, and do not exclude it by the criterion for every choice;
38. the number of specimens. Six are used for the comparison, and not seven;
39. the range of stress in the advice on exposed steel, given as 159 to 193 MPa. At 193 MPa no test without exposure exists. The advice holds for 593 °C and 159 MPa;
40. the outcome of P11, which was missing in the abstract. The criterion is not satisfied. The dependence on the exposure rests on one stress, chosen after the rates had been read;
41. the standard error of the factors in Table 12, which contains the scatter of other tubes only. With the scatter of the fit to heat 30394 the factors exceed 1 by 2.4 and 4.2 standard errors instead of 3.0 and 5.3;
42. the comparison of the descriptions of Type 316H. The text named bypass only as unfavourable for heat HEDL2990 between 538 and 760 °C. In the same range the athermal strength has an AICc of 11 above the best description. Both results depend on the tests at 538 °C;
43. the χ² test of the activation energy of Type 316H, which treated pairs with common tests as independent and did not show the effect of the two excluded pairs. With the covariance the value is 464 ± 10 kJ/mol, and with the excluded pairs 460 ± 10 kJ/mol;
44. the statement on the activation energy of Grade 91, given without the condition k = 3;
45. the order of descriptions (iv) and (v), which were formulated after the data had been seen, and the reason for the open markers that were not read.

The page `theory.html` still contains the wording before the corrections 37 and 39.

**Check of the citations of the textbook** (an independent reader, 240 citations against the sources). Corrected were:

46. Weertman (1957), p. 362, cited for the exponent of 3. Its law gives 4.5 at low stress. The exponent of about 3 is in his second paper of the year, p. 1185;
47. the slope of the boundary between two mechanisms, said to be given by Frost and Ashby. They give the condition of equal rates only;
48. the friction stress of Kondo et al., which explains most of the increase of the activation energy and not that of the exponent;
49. the shear modulus "of ferrite", which is that of 1 % Cr-Mo-V steel in the source, and 280 kJ/mol "of austenite", which is the value for Types 304 and 316;
50. the figure of Hayakawa et al. from which the internal stress was read (Fig. 7), and the powers of the dislocation density, which are fits made here and not results of the authors;
51. the strength of bypassed particles, proportional to the root of their volume fraction at a constant radius and not at a constant number.
