# Corrections to the draft on the guaranteed life of cracks

Corrections 1 to 38 are in [record.md](record.md) under "Corrections after the review". This list continues them. It has the
claims that were larger than their proof.

**Review of the textbook pages** (one independent reviewer). Theorems 1 to 6 and their proofs hold. The reviewer tried to break them with 6000
random cases. Corrected were:

39. "At a constant C\* it is an equality" (Theorem 1). Condition 3 lets Ω rise by more than C\* per new area, and then there is no equality. For
    D = S = q = C\* = 1, a new area of 1 and a rise of Ω by 2, the time is 1 and the bound is 0.5. The text now says that Ω rises by exactly C\* per
    new area, that the fronts have the constant length S and that they move exactly by the growth law. The same was missing in the case of
    equality of Theorem 6, and on the former page `theory.html`. Lean had these conditions (`steady_sharp`, `Transient.sharp`);
40. "The creep law and the ductility are those of Type 316H steel at 550 °C" (the pipe). `example.py` takes the constant A twice as
    high as that of the steel. The text now says so and names the source and the reason, a margin. The times do not change. With the constant of the
    steel itself the times in steady creep would be 1.80 times as long for q = 0.85;
41. "Both values are safe wherever this stops, except for rounding" (the tool for CalculiX). This had no proof. The two principles and the rule for the integrals
    were called textbook results. It is now proved without rounding, with its conditions (`Mesh.two_sides_plane` and `Mesh.two_sides_ring` in
    `CrackLifeNotes/TwoValues.lean`). The code and its rounding are tested and not proved;
42. what one step gives at n = 10. The textbook said "less than a tenth", and the table has 0.10. This text gave no number. It now says "at most about
    a tenth";
43. "A new crack, a longer crack and cracks that join never lower Ω", without the condition that the body can still carry the load. Only the description
    of the Lean file had it;
44. "Limit load only", the name of a column. Theorem 4 also needs D, q, S and the area a₀. The column has another name;
45. S > 0, without which the bound cannot be divided by D S;
46. "Other sources take m = n + 1", without a source. It is Webster and Ainsworth [10], eq. 4.82;
47. the statement that a redistribution time with primary creep must not be used as τ. It had neither a proof nor a source. Both are given, with an example in which
    the bound is false (`shorter_fails`);
48. the growth laws of the pipe table, without units, sources and the exponent 0.73 of the third law. A reader who uses q = 0.85 for it in
    Theorem 6 gets about 53,000 h from 2,100,000 h, and not 240,000 h;
49. rounded numbers. The table of the pipe named τ = 2,900,000 h, and its times were computed with 2,850,000 h. The middle value of the random components is 0.575 and
    not 0.57.

**Contraction hindered in one direction.** `walled_life` and `partly_walled_life` were added to `CrackLife.lean` by another author. The author of corrections
39 to 49 compared them with the text and tried to break them, with 4832 random bundles of wires and with plates in plane strain. They held.

50. "Cracks in plane strain and in bars with hindered contraction. Theorem 4 does not hold for them as it stands." This was too wide. In plane strain the estimate
    U₀ of Theorem 4 is above Ω at the start, but all other estimates are too high by the same factor. So the time of Theorem 4 is still a lower bound
    (`walled_life_free`). It can fail if the strain along y is hindered only in a
    part of the bar. For a bundle of wires with n = q = 1, of which a tenth lies between walls and is cut, the estimates without c give 0.18 and the true time is 0.14. With
    c in U₀ they give 0.055 (`test_the_start_needs_the_factor_if_a_part_of_the_bar_is_hindered`);
51. the two values of the tool, called proved "for bodies of revolution". The theorem (`Mesh.two_sides_ring`) needs a radius above zero in every triangle, so the
    body must not reach the axis. This text and the former page `theory.html` left that out. The tool refuses a body that reaches the axis.

**Second review** (the same reviewer). Corrections 39 to 51 were confirmed. New were four points of the textbook page on the bar with hindered contraction
and on the computed bounds:

52. the sentence that both estimates of the creep power of the bundle of wires are its creep power. At the start the estimate is 0.141 and the creep
    power 0.193;
53. the least time 0.223 of this example, which holds for D = 1. Lean applies the theorem with D = 1.631, and the least time is 0.137;
54. the multiple of a velocity that the tool takes, called the best. The theorem gave its value only. That no other multiple gives more is now proved
    (`best_multiple_greatest`);
55. the label of the statement on blocks of load, which led to a lemma and not to the theorem (`loadBlocks`).

**Check of the citations of the textbook** (an independent reader, 240 citations against the sources). Corrected were:

56. Linkens et al., said to have compared one formula for C(t). They compared three, and that of Ehlers and Riedel was mostly too low.

**Referee of the labels "proved" in the textbook** (fresh context, two readings). Corrected were:

57. the bound of the creep power said to be exact for every bundle of separate wires. It is exact if the ends are plane and parallel and each wire is free to
    contract. Without strain along y the creep power is 0.193 and the bound 0.343, for n = 3 and an uncut section of 0.9 (README, textbook);
58. the value that the tool prints with primary creep, called the time in which secondary creep gives as much creep strain. It is a lower bound of the integral
    of the factor over the time, which is that time only at a constant reference stress (README, `calculix_life.py`);
59. the descriptions of `sub_le_least` and `least_self`, which did not say that the cost of early creep has this limit only without primary creep.
60. the description of `creepPower_walled_bundle`: both estimates are the creep power itself. For the bundle of wires without strain along the second axis the
    estimate at the start is 0.141 and the creep power 0.193. Only the estimate for the area that is not cut, times (√3/2)^(n+1), is exact (Lean comment).
