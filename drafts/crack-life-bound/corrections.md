# Corrections to the draft on the guaranteed life of cracks

Corrections 1 to 38 are in [README.md](README.md) under "Corrections after the review". This list continues them. It has the
claims that were larger than their proof.

**Review of the textbook pages** (one independent reviewer). Theorems 1 to 6 and their proofs hold. The reviewer tried to break them with 6000
random cases. Corrected were:

39. "At a constant C\* it is an equality" (Theorem 1). Condition 3 lets Ω rise by more than C\* per new area, and then there is no equality. For
    D = S = q = C\* = 1, a new area of 1 and a rise of Ω by 2, the time is 1 and the bound is 0.5. The text now says that Ω rises by exactly C\* per
    new area, that the fronts have the constant length S and that they move exactly by the growth law. The same was missing in the case of
    equality of Theorem 6, and on `theory.html`. Lean had these conditions (`steady_sharp`, `Transient.sharp`);
40. "The creep law and the ductility are those of Type 316H steel at 550 °C" (the pipe). `example.py` takes the constant A twice as
    high as that of the steel. The text now says so and names the source and the reason, a margin. The times do not change. With the constant of the
    steel itself the times in steady creep would be 1.80 times as long for q = 0.85;
41. "Both values are safe wherever this stops, except for rounding" (the tool for CalculiX). This had no proof. The two principles and the rule for the integrals
    were called textbook results. It is now proved without rounding, with its conditions (`Mesh.two_sides_plane` and `Mesh.two_sides_ring` in
    `CrackLifeNotes.lean`). The code and its rounding are tested and not proved;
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

No reviewer has read corrections 39 to 49.
