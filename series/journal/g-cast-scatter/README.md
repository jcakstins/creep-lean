# Notes on this article

How much does the creep damage of a component scatter between casts, and what can be stated about a
cast that was never tested? How it is built and what the files are: [`../README.md`](../README.md).

- The technical paper computes its components without yielding, at loads near or above the limit load
  of this steel. Here these solutions are used only in normalised form, and `yielding.py` repeats the
  tube and the plate with a metal that yields. Section 4.4, Figure 4 and Table 2 are therefore new.
  They are computations for two shapes and not proofs. Run the script as its first lines say. The
  build reads the stored results in `yielding.json`.
- The yield stresses of the 18 casts are not known. Table 2 shows how much depends on them.
- The paper leaves cast 807 out, because one of its factors is misprinted. It is the cast with the
  shortest lives. The bound for an untested cast uses its life factor, and the text gives the scatter
  with it, its creep rate taken from its tests.
- Also new are the intervals of the factors and the scatter for other creep exponents (Section 4.3),
  the meaning of the probability (Sections 3.4 and 4.5), the elongation of the specimens (Sections
  2.1 and 6.2) and the comparison of tubes with exchanged hoop and axial stress (Section 5.4). The
  last was noticed after the evaluation.
- The long creep tests at 83 to 117 MPa are compared here with the mean law (Section 5.3), because the
  comparison T6 of the paper can use only those at 69 MPa. Two at 110 MPa disagree. The same table of
  the source (ORNL/TM-9896, Table 8) has a test at 35 MPa that is not in the data of the paper. It
  crept far faster than the mean law, so that the hours in Section 4.1 are uncertain.
- `part_9.py` names the equations that are written in the symbols of the article and the numbers that
  the technical paper does not print. The build stops if a number no longer supports what the text
  says of it.
- Five steps that the article or its supplement adds are proved in
  [`../lean/Journal/Scatter.lean`](../lean/Journal/Scatter.lean): the scaling with yielding for one
  yield stress (`yielding_run_faster`; that the solution is unique is assumed), Eq. (12) for creep
  rate and life drawn independently (`variance_of_independent`), Theorem 4(b) for one component with
  any reference material (`untested_cast_one_component`) and the example of three casts after it
  (`reference_from_the_tests`), and the bound for an unknown dependence with the damage in place of
  the creep strain (`unknown_dependence_of_damage`). Not proved in Lean are the dependence on the load
  over the limit load alone with yielding, and the share of groups in Section 3.4.
- The unknown dependence of creep rate and ductility stands only in the supplement. What the article
  says otherwise than the technical paper (yielding, cast 807, T5, the long tests) and the proof of
  Theorem 4(b) are in the first paragraph, `opening` in `article.toml`, because the text of the paper
  is printed as it is. The build adds the sentence "It states 22 results". It counts those of the
  technical paper, so the opening ends with that paper as its subject. The supplement states 19.
- Left out of the supplement: the bound for a scatter band of creep laws, the failure probability from
  two limits of strength, and the chapters on use and on limitations.
