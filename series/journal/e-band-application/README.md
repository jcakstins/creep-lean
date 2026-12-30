# Notes on this article

How close is a bound on creep damage for every material within a scatter band, for which materials
are upper-bound creep data conservative, and do published tests confirm such a band? How it is
built and what the files are: [`../README.md`](../README.md).

- The article separates three kinds of material. For **one cast whose creep rate is a constant
  multiple of the reference** the highest rate gives the largest damage under a steady load and
  without yielding (Proposition 4). The ductility at a point may depend on the stress only: Lean has
  a damage rate that is the factor times a function of the stress. This is not in the technical
  paper. It is proved in
  [`../lean/Journal/Band.lean`](../lean/Journal/Band.lean) (`one_cast_le_fast`, applied in
  `one_cast_applies`), and the supplement gives the proof in its first paragraph, `opening` in
  `article.toml`. For **one cast with another dependence on stress**, and for **a creep rate that
  varies within the component**, there are computations and no proof.
- `trials.py` computes what the technical paper does not have, with the tested code of that paper,
  and stores it in `trials.json`. Its first lines give the tasks and their times. New are the bounds
  from ordinary solutions for the section, the plate and the wall, the smaller region, other trial
  solutions and the measured scatter in the pipe, the creep laws of one cast, and the numbers on the
  conditions (stresses at the corner, tubes by separate ranges, relaxation readings outside the
  creep tests).
- `part_7.py` takes the numbers from these results and from those of the technical paper. The build
  stops if a number no longer supports what the text says of it.
- Theorems 1, 2 and 3 are Theorems 3, 4 and 1 of the companion article,
  [`../d-band-theory`](../d-band-theory), which cites Proposition 4 from here. The numbers have to
  be changed in both if one is renumbered. The section with six fibres stands in both. Here only
  the materials of one cast are added to it.
- The hoop strains here are total strains. The companion article gives creep strains, so that its
  percentages for the plate are higher.
- The limits on the use of the results are in Sections 5.1 and 7.2. The wall is loaded above the
  proof stress of its bulk and calculated without yielding, the creep law of the pipe is mostly
  extrapolated, and the delayed elastic strain in the relaxation tests was added afterwards. The
  criterion for the range of the tube tests was in the first version of the code. Nothing records
  whether it was chosen before the result was known.
- Of the sources on uncertain material data only the introduction of Hlaváček (1996) was read. Chen,
  Engelhardt and Ponter (2003) is known from its abstract, and the book of 2004 from the description
  of its publisher.
- Left out of the supplement: the carburised wall and the thin layer of the technical paper, and its
  advice for creep models.
