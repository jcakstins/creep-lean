# What was wrong

A record of the faults found in papers that were called finished. It is kept so that the same fault
is not made again, and so that a reader of an earlier copy knows what to distrust.

Each entry says what the paper claimed, what is true, how the fault was found, and which check finds
it now. "A referee" in the last column means that no program can find it: a reader has to compare
the sentence with the statement. A fault goes in when it changes what a reader would believe.
Typing errors do not.

## December 2026: the first audit

All eight papers were read against their Lean statements, one condition at a time. Each stood in the
repository at commit `bee516a` as finished. Every proof was valid, and Lean accepted all of them. The
faults were in what the statements said, or in what the text said about them.

### False or empty

| Paper | It said | What is true | Found by | Found now by |
|---|---|---|---|---|
| I, sensitivity of the damage to the creep rate | Holds with constant shelves | Only if the ductility changes as the stress relaxes. If it stays at the edge of a shelf, the damage has two different slopes and no derivative | Numbers for exponents with this property | A random test, and a referee: the condition stood in Lean and not in the text |
| I, held mean stress | With enough constraint the fastest creep law is the worst, whatever the ductility | For a rate exponent below 1. Above it the damage can first fall as the rate rises | Numbers with an exponent of 1.2 | A referee, by comparing the hypotheses |
| I, primary creep with a primary load | The order of the damage holds for a creep rate that does not fall with stress above the primary stress | The rate has to have this property at every stress, and be continuous. The R5 form of the ductility needs its constants positive | A counterexample by hand | A referee, by comparing the hypotheses |
| I, larger follow-up factor (introduction, README) | It is the conservative choice exactly when n₁ ≤ 1 + m₁/n | For Norton creep with an exponent above 1, no primary load and a ductility without shelves. On a lower shelf it is conservative whatever n₁ is | A case on the lower shelf, and a case with an exponent of 0.5 | A referee, by comparing each summary with the theorem |
| I, larger follow-up factor with a primary load | The rule does not extend to strain hardening when there is a primary load | It does if the ductility depends on stress only and does not rise with it. It can fail if the ductility depends on strain rate | A referee, by comparing the sentence with the theorem | A referee |
| I, larger follow-up factor with strain hardening (introduction, README) | It is the conservative choice without a primary load if n₁ ≤ 1 and m₁ ≥ 0 | The theorem also asks that the secondary stress exponent is at least 1 and not above the primary one. If it is above, the damage can fall: with a primary exponent of 1 and a secondary one of 10 it fell by 23 % in one case when the factor was doubled | A referee, on the third reading | A referee, by comparing each summary with the theorem |
| I, damage grows at most in proportion to the follow-up factor | For a ductility whose reciprocal is continuous in stress from zero | That leaves out the paper's own ductility without shelves, which is zero at zero stress for the exponents used. The proof needs it only at the stresses of the dwell | A referee | A referee |
| I, damage grows at most in proportion to the follow-up factor (introduction, README) | If there is no primary load | The theorem also asks for a creep law without strain hardening. With hardening the damage can grow faster: in one case a doubled factor gave 3.5 times the damage | A referee, with two methods | A referee, by comparing each summary with the theorem |
| I, stress-modified ductility under a held mean stress | It rises as the stress falls | At a fixed strain rate. Along the dwell the strain rate falls too, and the ductility with it, only more slowly than without the stress term | A referee, by putting in the exponents | A referee |
| III, layer that hardens under load | Proved in Lean, for any course of hardening | The Lean theorem was **empty**: its conditions contradict each other for a layer stronger than the bulk, because Norton's law was compared at compressive stresses too, where the order turns round. The result is true, and is now proved with conditions that can be met | Setting the stress to −1 in the condition | `statements.py --all-applied`: the theorem has to be used on a case with numbers |
| III, summary | A specimen carburised before loading creeps up to about 0.4 % strain more in its layer | At most 0.34 % in the published cases. The 0.4 % added the largest of one term to the largest of another, from two different specimens under two loads | Working out the sum case by case | A referee. The number now comes from one case at a time |
| III, thin layer | The hoop stress of the layer before the steady state is 4/17 of the difference in axial stress | Only while the strain has come from uniaxial flow, as after a loading in which the core yields and the layer stays elastic. It fades in the dwell | A calculation with the full flow rule | A referee |
| III, steady state of a round bar | Slices joined only at their ends are enough | In the steady state. Before it the layer has a hoop stress | A referee | A referee, who asks at which time a sentence holds |
| III, hoop compression at the surface | 33 to 87 MPa before the steady state, at 240 MPa | 2 to 51 MPa. The upper values took the plastic strain of loading as axial, also in a layer that yields. With the flow rule of von Mises the rings flow together and at most 19 MPa of compression is left, which can turn to a tension of at most 21 MPa in the dwell. No finding of the paper used it | A calculation of a thin layer with the flow rule | The same referee. The study now loads the rings with the flow rule |
| III, order of cracking | The creep strengths of the slices do not matter | They enter through the margin 2a. Slices whose ductilities are closer than that can crack in the other order | A constructed case of four slices | A referee's test, which keeps the case |
| II, partner that creeps faster | A bar whose partner creeps faster carries more stress | Only while the partner is in tension. In compression it is the other way round. The Lean condition could not be met by two different Norton laws | A case in the paper itself that contradicts it | `--all-applied`, and a random test over both signs |
| II, bar that gains stress | Nothing like the single-point bound holds for it | The single-point equation bounds its stress from below | A comparison of the two equations | A referee |
| II, many bars | The constant of the bound does not depend on the size of a slice | It does not change when a slice is cut into thinner ones. It does depend on the share that the layer has as a whole. For Norton creep with one exponent, after elastic loading, it stays bounded as the layer gets thinner | A referee | A referee. Both halves are now theorems |
| II, bound on the creep strain | Proved in Lean | Lean had it for the stress and the total strain. The step to the creep strain was in words only. It is now proved for each bar | A referee, by comparing the conclusions | A referee |
| II, energy theorem of Boyle and Spence | Its bound on the stress of a layer grows as the layer gets thinner | For one slice of a layer that is cut. For a layer of one bar it gives the same as the movement in one direction, and the theorem of this paper for many bars gives Z times that | A referee, by hand | A referee. It is now a theorem |
| II, bound on the creep strain (abstract, introduction, README) | Holds for any creep law that does not decrease with stress | The rate has to depend on stress alone. The theorem says so. With primary creep it is not shown | A referee, by comparing each summary with the theorem | A referee |
| II, single-point equation (abstract, README) | It bounds the stress of each bar | It is shown for two bars, with the bar's own steady-state stress as the primary stress and the elastic follow-up factor of the two bars. In a layer cut into slices a slice can break it | A referee, by comparing each summary with the theorem | A referee |
| II, stress of the slices inside the layer | It rises above its steady-state value and then falls | It falls below its steady-state value and then rises again | A referee, by plotting the stored case | A referee |
| II, lowest creep rate that a test records | Close to the steady rate even if the test ends early | If the test lasts at least about one time constant. A test that ends after a tenth of one can give up to 1.9 times the steady rate | A referee, by ending the test early | The study stores the rate for both lengths |
| II, range of the creep strain about the steady-state line | −0.05 to +0.2 % from the published proof stresses | That is for a layer with 2.0 and 2.7 times the stress of the bulk after loading. Single specimens give 1.3 to 3.1 times, and −0.18 to +0.23 % for the deeper layer | A referee | The study computes both |
| IV, summary | The layer changes its own damage rate only through the creep rate and its uniaxial ductility | At the outer surface, in the steady state. Below it the factor for the stress state changes too, by 18 % in one tube that was tried | A referee | A random test, which keeps this case |
| IV, closed ends | Holds for any creep law that follows the von Mises stress | If the wall creeps at every radius. Where a law has a threshold that is not reached, the axial stress is not fixed | A referee | The same |
| IV, rings in parallel | The stronger ring carries the greater stress | In the steady state it carries the greater stress reduced for the radius. A weak ring at the bore can carry more | The paper's own solver | A random test over the printed conditions |
| IV, triaxiality in a layer that hardens towards the surface (abstract, introduction, README) | The layer does not raise it above that of the plain wall | It does not raise it above that of a wall of one strength, in the steady state. If the wall without the layer gets stronger towards the outside, it can be higher | A referee, with a wall of graded strength | A referee |
| IV, prediction for a tube test (abstract, introduction) | A damage of one at a hoop creep strain of 0.54 to 1.0 % | For a tube with closed ends that is in its steady state from the start. Added up from loading, the lowest 0.54 to 0.59 % becomes 0.58 to 0.63 %, and the diameter then shows 0.66 to 0.73 % | A referee, by adding up the damage from loading | The study computes both |
| V, follow-up runs | At a strain range of 3 and with follow-up, the hard slices start lower | The range was that of the whole structure. The section itself saw 2.0. At equal ranges of the section, follow-up does not change the start at which a slice with a yield stress below the range settles | Reading what the program set | A referee. The study now sets the range of the section |
| V, summary | The hardest slices start their dwells lowest | Only among slices that do not yield both ways. A soft one that does can start lower: at a range of 3 the yield stresses 1, 1.5 and 1.8 start at 1, 1.5 and 1.2 | A referee | A referee |
| V, steady start of a dwell | Holds from any first dwell, and for any creep law that is positive in tension | The first dwell must not start in compression, and the law has to be zero at zero stress and not fall with stress | A referee | A random test over the printed conditions |
| V, slice that creeps more | A slice creeps at least as much as the bulk if the criterion holds | Only if the slice is at most k^(1/n) times as stiff as the bulk | A counterexample with k = 1 and a modulus 1.3 times as large | A random test over the printed conditions |
| V, creep before a slice yields in compression | At most its first elastic strain, however many cycles | Under strain control. With follow-up the strain of the section grows in each dwell, and the slice can creep more | A referee | A referee. A test keeps the condition |
| V, cycle with follow-up | Unloading takes the stress of a slice down by the full range | Only if the unloading also takes back the strain that the section gained in the dwell. The paper now says that it assumes this | A referee | The same |
| V, strain ranges for Type 316H (abstract, introduction, README) | The surface of the layer has no more creep strain per cycle than the bulk up to 0.48 %, and at least as much above 0.53 % | With the modulus of the bulk taken for the layer as well. A layer 1.31 times as stiff, the ratio of moduli in the author's thesis, gives 0.40 and 0.41 % | A referee, by putting in another modulus | A referee. The study computes both |
| V, creep strain of a slice with follow-up (abstract, introduction, README) | At most the mean creep strain plus its own elastic strain at the start | If slices yield in the dwell, this holds for the creep strain and the plastic strain together. For the creep strain alone the excess can be larger | A referee, with a layer of 30 % of the section | A referee |
| V, follow-up factor of the layer | The layer sees a larger factor than the structure gives | Only a slice that creeps more slowly than the mean, such as the surface slice in the steady cycle at a range of three bulk yield strains. A layer that starts its dwell high sees a smaller one | A referee, by computing the factor | A referee |
| V, numbers without the length of the dwell | The surface has 5.8 times the creep strain of the bulk at a range of six yield strains | For a dwell in which the bulk relaxes to 0.7 of its yield stress. For a shorter one, to 0.9, it is 14 times | A referee, with another length | A referee |
| VI, start of creep crack growth | The sum used for C(t) is never less than the usual interpolation | Only at a steady stress and creep rate, and if the interpolation starts from the elastic length. With the creep length at both ends, the sum was 5.1 for a shallow crack where the interpolation gave 11.4 | Numbers from the paper's own range, and a referee | A random test over the printed conditions, and a referee |
| VI, strong layer that a crack has crossed (abstract, conclusions, README) | It acts like a small extra depth. The conclusions added: of about (M − 1) times its own | The bound is a crack of the depth (a + δ)²/a with δ = V(M − 1)t. That is more than 2δ deeper. With the depth a + δ the stress intensity factor is 1.63 times that of the bulk stress alone, where the exact one is 2.42 times (M = 2.73, an elastic edge crack 5 % deeper than the layer). The formula in the theorem was right | A referee, with numbers for a crack just past the layer | A referee, by putting the words of the summary into numbers |
| VI, assessment with bulk properties | Safe | For cracks whose weight does not fall towards the tip. In a tube, one tabulated case exceeds the bound on the part of the extra stress by 2 % at 0.8 of the wall. For a long crack along a tube, where the wall can rotate, an estimate exceeds it from about half of the wall | A referee: the condition stood in the theorem and not in the summary | A referee |
| VI, tables for tubes | They meet the condition on the weight to half the wall | The tables do not give the weight. To half the wall, three falling stresses stay below the bound | A referee | A referee |
| VI, growth in one dwell | At most 0.14 mm in the example | With the driving lengths of the start. They rise as the crack grows, and the bound is then 0.18 mm | A referee, by letting the depth change | A referee. The study now computes both |
| VI, life | In proportion to the ductility | The growth load to a given depth is. The time is at a steady stress and creep rate, and not in general. In primary creep at a steady stress, with the paper's creep law and q = 0.85, twice the ductility took 3.9 times as long | Two loads in turn by hand, and a referee | A referee |
| VI, share of the ductility of the layer that growth uses up | It does not depend on the ductility, and a layer that holds a crack is crossed long before ductility exhaustion | The first at a steady stress and creep rate. The second for the conditions of the tests. At 10 MPa in a layer of 0.2 mm the ductility runs out first | A referee | A referee |
| VI, worst cast for growth in a dwell (discussion) | The cast that relaxes the stress to one ratio | Among casts with Norton creep and the same exponent | A referee | A referee |
| VI, thin wall (conclusions, README) | The ligament collapses before the crack fractures, at any stress | Shown for cracks up to 0.8 of the wall | A referee | A referee |
| VI, share of life beyond a depth (conclusions) | At least its share of the logarithm, for any growth constants | For uniform material, a crack that is shallow against the wall, and q from 0 to 1 | A referee | A referee |
| VI, test on the shape of the curve of depth against growth load | It needs no constant of the growth law | It needs the exponent q, because the growth load does. For the values that were tried from 0.1 to 1 the finding from the tests stays the same | A referee, with a case where a wrong q bends a straight line | A referee. The study now computes the line for five values of q |
| VI, shape of the measured depths (abstract, conclusions, README) | A single crack in uniform material cannot give the straight line | One that starts far shallower than 0.1 mm cannot. A crack that starts at 0.126 mm fits the depths almost as well as the line. The body gave the condition on the start | A referee, by fitting the published depths | A referee. The new test keeps the case |
| VI, brittle layer and close neighbours | Together they explain the straight line, and neither does alone | Only with the measured ductility and the growth constants of the literature. One crack behind a brittle layer fits as well if the ductility of the bulk is 130 %, where 21 % is measured | A referee, by leaving the ductility free | A referee. The study now computes this case |
| VII, locked-in stress | Its work on the creep is never more than the elastic energy stored at the start | Only while the temperatures are steady. Each heating can store the energy again | A bar heated and cooled | A random test, and a referee who looks for what is held constant |
| VII, bar held at a fixed length | An upper limit for the stress | The words gave a limit that the true stress passes. Lean and the program had the right one | Numbers for one bar | A referee, by comparing the formula term by term |
| VII, two runs | The difference between them grows with time | Not in general. It can go to zero | A held bar | A referee: the sentence had no source |
| VII, everything fast | The worst case for the damage of a structure with one displacement | For the creep strain. For the damage only if no stress changes its sign | Two bars with a thermal strain that is taken off | `links.py`: the sentence needs a source |
| VIII, bars loaded above yield | The theorem for the whole life covers them | It does not: the metal beside the layer flows again, which is not a function of the stress. The strain can be several times the bound | A calculation of the two sections | A referee, by looking inside the definitions |
| VIII, steady bound | Exact for a bar if one constant is small | Exact for one value of that constant, which the paper now gives. For a small one it grows without limit | SymPy and numbers | `links.py`: the step in SymPy did not support the sentence |
| VIII, metal that swells | Allowed for in every theorem | Not in the two on locked-in stress and steady load. A layer that swells as it forms stores energy again | Two bars held together | A random test, and a referee |
| VIII, table of bounds | Numbers for a layer that takes 20 000 h to form | The worst cases found are up to 5 % lower, and the bounds up to 12 %. While the metal changed, the program already gave it the wide scatter of the finished layer, so it could creep up to 44 times faster than it does | A new test that compares the program with a new theorem | The same test |
| VIII, usual assessment | Safe for a layer that forms under load | If the layer creeps no faster than the metal beside it | Comparing the hypotheses | A referee |

### Claims about the checks themselves

| Paper | It said | What is true | Found now by |
|---|---|---|---|
| I | A script tries every Lean statement with numbers | 13 had no check | `reviews.py`: each result has a test of its own |
| II | The inequalities of three theorems are asserted in all cases | One of them was asserted in one case | `links.py`: a claim about a check names the check |
| I, III | A seal covers the statement and its proof (the first version of `reviews.py`) | For 14 results that are printed inside a list it covered the title only, and for Parts I to IV no derivation in an appendix | `reviews.py` counts how often each result is stated, and refuses to seal one that it does not find |
| III | Two steps of the algebra were checked | They held by construction, whatever the formula was | A referee. A step has to be able to fail |
| V | The identity for the creep strain held in every run | The program compared a formula with itself | The same |
| VIII | Random courses of the layer were tried, and a step has the properties at its end | Four fixed courses, and the properties at the middle of the step | The same |
| I, III | `statements.md` has the exact text of each statement | Two were cut off before the conclusion, at a `let` | `statements.py` asks Lean for the statement, and no longer reads the source as text |
| I | A seal covers the counterexample to a theorem on hardening | It did not once the first words of the paragraph ran over two lines of the source. The tool read only the first | `reviews.py` reads all of a paragraph. A planted case has its first words on two lines |

### What they have in common

- **A condition that is in Lean and not in the text** was the most frequent fault. It is why the
  referee asks first which hypotheses are not printed.
- **Compression.** Two faults come from an order of creep rates that holds in tension and turns
  round in compression.
- **What is held constant or equal.** Three come from a temperature, a swelling or a modulus that
  the proof keeps constant, or equal in two parts, without the text saying so.
- **Sentences around a theorem.** The statement was right, and the summary, a caption or the
  paragraph after it said more.
- **Numbers of two cases in one sentence.**
- **A check that cannot fail** was offered as evidence.

Many smaller gaps were closed at the same time: a formula without a source, a hypothesis of
continuity that was not printed, "more" for "not less". They are in the history of the papers.
`links.md` of each paper now shows where every equation and claim comes from.

## How to add an entry

One row: the paper and the result, what it said, what is true, how it was found, what finds it now.
Then look for the same fault in all papers. If a program could have found it, plant it in
`tools/tests` and write the check. See [`verification.md`](verification.md).
