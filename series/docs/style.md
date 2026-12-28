# How a paper is written

This page is the standard for the text of every paper: title, abstract, headings, body, captions,
tables and the words inside figures. The register is that of an engineering journal: formal,
impersonal and dry. `tools/wording.py` enforces what a program can see. A referee reads the rest.

A change of style never changes a claim. Every condition of a result stays in every sentence that
repeats it. The words change; the set of cases that the sentence covers does not. A summary
therefore takes the sentence on a result from `claims.toml` ("Claims" in
[`verification.md`](verification.md)). What is written around it gives the context, the method and
the limits, and no result.

## A paper stands alone

- A paper never speaks of a series, of parts, or of "earlier" and "later" papers of the project.
  Its own earlier results are cited like any other source: "the bounds derived in [13]", "Cakstins
  [13] derived bounds for constant moduli". The words "Part VII" and "this series" are not printed.
- What a paper takes from another one is stated where it is used, with the citation.
- There is no section or table on the place of the paper among others. The literature review in the
  introduction covers it.

## Title and abstract

- The title and subtitle are noun phrases that name the subject, the method and the material.
  They are not questions and not findings. The title stays on one line, and the subtitle
  holds the rest: `tools/wording.py` refuses more than 52 characters, and `tools/papers.py typeset`
  fails if the letters are still too wide.
- The abstract runs: the engineering context, the gap, the method, the principal results with their
  conditions, the quantitative findings, the implication for assessment.
- The first sentence names the component, the material and the service environment. Not "A steel
  tube in hot gas takes up carbon while it carries its load", but "In the UK's advanced gas-cooled
  reactors (AGRs), Type 316H stainless steel boiler components are carburised by the carbon dioxide
  coolant while they carry service loads".

## Headings

- A heading is a noun phrase that names the content: "Background", "Constitutive formulation",
  "Energy bound on creep damage", "Finite element implementation", "Limitations".
- No question, no clause, no verdict and no instruction. None of these: "The question", "What is
  claimed", "What is known already", "Place in the series", "How to use it in a finite element
  program", "Any body whose metal changes", "A layer that forms under load never leads".
- The same holds for the bold words that open a paragraph or a list item, for the titles of
  theorems, for column heads of tables and for panel titles of figures. A paragraph after a theorem
  opens with "Interpretation." or "Remark.", or simply starts.
- A caption opens with a noun phrase that names what is shown, its geometry and its conditions.

Usual sections: Introduction (background, literature, objectives and contributions), formulation,
theoretical results, numerical application, discussion or implications for assessment,
verification, limitations, the statement on AI, appendices.

## Sentences

- Impersonal: "the present work", "it is shown that", "is assumed". No "we", "our" or "us", and no
  address to the reader ("take", "look at" as chat). The imperative of mathematics stays: "Let $x$
  be".
- Established terms, one for each thing, defined at first use. Everyday words for technical things
  are replaced:

| Not | But |
|---|---|
| metal, plain metal (below or without a layer) | bulk material, uncarburised material |
| a layer that was there before the load | pre-carburised layer (carburised before loading) |
| a layer that forms under load | layer formed in service, layer formed under load |
| part, piece | component, specimen |
| hot gas | carbon dioxide coolant, carburising environment |
| run | solution, analysis, simulation |
| the truth | the actual solution |
| safe | conservative |
| stiffer, stronger, more brittle metal | higher elastic modulus, higher yield stress, lower creep ductility |
| creeps no faster than | has a creep rate that does not exceed that of |
| hardly matters | has a minor influence |
| x times less | lower by a factor of x |
| we found no source | no published source was identified |
| usual assessment | homogeneous assessment with reduced ductility |
| in the end | at steady state, at the end of life |
| energy from nowhere | energy released in excess of the work input |

- Sentences may be longer than in a manual, but each carries one statement and its conditions.
  No contractions, no rhetorical questions, no slogans, no emphasis for effect. Italics mark a
  defined term at its first use.
- Results are reported in the present tense, what was done in the past tense or the passive.
- "Conservative", "always", "never", "any", "bounded by" are claims. They stand only with the proof
  and its conditions. "Conservative" says for what: stress, creep strain, damage or crack growth.
- "Higher" is not "at least as high". "At every instant" is not "at each stress". "Not increased" is
  not "reduced".

## What does not change

Equations, numbers, the names of results and equations in the code, the Lean text, the notice that
the paper was produced with AI, and the statement on AI and verification. The formal statements of
theorems are already formal: only everyday words in them are replaced, one by one. Every result
whose printed statement, title or proof changes is reviewed again (`docs/verification.md`).
