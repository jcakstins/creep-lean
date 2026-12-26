module

public import Part7.Comparison
public import Part7.OneParameter
public import Part7.Splitting
public import Part7.Failure
public import Part7.Section
public import Part7.Life

/-!
# Part VII: When is bounding creep data safe?

This paper stands on its own: it imports nothing from the earlier parts. The one lemma it shares
with Part II, `family_le_of_max_nonincreasing`, is copied.

| File | Content |
|---|---|
| `Comparison` | two runs that bound every material (A) |
| `OneParameter` | bars, shafts and beams with a fixed axis (B) |
| `Splitting` | the form of a structure in which creep never unloads another point (C) |
| `Failure` | the exact condition for two runs to bound every material (D) |
| `Section` | a section that can stretch and bend; three fibres by hand (E) |
| `Life` | life, competing mechanisms and tests (F) |
-/
