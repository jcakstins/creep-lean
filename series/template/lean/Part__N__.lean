module

public import Part__N__.Example

/-!
# Part __ROMAN__: __TITLE__

Put each topic in a file of its own, `Part__N__/<Topic>.lean`, and import it here with
`public import Part__N__.<Topic>`. A topic file imports the earlier parts that it builds on,
for example `public import Part2`. `Part__N__/Example.lean` applies the statements to cases with
numbers. Theorems are in the namespace `Part__N__`. A numbered statement's docstring starts with its
ID in bold, for example `**A1.**`; tools/statements.py lists those.
-/
