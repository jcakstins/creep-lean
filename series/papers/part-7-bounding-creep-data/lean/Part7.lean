module

public import Part7.Comparison
public import Part7.OneParameter
public import Part7.Splitting
public import Part7.Damage
public import Part7.Hardening
public import Part7.LockedIn
public import Part7.WeakForm
public import Part7.Layer
public import Part7.Failure
public import Part7.Section
public import Part7.Life
public import Part7.Continuum
public import Part7.Tube
public import Part7.FiniteElement
public import Part7.OneRun
public import Part7.Tensor
public import Part7.HeldBar
public import Part7.Existence
public import Part7.Metal
public import Part7.Example

/-!
# Part VII: Creep damage bounds for a material scatter band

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
| `Continuum` | two runs for a continuous body, without a mesh (G) |
| `Tube` | a thick tube under pressure, from its equations (H) |
| `FiniteElement` | the redistribution matrix of any finite element model (I) |
| `OneRun` | one run bounds every material, in any structure (J) |
| `Tensor` | stress tensors, Hooke's law and von Mises creep in any finite element model (K) |
| `HeldBar` | a relaxation test: a bar held at a fixed length, with delayed elastic strain (L) |
| `Damage` | one run bounds the creep damage by ductility exhaustion (M) |
| `WeakForm` | from equilibrium to the weak form, and the bounds of J and M without a mesh (N) |
| `Layer` | what a layer does to the creep of a wall, by its share of the area (O) |
| `Existence` | every load gives one creep history, in any supported structure (R) |
| `Hardening` | metal that yields and hardens, under any loads, from any residual stress (P) |
| `LockedIn` | steady loads, thermal and weld stresses, and all creep rates from one run (Q) |
| `Metal` | P and Q in full, for a metal that yields and hardens as von Mises and Prager say |
| `Example` | every statement above that has conditions, applied to a case with numbers |
-/
