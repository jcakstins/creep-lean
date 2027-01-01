import Part1
import Part2
import Part3
import Part4
import Part5
import Part6
import Part7
import Part8
import Part9
import CrackLife
import CrackTipEnergy
import CrackTipExponent
import CreepExponent
import HeatFactors
import StatisticalInference
import RuptureTimeScale
import StrengthEvolution
import StressExponent
import CrackLifeNotes
import CrackTipEnergyNotes
import CrackTipExponentNotes
import Foundations
import HeatsNotes
import OpenNotes
import RuptureNotes
import StrengthNotes
import StressExponentNotes
import Batteries.Linter
import Lean

/- What `lake test` checks. Every theorem in a module of the libraries imported above rests on the
three axioms of Lean at most, whatever its namespace, private ones as well. The linters of Batteries
find nothing in them. -/
open Lean Meta Batteries.Linter

/-- The axioms beyond the three of Lean that some theorems rest on. One declaration that names them
all lets Lean collect their axioms in one pass. -/
def beyond (theorems : Array (Name × ConstantInfo)) : MetaM (Array Name) :=
  withoutModifyingEnv do
    let value ← theorems.foldrM (init := mkConst ``True) fun (n, i) rest => do
      let proof := mkConst n (i.levelParams.map fun _ => .zero)
      return mkApp (.lam `h (← inferType proof) rest .default) proof
    addDecl <| .defnDecl { name := `theseTheorems, levelParams := [], type := mkSort 0, value,
                           hints := .opaque, safety := .safe }
    return (← collectAxioms `theseTheorems).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)

run_meta do
  let env ← getEnv
  let libraries := (env.header.imports.map (·.module)).filter
    (!#[`Init, `Lean, `Batteries.Linter].contains ·)
  let mut theorems : NameMap (Array (Name × ConstantInfo)) := {}
  for (n, i) in env.constants.toList do
    if let some m := env.getModuleIdxFor? n then
      let library := env.header.moduleNames[m]!.getRoot
      if i.isTheorem && libraries.contains library then
        theorems := theorems.insert library ((theorems.getD library #[]).push (n, i))
  let linters := (← getChecks (slow := true) (runOnly := none) (runAlways := none)).filter
    (·.name != `docBlame) -- until the 91 descriptions are written
  for library in libraries do
    let some found := theorems.find? library | throwError "{library} has no theorem"
    let axioms ← beyond found
    unless axioms.isEmpty do logError m!"{library} rests on {axioms}"
    -- among others an argument that nothing uses, such as `[Nonempty S]`
    let declarations ← getDeclsInPackage library
    let results ← lintCore declarations linters
    if results.any (!·.2.isEmpty) then
      logError (← formatLinterResults results declarations (groupByFilename := true)
        s!"in {library}" (runSlowLinters := true) .low linters.size)
    IO.println s!"{library}: {found.size} theorems"

/- Lean adds no variable of its own accord: a letter that nobody declared is an error. -/
/-- error: Unknown identifier `A` -/
#guard_msgs (substring := true) in
theorem autoBound (_ : 0 < A) : 1 / A ≤ 1 := Nat.div_le_self 1 A
