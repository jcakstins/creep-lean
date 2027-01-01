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
find nothing in them. Every statement means what it looks like, and its hypotheses do not plainly
contradict each other. -/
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

/-- The classes of which an expression uses another instance than the one that Lean finds. Lean
shows `x ≤ y` in the same way for both, so that a reader takes it for the usual order. -/
def ownInstances (e : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  forEachExpr e fun e => do
    unless e.isApp do return
    let binders := (← getFunInfoNArgs e.getAppFn e.getAppNumArgs).paramInfo
    for argument in e.getAppArgs, binder in binders do
      unless binder.isInstImplicit do continue
      let type ← inferType argument
      let some usual ← synthInstance? type | continue
      if ← isDefEq usual argument then continue
      -- two ways to decide the same thing are equal
      if (← synthInstance? (← mkAppM ``Subsingleton #[type])).isNone then found.modify (·.push type)
  found.get

/-- Does Lean find an instance of the same class for the same type without this one? -/
def isSecond (n : Name) (type : Expr) : MetaM Bool :=
  withoutModifyingEnv <| withFreshCache do
    let others ← (instanceExtension.getState (← getEnv)).erase n
    modifyEnv (instanceExtension.modifyState · fun _ => others)
    forallTelescope type fun _ c => do
      return !(← isProp c) && (← synthInstance? c).isSome

/-- A hypothesis, or what the fields of a structure say. -/
partial def facts (x : Expr) : MetaM (Array Expr) := do
  let type ← whnfR (← inferType x)
  let env ← getEnv
  let some c := type.getAppFn.constName? | return #[x]
  if !isStructure env c || (isClass env c && !(← isProp type)) then return #[x]
  (getStructureFields env c).flatMapM fun field => do facts (← mkProjection x field)

/-- Do the hypotheses of a theorem contradict each other, so that it says nothing? Only what these
tactics see is found. A theorem that concludes `False` or "every statement" is about that. -/
def isEmpty (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs conclusion => do
    let known ← (← xs.flatMapM facts).filterM fun x => do isProp (← inferType x)
    if known.isEmpty || conclusion.isFVar || conclusion.isFalse then return false
    let mut goal := (← mkFreshExprMVar (mkConst ``False)).mvarId!
    for fact in known do
      goal := (← (← goal.assert `h (← inferType fact) fact).intro1).2
    let search := do
      let left ← Elab.runTactic goal (← `(tactic| first | linarith | nlinarith | grind))
      return left.1.isEmpty
    tryCatchRuntimeEx (withTheReader Core.Context ({ · with maxHeartbeats := 5000000 }) <|
      withCurrHeartbeats search) fun _ => return false

/-- What is wrong with a declaration whose proof is sound. -/
def misleading (n : Name) : MetaM (Array MessageData) := do
  let i ← getConstInfo n
  if i.type.getUsedConstants.any fun c => (`Lean).isPrefixOf c && c != ``HasNotBit then
    return #[m!"{n} changes how Lean reads or shows a statement"]
  if n.isInternalDetail || isNoConfusion (← getEnv) n then return #[]
  let mut found := #[]
  if ← isInstance n <&&> isSecond n i.type then
    found := found.push m!"{n} is a second instance of {i.type}"
  for e in #[i.type] ++ (if i.isTheorem then none else i.value?).toArray do
    let own ← ownInstances e
    unless own.isEmpty do found := found.push m!"{n} has instances of its own: {own}"
  if i.isTheorem && (← findDeclarationRanges? n).isSome then
    if ← isEmpty i.type then
      found := found.push m!"the hypotheses of {n} contradict each other"
  return found

set_option maxHeartbeats 0 in -- it goes through every declaration of the series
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
  for m in env.header.moduleNames, k in [0:env.header.moduleNames.size] do
    unless libraries.contains m.getRoot do continue
    unless (coeExt.ext.getModuleEntries env k).isEmpty do
      logError m!"{m} lets Lean show a function as an arrow: `attribute [coe]`"
    for n in env.header.moduleData[k]!.constNames do
      for problem in ← misleading n do logError problem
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

/- Defects that `misleading` has to find. -/
namespace Planted

/-- The order is not that of the real numbers, and Lean shows `1 ≤ 0`. -/
theorem order : @LE.le ℝ ⟨fun _ _ => True⟩ 1 0 := trivial
/-- The same in a definition. -/
def Small (x : ℝ) : Prop := @LT.lt ℝ ⟨fun _ _ => True⟩ x 0
/-- A second order, for everyone who imports it. -/
local instance second : LT ℚ := ⟨fun _ _ => True⟩
/-- No number fulfils both conditions. -/
theorem nothing {x : ℝ} (h : 1 < x) (h' : x ^ 2 < 1) : x = 42 := by nlinarith
/-- A steel that cannot be. -/
structure Steel where
  /-- The exponent. -/
  n : ℝ
  large : 1 < n
  small : n < 1
/-- Such a steel does not exist. -/
theorem steel (s : Steel) : s.n = 42 := absurd s.large s.small.asymm
theorem index (i : Fin 0) (_ : 0 < i.val) : (1 : ℝ) = 2 := i.elim0
/-- It is sound. -/
theorem sound {x : ℝ} (h : 1 < x) (_ : x ^ 2 < 2) : 0 < x := by linarith
macro "two" : term => `(3)

/--
info: 1 Planted.order
1 Planted.Small
1 Planted.second
1 Planted.nothing
1 Planted.steel
1 Planted.index
1 Planted.termTwo
0 Planted.sound
-/
#guard_msgs in
run_meta
  for n in [``order, ``Small, ``second, ``nothing, ``steel, ``index, `Planted.termTwo, ``sound] do
    IO.println s!"{(← misleading n).size} {n}"

end Planted
