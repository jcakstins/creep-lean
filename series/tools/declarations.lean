/- Prints one line of JSON with the axioms beyond Lean's own three that the theorems of the series
rest on, and then one line for every declaration of the series: which of these axioms and which
declarations of the series it names, and whether it has a hypothesis that could contradict another
one unseen. If it is written by hand, the line also says where it stands, its description, its
statement as Lean reads it, every condition in it, what the statement names, and the functions in it
to which Lean gives a value where mathematics has none. `statements.py` puts the imports in front, and
`modules`, the names of the modules of this project. -/
namespace Reader
open Lean Meta

/-- The module in which a declaration stands. `none` for one in this file. -/
def home (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun k => env.header.moduleNames[k.toNat]!

/-- Is a declaration one of this project? The module decides, and not the name. What stands in this file
in front of `Reader` was planted by a test. -/
def ours (env : Environment) (n : Name) : Bool :=
  match home env n with
  | some m => modules.any (·.isPrefixOf m)
  | none => env.contains n && !(`Reader).isPrefixOf n

/-- Does a proposition speak of all values of something, or name a condition or a set of this
series? -/
def speaksOfAll (type : Expr) : MetaM Bool := do
  if (type.find? (·.isForall)).isSome then return true
  let env ← getEnv
  type.getUsedConstants.anyM fun c => do
    if ours env c then
      forallTelescope (← getConstInfo c).type fun _ t => return t.isProp || t.isAppOf ``Set
    else return false

/-- Does a proposition speak of a function that is not given? -/
def speaksOfFunction (type : Expr) : MetaM Bool :=
  (collectFVars {} type).fvarIds.anyM fun x => do
    let t ← x.getType
    return (← whnf t).isForall && !(← isProp t)

/-- Could a hypothesis contradict another one unseen? It can if it speaks of all values of something
or of a function, or names a condition or a set of this series. So can an object of this series, by
its fields. -/
def isCondition (x : Expr) : MetaM Bool := do
  let t ← inferType x
  if ← isProp t then speaksOfAll t <||> speaksOfFunction t
  else
    let env ← getEnv
    return t.getAppFn.constName?.any fun c => ours env c && isStructure env c

/-- How many arguments a theorem takes up to the last such hypothesis in front of its conclusion. -/
def given (type : Expr) : MetaM Nat :=
  forallTelescope type fun xs _ => do
    let mut last := 0
    for x in xs, k in [1:xs.size + 1] do
      if ← isCondition x then last := k
    return last

/-- The parts of a proposition that are joined by "and". -/
partial def joined (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then joined (e.getArg! 0) ++ joined (e.getArg! 1) else [e]

/-- Does such a hypothesis stand inside a part of the conclusion, or in a definition of this series
that stands there? -/
partial def isInside (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ conclusion => (joined conclusion).anyM fun part => do
    let inner ← if part.isForall then pure (some part)
      else if part.getAppFn.constName?.any (ours (← getEnv)) then unfoldDefinition? part
      else pure none
    let some inner := inner | return false
    return (← given inner) != 0 || (← isInside inner)

/-- The theorems of `conditional` that a proof names without giving them their conditions. It does
not apply them. -/
def onlyNamed (conditional : NameMap Nat) (proof : Expr) : Array Name := Id.run do
  let mut found := #[]
  for c in proof.getUsedConstants do
    if let some least := conditional.get? c then
      let applied := proof.find? fun e => e.getAppFn.isConstOf c && least ≤ e.getAppNumArgs
      if applied.isNone then found := found.push c
  return found

/-- Every condition that a theorem has: its hypotheses, and those inside the parts of its
conclusion. -/
partial def needs (type : Expr) : MetaM (Array String) :=
  forallTelescope type fun xs conclusion => do
    let mut found := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then
        for part in joined t do found := found.push s!"{← ppExpr part}"
    for part in joined conclusion do
      if part.isForall then found := found ++ (← needs part)
      else if part.isAppOfArity ``Exists 2 then
        found := found ++ (← lambdaTelescope (part.getArg! 1) fun _ inside => do
          (joined inside).toArray.filter (·.isForall) |>.flatMapM needs)
    return found

/-- Functions that Lean defines everywhere, with a value of its own where mathematics has none. -/
def total : List (Name × String) :=
  [(``deriv, "deriv"), (``derivWithin, "derivWithin"), (``fderiv, "fderiv"),
   (``intervalIntegral, "integral"), (``MeasureTheory.integral, "integral"),
   (``Real.sqrt, "square root"), (``Real.log, "logarithm"), (``Real.logb, "logarithm"),
   (``Real.rpow, "real power"), (``Real.arcsin, "inverse sine"), (``Real.arccos, "inverse cosine"),
   (``Real.toNNReal, "zero for a negative number"), (``ENNReal.ofReal, "zero for a negative number"),
   (``Int.toNat, "zero for a negative number"), (``Nat.floor, "zero for a negative number"),
   (``Nat.ceil, "zero for a negative number"), (``ENNReal.toReal, "zero for infinity"),
   (``InfSet.sInf, "infimum"), (``SupSet.sSup, "supremum"), (``iInf, "infimum"),
   (``iSup, "supremum"), (``tsum, "infinite sum"), (``Set.ncard, "count"), (``Nat.card, "count"),
   (``Function.invFun, "inverse function")]

/-- What a reader has to check in an expression: subtraction and division of whole numbers, and
functions that are total in Lean only. -/
def traps (e : Expr) : Array String := Id.run do
  let whole (t : Expr) := t.isConstOf ``Nat || t.isConstOf ``Int
  let binary (op : Name) (test : Expr → Expr → Bool) := (e.find? fun x =>
    x.isAppOfArity op 6 && test (x.getArg! 0) (x.getArg! 1)).isSome
  let used := e.getUsedConstants
  let mut found := #[]
  for (c, name) in total do
    if used.contains c && !found.contains name then found := found.push name
  if binary ``HPow.hPow (fun _ power => power.isConstOf ``Real) &&
      !found.contains "real power" then
    found := found.push "real power"
  if binary ``HDiv.hDiv (fun t _ => !whole t) || used.contains ``Inv.inv then
    found := found.push "division"
  if binary ``HDiv.hDiv (fun t _ => whole t) then found := found.push "whole-number division"
  if binary ``HSub.hSub (fun t _ => t.isConstOf ``Nat) then
    found := found.push "natural-number subtraction"
  if binary ``HSub.hSub (fun t _ => t.isConstOf ``NNReal || t.isConstOf ``ENNReal) then
    found := found.push "subtraction that stops at zero"
  return found

/-- A definition as Lean reads it: its value, the fields of a structure, or the cases of an inductive
type. -/
def body (n : Name) (i : ConstantInfo) : MetaM (Expr × String) := do
  if let some s := getStructureInfo? (← getEnv) n then
    let constructor ← getConstInfo (getStructureCtor (← getEnv) n).name
    forallTelescope constructor.type fun xs _ => do
      let fields := xs.toList.drop (xs.size - s.fieldNames.size)
      let lines ← fields.mapM fun x => do
        return s!"  {← x.fvarId!.getUserName} : {← ppExpr (← inferType x)}"
      return (constructor.type, " where\n" ++ "\n".intercalate lines)
  else if let .inductInfo type := i then
    let cases ← type.ctors.mapM fun c => do return (c, (← getConstInfo c).type)
    let lines ← cases.mapM fun (c, t) => do return s!"  | {c.getString!} : {← ppExpr t}"
    return (mkAppN i.type (cases.map (·.2)).toArray, " where\n" ++ "\n".intercalate lines)
  else if let some value := i.value? then
    lambdaTelescope value fun _ v => do
      return (mkApp value i.type, s!" :=\n  {← ppExpr v}")
  else return (i.type, "")

/-- Is a declaration written by hand? Lean derives others, such as the projections and the
recursor of a structure. -/
def written (n : Name) (i : ConstantInfo) : MetaM Bool := do
  let env ← getEnv
  return (← findDeclarationRanges? n).isSome && !(privateToUserName n).isInternal &&
    !env.isProjectionFn n && !isAuxRecursor env n && !isNoConfusion env n &&
    (i.isTheorem || i.isDefinition || i matches .inductInfo _)

/-- Does a name in a statement say something? A proof that Lean made itself does not. Lean keeps it
once, under the definition that needed it first, and all proofs of a proposition are equal. -/
def meaning (env : Environment) (n : Name) : Bool :=
  ours env n && !(n.isInternalDetail && (env.find? n).any (·.isTheorem))

/-- Everything to say of a declaration that is written by hand. -/
def reading (n : Name) (i : ConstantInfo) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let kind := if i.isTheorem then "theorem" else if isStructure env n then "structure"
    else if i matches .inductInfo _ then "inductive" else "def"
  let (whole, value) ← if i.isTheorem then pure (i.type, "") else body n i
  let signature ← PrettyPrinter.ppSignature n
  let line := (← findDeclarationRanges? n).map (·.range.pos.line)
  let conditions ← if i.isTheorem then needs i.type else pure #[]
  return [("kind", kind), ("needs", toJson conditions), ("line", toJson (line.getD 0)),
    ("doc", toJson ((← findDocString? env n).getD "")),
    ("statement", (signature.fmt.pretty 98) ++ value),
    ("mentions", toJson ((whole.getUsedConstants.filter (meaning env)).map toString)),
    ("traps", toJson (traps whole))]

/-- The axioms beyond Lean's own three that some theorems rest on: `sorryAx` for a missing proof.
One declaration that names many of them lets Lean collect their axioms in one pass. The kernel
cannot read one that names thousands. -/
def beyond (theorems : List (Name × ConstantInfo)) : MetaM (Array Name) := do
  let found ← (theorems.toChunks 1000).toArray.flatMapM fun chunk => withoutModifyingEnv do
    let value ← chunk.foldrM (init := mkConst ``True) fun (n, i) rest => do
      let proof := mkConst n (i.levelParams.map fun _ => .zero)
      return mkApp (.lam `h (← inferType proof) rest .default) proof
    addDecl <| .defnDecl { name := `theseTheorems, levelParams := [], type := mkSort 0, value,
                           hints := .opaque, safety := .safe }
    collectAxioms `theseTheorems
  return (found.filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])).toList.eraseDups.toArray

set_option maxHeartbeats 0 in
-- a printed statement leaves nothing out
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
run_meta do
  let env ← getEnv
  let series := env.constants.toList.filter (ours env ·.1)
  let axioms ← beyond (series.filter (·.2.isTheorem))
  IO.println <| "axioms|" ++ (toJson (axioms.map toString)).compress
  let mut conditional : NameMap Nat := {}
  for (n, i) in series do
    if i.isTheorem then
      let least ← given i.type
      if least != 0 then conditional := conditional.insert n least
  for (n, i) in series do
    let inside ← if i.isTheorem then isInside i.type else pure false
    let value := (i.value? (allowOpaque := true)).getD (mkConst ``True)
    let uses := (i.type.getUsedConstants ++ value.getUsedConstants).filter fun c =>
      ours env c || axioms.contains c
    let rest ← if ← written n i then reading n i else pure []
    IO.println <| "json|" ++ (Json.mkObj <| [("name", toJson (toString n)),
      ("module", toJson (((home env n).map toString).getD "")),
      ("conditions", toJson (conditional.contains n)), ("inside", toJson inside),
      ("uses", toJson (uses.map toString)),
      ("named", toJson ((onlyNamed conditional value).map toString))] ++ rest).compress

end Reader
