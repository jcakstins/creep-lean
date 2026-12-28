/- Prints one line of JSON with the axioms beyond Lean's own three that the theorems of the series
rest on, and then one line for every declaration of the series: which of these axioms and which
declarations of the series it names, and whether it has a hypothesis that could contradict another
one unseen. If it is written by hand, the line also says where it stands, its description, its
statement as Lean reads it, every condition in it, what the statement names, and the functions in it
to which Lean gives a value where mathematics has none. `statements.py` puts the import of a paper in front. -/
open Lean Meta

/-- A name of this series: `Part1.dwell`, but not Mathlib's `Part` or `PartialOrder`. -/
def ours (n : Name) : Bool :=
  let number := n.getRoot.toString.dropPrefix "Part"
  n.getRoot.toString.startsWith "Part" && !number.isEmpty && number.all Char.isDigit

/-- Does a proposition speak of all values of something, or name a condition of this series? -/
def speaksOfAll (type : Expr) : MetaM Bool := do
  if (type.find? (·.isForall)).isSome then return true
  type.getUsedConstants.anyM fun c => do
    if ours c then forallTelescope (← getConstInfo c).type fun _ t => pure t.isProp
    else return false

/-- Does a proposition speak of a function that is not given? -/
def speaksOfFunction (type : Expr) : MetaM Bool :=
  (collectFVars {} type).fvarIds.anyM fun x => do
    let t ← x.getType
    return (← whnf t).isForall && !(← isProp t)

/-- Does a theorem have a hypothesis that speaks of all values of something, of a function, or of a
condition of this series? Such hypotheses could contradict each other unseen. -/
def hasConditions (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ => xs.anyM fun x => do
    let t ← inferType x
    if ← isProp t then speaksOfAll t <||> speaksOfFunction t else return false

/-- The parts of a proposition that are joined by "and". -/
partial def joined (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then joined (e.getArg! 0) ++ joined (e.getArg! 1) else [e]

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
   (``Real.sqrt, "square root"), (``Real.log, "logarithm"), (``Real.rpow, "real power"),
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
  return found

/-- A definition as Lean reads it: its value, or the fields of a structure. -/
def body (n : Name) (i : ConstantInfo) : MetaM (Expr × String) := do
  if let some s := getStructureInfo? (← getEnv) n then
    let constructor ← getConstInfo (getStructureCtor (← getEnv) n).name
    forallTelescope constructor.type fun xs _ => do
      let fields := xs.toList.drop (xs.size - s.fieldNames.size)
      let lines ← fields.mapM fun x => do
        return s!"  {← x.fvarId!.getUserName} : {← ppExpr (← inferType x)}"
      return (constructor.type, " where\n" ++ "\n".intercalate lines)
  else if let some value := i.value? then
    lambdaTelescope value fun _ v => do
      return (mkApp value i.type, s!" :=\n  {← ppExpr v}")
  else return (i.type, "")

/-- Is a declaration written by hand? Lean derives others, such as the projections and the
recursor of a structure. -/
def written (n : Name) (i : ConstantInfo) : MetaM Bool := do
  let env ← getEnv
  return (← findDeclarationRanges? n).isSome && !n.isInternal && !env.isProjectionFn n &&
    !isAuxRecursor env n && !isNoConfusion env n && (i.isTheorem || i.isDefinition || isStructure env n)

/-- Everything to say of a declaration that is written by hand. -/
def reading (n : Name) (i : ConstantInfo) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let kind := if i.isTheorem then "theorem" else if isStructure env n then "structure" else "def"
  let (whole, value) ← if i.isTheorem then pure (i.type, "") else body n i
  let signature ← PrettyPrinter.ppSignature n
  let file := (env.getModuleIdxFor? n).map fun k => env.header.moduleNames[k.toNat]!.toString
  let line := (← findDeclarationRanges? n).map (·.range.pos.line)
  let conditions ← if i.isTheorem then needs i.type else pure #[]
  return [("kind", kind), ("needs", toJson conditions), ("module", toJson (file.getD "")), ("line", toJson (line.getD 0)),
    ("doc", toJson ((← findDocString? env n).getD "")),
    ("statement", (signature.fmt.pretty 98) ++ value),
    ("mentions", toJson ((whole.getUsedConstants.filter ours).map toString)),
    ("traps", toJson (traps whole))]

/-- The axioms beyond Lean's own three that some theorems rest on: `sorryAx` for a missing proof.
One declaration that names them all lets Lean collect their axioms in one pass. -/
def beyond (theorems : List (Name × ConstantInfo)) : MetaM (Array Name) :=
  withoutModifyingEnv do
    let value ← theorems.foldrM (init := mkConst ``True) fun (n, i) rest => do
      let proof := mkConst n (i.levelParams.map fun _ => .zero)
      return mkApp (.lam `h (← inferType proof) rest .default) proof
    addDecl <| .defnDecl { name := `theseTheorems, levelParams := [], type := mkSort 0, value,
                           hints := .opaque, safety := .safe }
    return (← collectAxioms `theseTheorems).filter fun a =>
      !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound)

set_option maxHeartbeats 0 in
run_meta do
  let series := (← getEnv).constants.toList.filter (ours ·.1)
  let axioms ← beyond (series.filter (·.2.isTheorem))
  IO.println <| "axioms|" ++ (toJson (axioms.map toString)).compress
  for (n, i) in series do
    let conditions ← if i.isTheorem then hasConditions i.type else pure false
    let value := ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    let uses := (i.type.getUsedConstants ++ value).filter fun c => ours c || axioms.contains c
    let rest ← if ← written n i then reading n i else pure []
    IO.println <| "json|" ++ (Json.mkObj <| [("name", toJson (toString n)),
      ("conditions", toJson conditions), ("uses", toJson (uses.map toString))] ++ rest).compress
