import Lean

/-! Commands used by the build script (`tools/check.py`), never by proof files.
Each prints one line of JSON, prefixed by `ODBAS `. -/

namespace Odbas.Export
open Lean Meta Elab Command Term

/-- The other ODBAS proofs a proof uses, directly or through helper lemmas. -/
partial def dependencies (env : Environment) (name : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo := #[name]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    let used := info.type.getUsedConstants ++ (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    for u in used do
      let some idx := env.getModuleIdxFor? u | continue
      if !(`Proofs).isPrefixOf env.header.moduleNames[idx.toNat]! then continue
      if (privateToUserName? u).isSome || u.isInternal then todo := todo.push u
      else if u != name then found := found.insert u
  return found.toArray

def report (name : Name) (verdict : String) (extra : List (String × Json) := []) :
    TermElabM Unit := do
  let env ← getEnv
  let axioms ← collectAxioms name
  let range ← findDeclarationRanges? name
  let module := (env.getModuleIdxFor? name).map fun i => env.header.moduleNames[i.toNat]!
  let j := Json.mkObj <| [
    ("name", toJson name.toString), ("verdict", toJson verdict),
    ("module", toJson ((module.map toString).getD "")),
    ("axioms", toJson (axioms.map toString)),
    ("uses", toJson ((dependencies env name).map toString)),
    ("line", toJson ((range.map (·.range.pos.line)).getD 0)),
    ("end_line", toJson ((range.map (·.range.endPos.line)).getD 0))] ++ extra
  IO.println s!"ODBAS {j.compress}"

/-- What a near miss leaves aside: 0, for a proof of `Except.Cancellative (· * ·) 0`, n = 2, for
one of `∀ n, n ≠ 2 → …`, and X = ∅, for one of `∀ X [Nonempty X], …`. -/
def exception (type : Expr) : MetaM (Option String) := forallTelescope type fun xs body => do
  if body.getAppFn.constName?.any (·.getPrefix matches .str _ "Except") then
    let kinds := (← getFunInfoNArgs body.getAppFn body.getAppNumArgs).paramInfo
    let args := (body.getAppArgs.zip kinds).filterMap fun (a, k) => if k.isExplicit then some a else none
    return ← args.back?.mapM fun a => return (← ppExpr a).pretty
  for x in xs do
    if let some (_, n, value) := (← inferType x).ne? then
      return s!"{(← ppExpr n).pretty} = {(← ppExpr value).pretty}"
    if let some n := (← inferType x).app1? ``Nonempty then return s!"{(← ppExpr n).pretty} = ∅"
  return none

/-- `#odbas_check name : P fails Q, R` tells whether the theorem `name` proves `P`, one of
`Q` and `R`, or neither. -/
syntax "#odbas_check " ident " : " term (" fails " term,+)? : command

elab_rules : command
  | `(#odbas_check $n:ident : $p $[fails $qs,*]?) => liftTermElabM do
    let name := n.getId
    let some info := (← getEnv).find? name | throwError "no theorem {name}"
    -- fresh universe levels, so that a rule stated for `Type u` can be compared
    let type ← inferType (← mkConstWithFreshMVarLevels name)
    let proves (t : Term) : TermElabM Bool := do
      let p ← elabType t
      synthesizeSyntheticMVarsNoPostponing
      isDefEq type (← instantiateMVars p)
    let refutations := (qs.map (·.getElems)).getD #[]
    let verdict ←
      if !(← isProp type) then pure "not-a-proof"
      else if ← proves p then pure "holds"
      else if ← refutations.anyM proves then pure "fails"
      else pure "mismatch"
    report name verdict [("statement", toJson (← ppExpr info.type).pretty), ("exception", toJson (← exception info.type))]

/-! ### What an operation is -/

/-! Something of each kind, for `#odbas_define` to put the operations of an algebra in. -/
section
variable {S : Type u}
def Endorelation (_ : S → S → Prop) := ()
def Unary (_ : S → S) := ()
def Binary (_ : S → S → S) := ()
def Nary (_ : List S → S) := ()
def Pair (_ _ : S → S → S) := ()
def OperationOrder (_ : S → S → S) (_ : S → S → Prop) := ()
def PairOrder (_ _ : S → S → S) (_ : S → S → Prop) := ()
def Partial (_ : S → S → S → Prop) := ()
def PartialUnary (_ : S → S → Prop) := ()
def PartialNary (_ : List S → S → Prop) := ()
end

/-- A name to look up, and which of its fields are of interest when it is an instance. -/
structure Definition where
  name : Name
  fields : Array String := #[]
  deriving BEq

/-- What is in the field that `e` asks of an instance, such as `+` on ℝ, along with the instance
that has it. Nothing, when `e` is not about an instance. -/
partial def openInstance (e : Expr) (last : Option Name := none) : MetaM (Option (Expr × Option Definition)) := do
  let .const f _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? f | return none
  unless info.fromClass do return none
  let args := e.getAppArgs
  let some inst := args[info.numParams]? | return none
  let rec opened (i : Expr) (last : Option Name) (fuel : Nat) : MetaM (Option (Expr × Option Name)) := do
    if fuel == 0 then return none
    let i ← whnfCore i
    let .const c _ := i.getAppFn | return none
    if (← getEnv).isConstructor c then return some (i, last)
    -- an instance that is itself in a field of another one
    if let some (j, l) ← openInstance i last then return ← opened j (l.map (·.name)) (fuel - 1)
    let some j ← withTransparency .all (unfoldDefinition? i) | return none
    opened j (some c) (fuel - 1)
  let some (i, l) ← opened inst last 200 | return none
  let some x := i.getAppArgs[info.numParams + info.i]? | return none
  return some ((mkAppN x args[info.numParams + 1:]).headBeta, l.map (⟨·, #[f.getString!]⟩))

/-- `Real.instAdd._aux_1` and the like, which Lean makes by itself, are in the text of `Real.instAdd`. -/
partial def written (n : Name) : MetaM Name := do
  if n.isAtomic || (← findDeclarationRanges? n).isSome then return n
  written n.getPrefix

/-- Rather than one of its fields or cases, a whole type. -/
def whole (n : Name) : MetaM Name := do
  match (← getEnv).find? n with
  | some (.ctorInfo i) => return i.induct
  | some (.recInfo _) => return n.getPrefix
  | _ => if (← getProjectionFnInfo? n).isSome || n matches .str _ "casesOn" then return n.getPrefix else written n

/-- Whether a class has laws, as rings do. -/
partial def hasLaws (c : Name) : MetaM Bool := do
  let env ← getEnv
  unless isClass env c do return false
  let some (.inductInfo i) := env.find? c | return false
  let some k := i.ctors.head? >>= env.find? | return false
  forallTelescope k.type fun xs _ => xs[i.numParams:].toArray.anyM fun x => do
    let t ← inferType x
    if ← isProp t then return true
    t.getAppFn.constName?.elim (pure false) hasLaws

/-- A class with laws, or an instance of one, does not say what the operations are. -/
def isAboutLaws (name : Name) (type : Expr) : MetaM Bool := do
  if ← hasLaws name then return true
  forallTelescope type fun _ t => t.getAppFn.constName?.elim (pure false) hasLaws

/-- Of no help to say what an operation is, unless there is nothing else. -/
def isPlain (n : Name) : Bool :=
  [``And, ``Or, ``Not, ``Iff, ``Exists, ``Eq, ``Ne, ``ite, ``dite, ``Subtype.val, ``Option.some].contains n

/-- The arguments of `e` that one writes. -/
def explicitArgs (e : Expr) : MetaM (Array Expr) := do
  let kinds := (← getFunInfoNArgs e.getAppFn e.getAppNumArgs).paramInfo
  return (e.getAppArgs.zip kinds).filterMap fun (a, k) => if k.isExplicit then some a else none

/-- What the function that `e` applies to `operands` is. For `+` on ℝ, that is not `HAdd.hAdd`, but
the definition that it leads to. Nothing, for `+` on any finite field. -/
partial def follow (e : Expr) (operands : Array Expr) (found : Option Definition := none) :
    MetaM (Option Definition) := do
  let .const c _ := e.getAppFn | return found
  if let some (x, inst) ← openInstance e then
    -- `a + b := Rat.add a b` says less than what `Rat.add` is, but `a - b := a + -b` says it all
    lambdaTelescope x fun xs b => do
      let known := operands ++ xs
      let args ← explicitArgs b
      if b.getAppFn.isConst && args.isEmpty == known.isEmpty && args.all known.contains then follow b known inst
      else return inst
  else if ((← getProjectionFnInfo? c).map (·.fromClass)).getD false then return none
  else if (← getEnv).isConstructor c then return found <|> some ⟨c.getPrefix, #[]⟩
  -- `abbrev Nat.max a b := max a b`
  else if ← isReducible c then
    let some b ← unfoldDefinition? e | return some ⟨c, #[]⟩
    lambdaTelescope b fun xs b => do
      let known := operands ++ xs
      unless b.getAppFn.isConst && (← explicitArgs b) == known do return some ⟨c, #[]⟩
      if let some (_, some _) ← openInstance b then follow b known else return some ⟨c, #[]⟩
  else return some ⟨c, #[]⟩

/-- The definitions that say what the operation `e` is: `Nat.mod` and `Nat.gcd`, for a term that uses
both. -/
partial def definitions (e : Expr) : StateT (Array Definition) MetaM Unit := do
  match e with
  | .lam .. => lambdaTelescope e fun _ b => definitions b
  | .mdata _ e => definitions e
  | .letE .. => definitions (← liftMetaM (whnfCore e))
  | .proj _ _ e => definitions e
  | .const .. | .app .. =>
    let operands ← explicitArgs e
    -- the operands first, then what is done with them
    for a in operands do
      unless (← isProof a) || (← isType a) && !(← isProp a) || a.nat?.isSome do definitions a
    -- nor is a number seen as one of a larger set of any interest
    if (← isType e) && !(← isProp e) || e.getAppFn.constName?.any (· matches .str _ "cast") then return
    let some found ← follow e operands | return
    let found := { found with name := ← whole found.name }
    modify fun all => match all.findIdx? (·.name == found.name) with
      | some i => all.modify i fun d => { d with fields := d.fields ++ found.fields.filter (!d.fields.contains ·) }
      | none => all.push found
    -- a > b is b < a
    if [``GT.gt, ``GE.ge].contains found.name then
      if let some e ← unfoldDefinition? e then definitions e
  | _ => return

/-- What the definition `name` uses among those of ODBAS, itself included, all the way down. -/
def uses (name : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let ours (n : Name) : Bool := (env.getModuleIdxFor? n).any fun i =>
    (`Odbas).isPrefixOf env.header.moduleNames[i.toNat]!
  let mut seen : NameSet := {}
  let mut found := #[]
  let mut todo := #[name]
  let mut next := 0
  while h : next < todo.size do
    let n := todo[next]
    next := next + 1
    if seen.contains n || !ours n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    if ← isProp info.type then continue
    let w ← whole n
    if !found.contains w && !(`Odbas.Export).isPrefixOf w && !(← isAboutLaws w info.type) then found := found.push w
    let used := (info.value?.elim #[] (·.getUsedConstants)) ++ info.type.getUsedConstants
    -- the fields of a structure, the cases of an inductive type
    let parts := match info with
      | .inductInfo i => i.ctors.toArray.flatMap fun c => ((env.find? c).map (·.type.getUsedConstants)).getD #[]
      | .ctorInfo i => #[i.induct]
      | _ => #[]
    todo := todo ++ used ++ parts
  return found

/-- `#odbas_define "key" : e` lists the definitions behind the operations of an algebra. -/
elab "#odbas_define " key:str " : " e:term : command => liftTermElabM do
  let e ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let (types, names) ← lambdaTelescope e fun _ b => do
    let (_, names) ← ((← explicitArgs b).forM definitions).run #[]
    return (b.getUsedConstants, names)
  let env ← getEnv
  -- neither the logic around the operations, nor the types that their results are put in
  let plain ← names.filterM fun d => do
    return isPlain d.name || (← (env.find? d.name).elim (pure false) fun i => do
      return i.isInductive && !(← forallTelescope i.type fun _ t => return t.isProp))
  let direct := if plain.size == names.size then names else names.filter (!plain.contains ·)
  let mut further : Array Name := #[]
  for n in (← (direct.map (·.name) ++ types).flatMapM (uses ·)) do
    unless direct.any (·.name == n) || further.contains n do further := further.push n
  let say (n : Name) (fields : Array String) (used : Bool) : MetaM Json := do
    let range ← findDeclarationRanges? n
    return Json.mkObj [("name", toJson ((privateToUserName? n).getD n).toString), ("used", toJson used), ("fields", toJson fields),
      ("module", toJson (((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString).getD "")),
      ("line", toJson ((range.map (·.range.pos.line)).getD 0)), ("end_line", toJson ((range.map (·.range.endPos.line)).getD 0))]
  let found := (← direct.mapM fun d => say d.name d.fields false) ++ (← further.mapM (say · #[] true))
  IO.println s!"ODBAS {(Json.mkObj [("algebra", toJson key.getString), ("definitions", toJson found)]).compress}"

/-- List every public theorem of the `Proofs` library, to catch misnamed ones. -/
elab "#odbas_list" : command => liftTermElabM do
  let env ← getEnv
  let mut names : Array String := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if !(`Proofs).isPrefixOf mod then continue
    for n in data.constNames do
      if n.isInternalDetail || (privateToUserName? n).isSome then continue
      if let some (.thmInfo _) := env.find? n then names := names.push n.toString
  IO.println s!"ODBAS {(Json.mkObj [("theorems", toJson names)]).compress}"

end Odbas.Export
