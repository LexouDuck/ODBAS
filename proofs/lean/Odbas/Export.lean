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

/-- The theorems that a proof refers to by itself, other than those about logic in general. Which ones
are in its text, and which ones come from `simp` and the like, is for the build script to see. -/
def theorems (env : Environment) (name : Name) : Array Name := Id.run do
  let some value := (env.find? name).bind (·.value? (allowOpaque := true)) | return #[]
  let logic := [`Init.Prelude, `Init.Core, `Init.Classical, `Init.PropLemmas, `Init.SimpLemmas, `Init.Grind, `Init.Omega,
    `Mathlib.Tactic, `Mathlib.Logic.Basic]
  let mut found := #[]
  for c in value.getUsedConstants do
    let some i := env.getModuleIdxFor? c | continue
    let module := env.header.moduleNames[i.toNat]!
    if logic.any (·.isPrefixOf module) || ((privateToUserName? c).getD c).isInternal then continue
    if env.find? c matches some (.thmInfo _) then found := found.push c
  return if found.size ≤ 30 then found else #[]

/-- Where `n` is. -/
def place (n : Name) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let range ← findDeclarationRanges? n
  return [("name", toJson ((privateToUserName? n).getD n).toString),
    ("module", toJson (((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString).getD "")),
    ("line", toJson ((range.map (·.range.pos.line)).getD 0)), ("end_line", toJson ((range.map (·.range.endPos.line)).getD 0))]

def report (name : Name) (verdict : String) (extra : List (String × Json) := []) :
    TermElabM Unit := do
  let env ← getEnv
  let axioms ← collectAxioms name
  let j := Json.mkObj <| (← place name) ++ [("verdict", toJson verdict),
    ("axioms", toJson (axioms.map toString)),
    ("uses", toJson ((dependencies env name).map toString)),
    ("theorems", toJson (← (theorems env name).mapM fun n => return Json.mkObj (← place n)))] ++ extra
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

/-! ### The element that is the only one

Of a property such as `∃! e, ∀ a, a + e = a = e + a`, people want to know what `e` is. It is in the
proof, which has to start with it: nobody writes it a second time. -/

/-- Unfolds a proof until its last step is seen: `⟨0, …⟩`, for the one above. -/
partial def lastStep (e : Expr) : Nat → MetaM Expr
  | 0 => return e
  | fuel + 1 => do
    let e ← whnfCore e
    if let .proj s i b := e.getAppFn then
      let b' ← lastStep b fuel
      if b' == b then return e
      return ← lastStep (mkAppN (.proj s i b') e.getAppArgs) fuel
    let .const c us := e.getAppFn | return e
    if c == ``Exists.intro then return e
    let args := e.getAppArgs
    -- a statement that is put in other words
    if (c == ``Eq.mpr || c == ``Eq.mp || c == ``cast) && args.size == 4 then
      if ← isDefEq args[0]! args[1]! then return ← lastStep args[3]! fuel
    match (← getEnv).find? c with
    | some (.recInfo r) =>
      let some major := args[r.getMajorIdx]? | return e
      let type ← whnf (← inferType major)
      let major' ←
        if type.isAppOfArity ``Eq 3 then
          if ← isDefEq type.appFn!.appArg! type.appArg! then mkEqRefl type.appArg! else pure major
        else lastStep major fuel
      if major' == major then return e
      lastStep (mkAppN e.getAppFn (args.set! r.getMajorIdx major')) fuel
    | some i =>
      let some value := i.value? (allowOpaque := true) | return e
      lastStep ((value.instantiateLevelParams i.levelParams us).beta args) fuel
    | none => return e

/-- A proof about all groups with × can be used for one with +, and the other way round. Then 1 stands
for 0, and `a * b` for `a + b`. -/
def otherSign (c : Name) (S : Expr) (toAdd : Bool) (args : Array Expr) : MetaM (Option Expr) := do
  let number (n : Nat) := some <$> mkAppOptM ``OfNat.ofNat #[S, mkRawNatLit n, none]
  let two (f : Name) := some <$> mkAppOptM f #[S, S, S, none, args[4]!, args[5]!]
  match toAdd, c with
  | true, ``OfNat.ofNat | true, `One.one => number 0
  | true, `Inv.inv => some <$> mkAppOptM ``Neg.neg #[S, none, args[2]!]
  | true, ``HMul.hMul => two ``HAdd.hAdd
  | true, ``HDiv.hDiv => two ``HSub.hSub
  | false, ``OfNat.ofNat | false, `Zero.zero => number 1
  | false, ``Neg.neg => some <$> mkAppOptM `Inv.inv #[S, none, args[2]!]
  | false, ``HAdd.hAdd => two ``HMul.hMul
  | false, ``HSub.hSub => two ``HDiv.hDiv
  | _, _ => return none

/-- Without what does not matter to a reader: a number from 0 to 1 is only shown as a number. -/
def tidy (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let ours (n : Name) := (env.getModuleIdxFor? n).any fun i =>
    (`Odbas).isPrefixOf env.header.moduleNames[i.toNat]! || (`Proofs).isPrefixOf env.header.moduleNames[i.toNat]!
  let step (e : Expr) : MetaM TransformStep := do
    let e := e.headBeta
    let .const c _ := e.getAppFn | return .done e
    if c == ``Subtype.val && e.getAppNumArgs == 3 then
      let x ← whnfCore e.appArg!
      if x.isAppOfArity ``Subtype.mk 4 then return .visit x.appFn!.appArg!
    if let some type := ← e.getAppArgs[0]?.mapM whnfR then
      if type.isAppOfArity `Additive 1 || type.isAppOfArity `Multiplicative 1 then
        if let some e ← otherSign c type.appArg! (type.isAppOf `Multiplicative) e.getAppArgs then return .done e
    let named := ours c && !env.isConstructor c && !env.isProjectionFn c
    if c == ``id || (named && (← whnf (← inferType e)).isAppOf ``Subtype) then
      if let some e ← unfoldDefinition? e then return .visit e
    return .done e
  let e ← Meta.transform e (post := step)
  return if e.isAppOfArity ``Subtype.mk 4 then e.appFn!.appArg! else e

/-- The element that a proof is about, when what it proves starts with `∃`, after the `∀`s. In
`∃ e, … ∧ ∀ a, ∃ b, a + b = e`, one wants to know `b`: then `skip` is 1. -/
partial def element (proof : Expr) (skip : Nat) : MetaM (Option String) := do
  let rec go (type proof : Expr) (skip fuel : Nat) : MetaM (Option String) := do
    if fuel == 0 then return none
    let type ← whnfR type
    if type.isForall then
      return ← forallTelescope type fun xs body => go body (mkAppN proof xs) skip (fuel - 1)
    if type.isAppOfArity ``And 2 then
      return ← go type.appArg! (← mkAppM ``And.right #[proof]) skip (fuel - 1)
    unless type.isAppOfArity ``Exists 2 do return none
    let last ← lastStep proof 2000
    unless last.isAppOfArity ``Exists.intro 4 do return none
    let found := last.appFn!.appArg!
    if skip > 0 then return ← go (type.appArg!.beta #[found]) last.appArg! (skip - 1) (fuel - 1)
    return some ((← ppExpr (← tidy found)).pretty 1000)
  go (← inferType proof) proof skip 20

/-- Of `∃ x, P x`, that two such elements are the same: `∀ x y, P x → P y → x = y`. -/
partial def twice (p q : Expr) (skip : Nat) : MetaM Expr := do
  let p ← whnfR p
  let q ← whnfR q
  if p.isForall && q.isForall then
    return ← withLocalDecl p.bindingName! p.bindingInfo! p.bindingDomain! fun x => do
      if ← isDefEq p.bindingDomain! q.bindingDomain! then
        mkForallFVars #[x] (← twice (p.bindingBody!.instantiate1 x) (q.bindingBody!.instantiate1 x) skip)
      else withLocalDecl q.bindingName! q.bindingInfo! q.bindingDomain! fun y => do
        mkForallFVars #[x, y] (← twice (p.bindingBody!.instantiate1 x) (q.bindingBody!.instantiate1 y) skip)
  let some (S, P) := p.app2? ``Exists | throwError "{p} does not start with ∃"
  let some (_, Q) := q.app2? ``Exists | throwError "{q} does not start with ∃"
  withLocalDeclD `x S fun x => withLocalDeclD `y S fun y => do
    let p := P.beta #[x]
    let q := Q.beta #[y]
    if skip == 0 then return ← mkForallFVars #[x, y] (← mkArrow p (← mkArrow q (← mkEq x y)))
    -- all but the last of `A ∧ B ∧ …`, and the last
    let rec split (e : Expr) : List Expr × Expr :=
      match e.and? with
      | some (a, b) => let (init, last) := split b; (a :: init, last)
      | none => ([], e)
    let (known, p) := split p
    let (known', q) := split q
    let rest ← twice p q (skip - 1)
    if known.isEmpty then return ← mkForallFVars #[x, y] rest
    mkForallFVars #[x, y] (← mkArrow (mkAndN known) (← mkArrow (mkAndN known') rest))

/-- `#odbas_only name : P` tells whether the theorem `name` proves that the element of `P` is the only one. -/
syntax "#odbas_only " ident num " : " term : command
elab_rules : command
  | `(#odbas_only $n:ident $skip:num : $p) => liftTermElabM do
    let type ← elabType p
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    let same ← isDefEq (← inferType (← mkConstWithFreshMVarLevels n.getId)) (← twice type type skip.getNat)
    report n.getId (if same then "only" else "mismatch")

/-- `#odbas_element "algebra" "property" : P := proof` -/
syntax "#odbas_element " str str num " : " term " := " term : command
elab_rules : command
  | `(#odbas_element $a:str $p:str $skip:num : $type := $proof) => liftTermElabM do
    let found ← try
        let type ← elabType type
        let proof ← elabTermEnsuringType proof type
        synthesizeSyntheticMVarsNoPostponing
        element (← instantiateMVars proof) skip.getNat
      catch _ => pure none
    let j := Json.mkObj [("algebra", toJson a.getString), ("property", toJson p.getString), ("element", toJson found)]
    IO.println s!"ODBAS {j.compress}"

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
  let say (n : Name) (fields : Array String) (used : Bool) : MetaM Json :=
    return Json.mkObj ((← place n) ++ [("used", toJson used), ("fields", toJson fields)])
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
