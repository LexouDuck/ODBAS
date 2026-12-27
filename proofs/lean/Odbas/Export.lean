import Lean

/-! Commands used by the build script (`tools/check_lean.py`), never by proof files.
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
    report name verdict [("statement", toJson (← ppExpr info.type).pretty)]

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
