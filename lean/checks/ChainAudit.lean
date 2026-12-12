import Goldbach19

/-!
Audit a compiled theorem, without a source inventory. Set CHAIN_AUDIT_ROOT to
its full Lean name. Every CHAIN_THM line is a replay target: tab-separated tag,
leanexport argument, module index owner and JSON metadata. CHAIN_DECL records
the other vertices. Edges are restricted to Goldbach19 and Conjectures, but
the axiom walk has no module boundary. Require exit zero and CHAIN_OK.
-/

open Lean Elab Command

namespace ChainAudit

private def defaultRoot := "CombinedAudit.paper_bounds_of_grh"

private def permitted : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]

private def localModule (m : Name) : Bool :=
  (`Goldbach19).isPrefixOf m || (`Conjectures).isPrefixOf m

-- Different modules can generate the same equational theorem. Keep their
-- provenance, but traverse the single proof actually resolved by the kernel.
private def origins (env : Environment) : NameMap (Array Name) := Id.run do
  let mut result : NameMap (Array Name) := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if localModule m then
      for n in data.constNames do
        result := result.insert n (((result.find? n).getD #[]).push m)
  return result

private def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "types"
  | .ctorInfo _ => "ctors"
  | .recInfo _ => "recs"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

private def checkedType (env : Environment) (n : Name) (field : String) (e : Expr) :
    CommandElabM Expr := do
  if e.hasMVar || e.hasFVar || e.hasLooseBVars then
    throwError "open {field} in {n.toString}"
  match Kernel.check env {} e with
  | .ok t => return t
  | .error ex => throwError "invalid {field} in {n.toString}: {ex.toMessageData (← getOptions)}"

-- Check in the loaded environment. This does not recreate the environment
-- or replace a separate replay of the exported declarations.
private def checkLocal (env : Environment) (c : ConstantInfo) : CommandElabM Unit := do
  let t ← checkedType env c.name "type" c.type
  let .ok (.sort u) := Kernel.whnf env {} t | throwError "not a type: {c.name.toString}"
  if c.isTheorem && !u.isZero then throwError "not a proposition: {c.name.toString}"
  if let some v := c.value? (allowOpaque := true) then
    let actual ← checkedType env c.name "value" v
    unless Kernel.isDefEqGuarded env {} actual c.type do
      throwError "value/type mismatch: {c.name.toString}"

-- Do not use a pretty-printed identifier, or split a name on dots. In a
-- private name the component after the module is a number, not a string.
private def literal (n : Name) := Name.toStringWithSep "." true n

private def parts (n : Name) : Json := .arr <| n.components.toArray.map fun
  | .str _ s => toJson s
  | .num _ i => toJson i
  | .anonymous => .null

private def record (project : NameMap (Array Name)) (c : ConstantInfo) (m : Name)
    (axs : Array Name) : CommandElabM String := do
  let n := literal c.name
  unless Syntax.decodeNameLit ("`" ++ n) == some c.name &&
      !n.any (fun ch => ch == '\t' || ch == '\n' || ch == '\r') do
    throwError "not a round-tripping export name: {(parts c.name).compress}"
  let edges := fun (ds : Array Name) => toJson (((ds.filter project.contains).qsort Name.lt).map literal)
  let extra := match c with
    | .inductInfo v => v.ctors.toArray
    | .recInfo v => v.all.toArray
    | _ => #[]
  let data := Json.mkObj [
    ("kind", toJson (kind c)), ("parts", parts c.name), ("private", toJson (isPrivateName c.name)),
    ("modules", toJson ((project.find? c.name).getD #[])), ("axioms", toJson axs),
    ("type", edges c.type.getUsedConstants),
    ("value", edges ((c.value? true).map Expr.getUsedConstants |>.getD #[])),
    ("related", edges extra)]
  let tag := if c.isTheorem then "CHAIN_THM" else "CHAIN_DECL"
  return s!"{tag}\t{n}\t{m}\t{data.compress}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let project := origins env
  let arg := (← IO.getEnv "CHAIN_AUDIT_ROOT").getD defaultRoot
  let some root := Syntax.decodeNameLit ("`" ++ arg) | throwError "invalid full name: {arg}"
  let some (.thmInfo thm) := kernel.find? root | throwError "expected imported theorem: {arg}"
  unless project.contains root do throwError "not a project theorem: {arg}"
  logInfo m!"CHAIN_TYPE {literal root} : {thm.type}"

  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {root}
  let mut localNames : Array Name := #[]
  let mut axioms : Array Name := #[]
  let mut counts : Std.TreeMap String Nat := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    let some c := kernel.find? n | throwError "missing dependency: {n.toString}"
    if c.name != n || c.isUnsafe || c.isPartial then throwError "invalid dependency: {n.toString}"
    if c.isAxiom then
      unless permitted.contains n do throwError "unapproved axiom: {n.toString}"
      axioms := axioms.push n
    counts := counts.insert (kind c) (counts.getD (kind c) 0 + 1)
    if project.contains n then localNames := localNames.push n
    for d in c.getUsedConstantsAsSet do
      unless seen.contains d do
        seen := seen.insert d
        todo := todo.push d
  axioms := axioms.qsort Name.lt
  unless axioms == (← collectAxioms root).qsort Name.lt do
    throwError "root axiom report disagrees with the dependency walk: {arg}"

  let mut rows := #[]
  let mut targets := 0
  let mut upstream := 0
  let mut privates := 0
  for n in localNames.qsort Name.lt do
    let some c := kernel.find? n | throwError "missing project declaration: {n.toString}"
    let some idx := env.getModuleIdxFor? n | throwError "missing module: {n.toString}"
    let m := env.header.moduleNames[idx.toNat]!
    checkLocal env c
    let axs := (← collectAxioms n).qsort Name.lt
    for a in axs do
      unless permitted.contains a && axioms.contains a do
        throwError "inconsistent axiom {a} in {n.toString}"
    if c.isTheorem then
      targets := targets + 1
      if (`Conjectures).isPrefixOf m then upstream := upstream + 1
      if isPrivateName n then privates := privates + 1
    rows := rows.push (← record project c m axs)
  let summary := Json.mkObj [
    ("root", toJson (literal root)), ("axioms", toJson axioms), ("closure", toJson seen.size),
    ("kinds", Json.mkObj (counts.toList.map fun (k, v) => (k, toJson v))),
    ("local", toJson rows.size), ("targets", toJson targets),
    ("conjecturesTargets", toJson upstream), ("privateTargets", toJson privates)]
  for row in rows do IO.println row
  IO.println s!"CHAIN_OK\t{summary.compress}"

end ChainAudit
