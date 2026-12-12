import Goldbach19

/-! Inventory the checked declarations actually reached in types and proof bodies.
Only follow modules of this paper. Imported libraries do not import this project.
Run in the lean/ directory with the same AuditCurrent.lean as the axiom check. -/

open Lean

private def paperModule (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  return (`Goldbach19).isPrefixOf env.header.moduleNames[idx.toNat]!

private def roots : List Name :=
  [`Goldbach19.exceptionalCount_of_meanSquare19_8, `CombinedAudit.paper_transfer,
   `Goldbach19.FourierTransfer.eventual_fourier_bounds_iff,
   `Goldbach19.ExtendedModel.coefficient_error,
   `Goldbach19.ExtendedModel.mean_square_of_three_moments,
   `Goldbach19.ExtendedModel.exceptionalCount_of_three_moments,
   `CombinedAudit.paper_mean_square_of_three_moments,
   `CombinedAudit.paper_bounds_of_arc_estimates, `Goldbach19.ArcChoice.widths,
   `CombinedAudit.paper_bounds_of_two, `CombinedAudit.paper_bounds_of_high,
   `Goldbach19.Damped.short_error, `CombinedAudit.paper_bounds_of_grh_and_high,
   `Goldbach19.ArcChoice.high_of_grid, `CombinedAudit.paper_bounds_of_grh_and_grid,
   `Goldbach19.ArcChoice.extension_integral,
   `Goldbach19.RowFamily.no_excess, `Goldbach19.EndpointPowers.Params.fourth_bound,
   `Goldbach19.ArcChoice.Block.folded, `Goldbach19.ArcChoice.Block.per_denominator,
   `Goldbach19.ArcChoice.critical_of_excess,
   `CombinedAudit.paper_bounds_of_grh_and_critical,
   `Goldbach19.Boxes.products_of_excess, `Goldbach19.Boxes.critical_iff_products,
   `CombinedAudit.paper_bounds_of_grh_and_products,
   `CombinedAudit.deviations_of_grh_and_products,
   `Goldbach19.Boxes.flat_eventually, `Goldbach19.Boxes.products_iff_flat,
   `CombinedAudit.paper_bounds_of_grh_and_flat,
   `CombinedAudit.deviations_of_grh_and_flat,
   `Goldbach19.Boxes.quarter_eventually, `Goldbach19.Boxes.flat_iff_narrow,
   `CombinedAudit.paper_bounds_of_grh_and_narrow,
   `CombinedAudit.deviations_of_grh_and_narrow]

run_cmd do
  let env ← getEnv
  let commands ← IO.FS.readFile "checks/AuditCurrent.lean"
  let mut listed : Array Name := #[]
  for line in commands.splitOn "\n" do
    if line.startsWith "#print axioms " then
      let n := (line.drop 14).toString.toName
      unless paperModule env n do throwError "missing project module for {n}"
      let some (.thmInfo _) := env.find? n | throwError "expected a theorem {n}"
      if listed.contains n then throwError "duplicate {n}"
      listed := listed.push n
  if listed.isEmpty then throwError "empty inventory"
  IO.println s!"Project theorem targets: {listed.size}"
  for root in roots do
    unless listed.contains root do throwError "unlisted target {root}"
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "dependency unavailable {n}"
      for d in c.getUsedConstantsAsSet do
        if paperModule env d && !seen.contains d then
          todo := todo.push d
    IO.println s!"\n{root}"
    for n in listed do
      if n != root && seen.contains n then IO.println s!"  {n}"
