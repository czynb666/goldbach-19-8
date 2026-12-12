import Goldbach19

/-! Compare the entire proposition, independently of the proof's axiom list.
The default `STATEMENT_MODE=grh` checks the main theorem. `five` checks
the intermediate statement. `cutoff` is an intentionally failing control. -/

open Lean ArithmeticFunction GoldbachDensityTransfer Goldbach19

example : Goldbach19.DirichletGRH = (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) := rfl

example (n : ℕ) : exceptional n = (4 ≤ n ∧ n % 2 = 0 ∧
    ((Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)).card = 0) := rfl

example (X : ℕ) : exceptionSet X = (Finset.range (X+1)).filter exceptional := rfl

example (n : ℕ) : singularSeries n = ∑' q : ℕ,
    ((((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2 *
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        Complex.exp (-2 * Real.pi * Complex.I * n * (a : ℂ) / q)).re := rfl

private def conclusions (ε : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
      |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
        (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε))

private def withFive : Prop :=
  ∀ {ψ : ℝ → ℝ}, DirichletGRH → ExtendedModel.Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
    ContDiffOn ℝ 1 ψ (Set.Icc 0 1) → ∀ {ε : ℝ}, 0 < ε → Boxes.FiveCount ψ (ε/2) → conclusions ε

private def withCutoff : Prop :=
  ∀ {ψ : ℝ → ℝ}, DirichletGRH → ExtendedModel.Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
    ContDiffOn ℝ 1 ψ (Set.Icc 0 1) → ∀ {ε : ℝ}, 0 < ε → conclusions ε

private def onlyGRH : Prop := DirichletGRH → ∀ {ε : ℝ}, 0 < ε → conclusions ε

run_cmd do
  let env ← getEnv
  let mode := (← IO.getEnv "STATEMENT_MODE").getD "grh"
  let (target, expected) ← match mode with
    | "five" => pure (`CombinedAudit.paper_bounds_of_grh_and_five, ``withFive)
    | "cutoff" => pure (`CombinedAudit.paper_bounds_of_grh, ``withCutoff)
    | "grh" => pure (`CombinedAudit.paper_bounds_of_grh, ``onlyGRH)
    | _ => throwError "unknown STATEMENT_MODE: {mode}"
  let some (.thmInfo thm) := env.find? target | throwError "missing theorem {target}"
  unless thm.levelParams.isEmpty do throwError "unexpected universe parameters in {target}"
  unless Kernel.isDefEqGuarded env {} thm.type (mkConst expected) do
    throwError "statement mismatch for {target}, mode={mode}: {thm.type}"
  for other in [``withFive, ``withCutoff, ``onlyGRH] do
    if expected != other && Kernel.isDefEqGuarded env {} thm.type (mkConst other) then
      throwError "indistinguishable contracts: {expected}, {other}"
  IO.println s!"STATEMENT OK mode={mode} target={target}"
