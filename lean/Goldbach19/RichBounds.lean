import Goldbach19.RichLedger
import Goldbach19.RichPairRow
import Goldbach19.RichSum
import Goldbach19.RichDenKept
import Goldbach19.TablePowerDelete

/-! # From selected graph paths to the two terms in the fixed-edge estimate -/

namespace Goldbach19.Rich.System

open EndpointPowers

variable {V : Type*} {g : System V} {P : Finset (Route V)}

lemma zpos (g : System V) : 0 < g.Z := div_pos (pow_pos g.spos _) g.kpos

lemma epos_of_dpos (h : 0 < g.D) : 0 < g.E := by
  by_contra! hE
  exact h.not_ge (div_nonpos_of_nonpos_of_nonneg hE (Nat.cast_nonneg _))

/-- The actual ledger and the upper bound on all of its retained paths.
Nothing about the cost of deleting endpoint pairs is assumed here. -/
theorem Selected.retained (h : g.Selected P) :
    ∃ n : V × V → Plane, g.Ledger (pairs P) (mass P) n ∧ g.realizes P n ∧
      ((g.kept P n).card : ℝ) ≤ 2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * g.E *
        (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  obtain ⟨n, l, he⟩ := h.ledger
  exact ⟨n, l, he, kept_upper l (fun _ hq => RichPair.part_row h l he hq)⟩

set_option maxRecDepth 8192 in
/-- Convert the graph and plane scales into the two deletion budgets. -/
theorem deletion_costs (g : System V) (p : Params) {Q : ℝ} (hQ : 1 < Q)
    (hgap : 2 ^ 629 < Q ^ p.gap) (hS : g.S = Q ^ p.a) (hG : g.G = Q ^ (-p.g))
    (hH : Q ^ (1 - p.u) ≤ g.H) (hZ : g.Z ≤ 2 ^ 90 * Q ^ p.zStar)
    (hA : Q ^ (2 + p.a) ≤ g.A) (hD : Q ^ (2 * p.a - p.H) / 2 ^ 44 ≤ g.D) :
    2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge ≤ g.D ^ 2 / 16 ∧
    2 * 49 * 2 ^ 22 * g.G * g.S ^ 4 ≤ g.D ^ 2 / 16 := by
  have hF : g.F ≤ 2 ^ 112 * Q ^ p.zStar := by
    calc
      _ = 2 ^ 22 * g.Z := g.budget
      _ ≤ 2 ^ 22 * (2 ^ 90 * Q ^ p.zStar) := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = _ := by rw [← mul_assoc, ← pow_add]
  have hc := TablePower.denominator_count_le p hQ hH g.fpos hF hA
  have := g.spos
  have := g.gpos
  have hcoeff : 0 ≤ 2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 := by positivity
  exact ⟨(mul_le_mul_of_nonneg_left hc hcoeff).trans
    (TablePower.nonreduced_loss_lt p hQ hgap hS hD hG).le,
    (TablePower.small_shift_loss_lt p hQ hgap hS hD hG).le⟩

/-- The two deletions leave enough paths for the fixed-edge sum. -/
theorem Selected.bounds (h : g.Selected P)
    (hu : 2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge ≤ g.D ^ 2 / 16)
    (hs : 2 * 49 * 2 ^ 22 * g.G * g.S ^ 4 ≤ g.D ^ 2 / 16) :
    g.E * g.D / 8 ≤ 2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * g.E *
      (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  obtain ⟨_, l, _, hupper⟩ := h.retained
  exact (RichDen.kept_lower h l hu hs).trans hupper

set_option maxRecDepth 8192 in
/-- With the graph power estimates only, no external deletion or row
hypotheses are required. The cubic shift cutoff is used throughout. -/
theorem Selected.bounds_of_scale (h : g.Selected P) (p : Params) {Q : ℝ} (hQ : 1 < Q)
    (hgap : 2 ^ 629 < Q ^ p.gap) (hS : g.S = Q ^ p.a) (hG : g.G = Q ^ (-p.g))
    (hH : Q ^ (1 - p.u) ≤ g.H) (hZ : g.Z ≤ 2 ^ 90 * Q ^ p.zStar)
    (hA : Q ^ (2 + p.a) ≤ g.A) (hD : Q ^ (2 * p.a - p.H) / 2 ^ 44 ≤ g.D) :
    g.E * g.D / 8 ≤ 2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * g.E *
      (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  obtain ⟨hu, hs⟩ := g.deletion_costs p hQ hgap hS hG hH hZ hA hD
  exact h.bounds hu hs

#print axioms Selected.retained
#print axioms deletion_costs
#print axioms Selected.bounds
#print axioms Selected.bounds_of_scale

end Goldbach19.Rich.System
