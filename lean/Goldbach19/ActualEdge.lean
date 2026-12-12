import Goldbach19.RichLiftGraph
import Goldbach19.LiftGraphFixed
import Goldbach19.RichPair

/-! # Product multiplicity and signed edge offsets on the fixed contact row -/

namespace Goldbach19.Actual

open RichLift LiftGraph Finset

variable {S B Y : ℝ} {J A : Finset ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
  {p r : ℕ} (D : Grid S B Y J A I g) (U : Finset ℕ)

include D in
theorem four (st : ℕ × ℕ) : RichPair.Four (fixedRow J A U I g st) := by
  intro T hr hs hx hy
  exact (fixedRow_supports J A U I g st).card_products D.twoCells
    (fun a ha => (D.labels a ha).prime) hr hs hx hy

theorem edge (h : p.Coprime r) :
    ∀ ⦃x y s t⦄, (y, s, t) ∈ fixedRow J A U I g (p, r) x →
      Label S s ∧ Label S t ∧ s ≠ t ∧
      edgeJ t s (D.angle h y) (D.angle h x) = -edgeJ s t (D.angle h x) (D.angle h y) ∧
      |(s : ℝ) * D.angle h x - t * D.angle h y - edgeJ s t (D.angle h x) (D.angle h y)| ≤
        3 / (1024 * Y) := by
  intro x y s t he
  have support := fixedRow_supports J A U I g (p, r)
  obtain ⟨hs, ht, hne, _⟩ := support he
  obtain ⟨hx, hy, _⟩ := fixedRow_closed J A U I g (p, r) he
  have herr := D.edge h support hx hy he
  exact ⟨D.labels s hs, D.labels t ht, hne, edgeJ_reverse D.scales herr, herr⟩

#print axioms four
#print axioms edge

end Goldbach19.Actual
