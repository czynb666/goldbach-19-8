import Goldbach19.RichModel
import Goldbach19.RichEdge
import Goldbach19.RichRotate

/-! # Summing the retained paths over denominator rows and middle vertices -/

namespace Goldbach19.Rich.System

open Finset GraphBounds
open scoped Classical

variable {V : Type*} {g : System V} {P : Finset (Route V)} {n : V × V → Plane}

/-- Only rows carrying a path through `z` have the lower weight cutoff.
The label pair and rounding integer are fixed on each ambient edge. -/
private theorem sum_at_middle (z : V) (Q : Finset ℤ) (hq : ∀ q ∈ Q, 0 < q)
    (hr : ∀ q : ℤ, 0 < q → RichRotate.RowHyp (g.vertices q) (g.row q) (g.part P n q)
      (g.W q) g.S g.F (g.S ^ 3) g.K g.G) :
    ∑ q ∈ Q, ((through (g.part P n q) z).card : ℝ) ≤
      2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * (g.out z).card *
        (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  let U := Q.filter fun q => 0 < (through (g.part P n q) z).card
  have pos (q : ℤ) (hu : q ∈ U) : 0 < q := hq q (mem_filter.mp hu).1
  have active (q : ℤ) (hu : q ∈ U) := RichRotate.fixed_q
    (α := g.α) (num := g.num q) (A := g.A) (Z := g.Z) (z := z)
    (hr q (pos q hu)) (pos q hu) (fun _ _ => rfl) rfl g.gpos g.kpos rfl (mem_filter.mp hu).2
  have hGZ : 0 ≤ g.G * g.Z := mul_nonneg g.gpos (div_nonneg (by positivity) g.kpos.le)
  have hsum : (∑ q ∈ U, ((through (g.part P n q) z).card : ℝ)) =
      ∑ q ∈ Q, ((through (g.part P n q) z).card : ℝ) := by
    refine sum_subset (filter_subset ..) fun q hmem hmiss => ?_
    apply Nat.cast_eq_zero.mpr
    by_contra hn
    exact hmiss (mem_filter.mpr ⟨hmem, Nat.pos_of_ne_zero hn⟩)
  rw [← hsum]
  refine RichEdge.through_sum (α := g.α z) (num := fun q => g.num q z)
    (row := fun q => g.row q z) (M := fun q => (through (g.part P n q) z).card)
    (E := g.out z) (G := g.G) (Z := g.Z) g.spos g.apos g.fpos hGZ pos
    (fun q hu => (mem_filter.mp (active q hu).1).2.1) (fun q hu => (active q hu).2.1)
    (fun q hu => (active q hu).2.2.1) (fun _ _ => filter_subset ..) ?_
    (fun q hu => (active q hu).2.2.2.2.2)
  rintro ⟨v, s, t⟩ he
  obtain ⟨hs, ht, hne, _⟩ := g.edge he
  refine ⟨s, t, g.j z v s t, by simpa only [Int.cast_natCast] using ht.lower,
    ((Nat.coprime_primes hs.prime ht.prime).mpr hne).isCoprime, ?_⟩
  intro q _ hrow
  exact ⟨g.num q v, (mem_filter.mp hrow).2.2.2⟩

/-- Partition first by the ordered pair's denominator, then by the middle
vertex. The ambient edge count enters linearly after summing over rows. -/
theorem kept_upper (l : g.Ledger (pairs P) (mass P) n)
    (hr : ∀ q : ℤ, 0 < q → RichRotate.RowHyp (g.vertices q) (g.row q) (g.part P n q)
      (g.W q) g.S g.F (g.S ^ 3) g.K g.G) :
    ((g.kept P n).card : ℝ) ≤ 2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * g.E *
      (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  let d := fun p : Route V => (n (ends p)).q
  let Q := (g.kept P n).image d
  have hq : ∀ q ∈ Q, 0 < q := by
    intro q h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact l.qpos _ (mem_image_of_mem ends (mem_filter.mp hp).1)
  have hd : (g.kept P n).card = ∑ q ∈ Q, (g.part P n q).card :=
    card_eq_sum_card_fiberwise (s := g.kept P n) (t := Q) (f := d)
      (fun _ hp => mem_image_of_mem d hp)
  have hz (q : ℤ) (h : q ∈ Q) : (g.part P n q).card =
      ∑ z ∈ g.X, (through (g.part P n q) z).card :=
    card_eq_sum_card_fiberwise (s := g.part P n q) (t := g.X) (f := GraphBounds.Path.z)
      (fun p hp => (mem_filter.mp ((hr q (hq q h)).middle p hp)).1)
  rw [hd, Nat.cast_sum, E, mul_sum, sum_mul]
  calc
    _ = ∑ q ∈ Q, ∑ z ∈ g.X, ((through (g.part P n q) z).card : ℝ) := by
      refine sum_congr rfl fun q h => ?_
      rw [hz q h, Nat.cast_sum]
    _ = ∑ z ∈ g.X, ∑ q ∈ Q, ((through (g.part P n q) z).card : ℝ) := sum_comm
    _ ≤ _ := sum_le_sum fun z _ => sum_at_middle z Q hq hr

#print axioms kept_upper

end Goldbach19.Rich.System
