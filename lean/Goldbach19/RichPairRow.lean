import Goldbach19.RichModel
import Goldbach19.RichRotate
import Goldbach19.LiftGraphContact

/-! # From contact paths and exact row edges to rotation -/

namespace Goldbach19.RichPair

open Finset GraphBounds Rich
open scoped Classical

theorem four_of_contacts {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {L : Finset ℕ}
    {out : Row (ℕ × ℕ) ℕ} (hs : LiftGraph.Supports I g L out) (ht : LiftGraph.TwoCells I g)
    (hl : ∀ p ∈ L, Nat.Prime p) : Four out := by
  intro T hr hsep hx hy
  exact hs.card_products ht hl hr hsep hx hy

variable {V : Type*} (g : Rich.System V) {q : ℤ} {P : Finset (Route V)}
  {n : V × V → Plane} {p : Route V}

/-- The same error and exact integer identity hold on all separated
paths in the enlarged row, with no assumption that they were selected. -/
theorem row_data (hq : 0 < q) :
    RowData (g.row q) g.S g.A (48 / 1024) g.α q (g.num q) := by
  refine ⟨g.spos, hq, by norm_num, g.four.subrow (fun _ => filter_subset _ _), ?_, ?_, ?_⟩
  · intro u v s t he
    obtain ⟨hs, ht, _⟩ := g.edge (mem_filter.mp he).1
    exact ⟨hs.lower, ht.lower⟩
  · intro u v s t he
    exact (mem_filter.mp (mem_filter.mp he).2.1).2.1
  · intro r hr sep
    obtain ⟨e₁, _, _, j⟩ := mem_filter.mp hr.1
    obtain ⟨e₂, _, _, k⟩ := mem_filter.mp hr.2.2.1
    obtain ⟨hs, ht, _, _, a⟩ := g.edge e₁
    obtain ⟨hl, hf, _, _, b⟩ := g.edge e₂
    have hu : g.S ^ 2 ≤ ((products r).1 : ℝ) ∧ ((products r).1 : ℝ) < 4 * g.S ^ 2 := by
      simpa only [products, Int.cast_mul, Int.cast_natCast] using RichLift.label_product g.spos hs hl
    have hv : g.S ^ 2 ≤ ((products r).2 : ℝ) ∧ ((products r).2 : ℝ) < 4 * g.S ^ 2 := by
      simpa only [products, Int.cast_mul, Int.cast_natCast] using RichLift.label_product g.spos ht hf
    exact ⟨hu.1, hu.2, hv.1, hv.2, PathArithmetic.primitive_of_primes hs.prime hl.prime ht.prime
      hf.prime sep.1 sep.2.2.1 sep.2.2.2 sep.2.1, g.J r, PathArithmetic.compose j k,
      RichPlane.fine_error g.apos.le g.upper g.scales.bpos (RichLift.path_error g.scales ht hl a b)⟩

theorem row_capacity (hq : 0 < q) (u : V) (hu : u ∈ g.vertices q) (v : V) :
    ((between (g.row q) u v).card : ℝ) ≤ 2 ^ 24 * g.S ^ 4 / g.W q u := by
  have hw : g.W q u ≤ 13 * g.F := (mem_filter.mp hu).2.2
  exact (row_data g hq).capacity u v (show g.W q u ≤ g.S ^ 4 by
    linarith only [hw, g.small, g.fpos])

/-- Selection by the good-pair test and by q keeps every partner with
the given ordered endpoints. -/
theorem part_sameEnds (hp : p ∈ g.part P n q) :
    sameEnds (g.part P n q) p = sameEnds P p := by
  obtain ⟨hkeep, hq⟩ := mem_filter.mp hp
  have hgood := (mem_filter.mp hkeep).2
  ext r
  constructor
  · intro hr
    obtain ⟨hr', he⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr').1).1, he⟩
  · intro hr
    obtain ⟨hr', hx, hy⟩ := mem_filter.mp hr
    have he : ends p = ends r := Prod.ext hx hy
    rw [he] at hgood hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hr', hgood⟩, hq⟩, hx, hy⟩

/-- Any reduced representative in the allowed strip must be the one used
by the row, even at a vertex reached only as a middle point. -/
theorem vertex_of_weight {z : V} {u : ℤ} (hq : 0 < q) (hz : z ∈ g.X)
    (hu : IsCoprime u q) (hw : g.w z q u ≤ 13 * g.F) :
    z ∈ g.vertices q ∧ g.num q z = u := by
  have hmin : g.W q z ≤ g.w z q u := by
    unfold Rich.System.W Rich.System.w RichDen.W Rich.System.num
    rw [abs_mul, abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (round_le _ _) (abs_nonneg _))
  have hwidth : 2 * (13 * g.F) < g.A := by linarith only [g.width, g.fpos]
  have he : g.num q z = u := RichDen.numerator_unique g.apos hwidth hq (hmin.trans hw) hw
  exact ⟨mem_filter.mpr ⟨hz, he.symm ▸ hu, hmin.trans hw⟩, he⟩

private theorem edge_in_row {x z : V} {s t : ℕ} {a b : ℤ}
    (hx : x ∈ g.vertices q ∧ g.num q x = a) (hz : z ∈ g.vertices q ∧ g.num q z = b)
    (he : (z, s, t) ∈ g.out x) (he' : (x, t, s) ∈ g.out z)
    (hj : (s : ℤ) * a - t * b = q * g.j x z s t) :
    (z, s, t) ∈ g.row q x ∧ (x, t, s) ∈ g.row q z := by
  refine ⟨mem_filter.mpr ⟨he, hx.1, hz.1, ?_⟩, mem_filter.mpr ⟨he', hz.1, hx.1, ?_⟩⟩
  · change (s : ℤ) * g.num q x - t * g.num q z = q * g.j x z s t
    rwa [hx.2, hz.2]
  · change (t : ℤ) * g.num q z - s * g.num q x = q * g.j z x t s
    rw [hx.2, hz.2, (g.edge he).2.2.2.1]
    linear_combination -hj

/-- An assigned path really uses two edges of the denominator row in both
directions. No hypothesis on the middle numerator is needed. -/
theorem part_mem (sel : g.Selected P) (ledger : g.Ledger (pairs P) (mass P) n)
    (rel : g.realizes P n) (hp : p ∈ g.part P n q) :
    p.z ∈ g.vertices q ∧ InRow (g.row q) p ∧ Separated p ∧
    (g.S ^ 3 < g.W q p.x ∧ g.W q p.x ≤ g.F) ∧
    (g.W q p.z ≤ 13 * g.W q p.x ∧ g.W q p.x ≤ 13 * g.W q p.z) := by
  obtain ⟨hkeep, rfl⟩ := mem_filter.mp hp
  obtain ⟨hp', hgood⟩ := mem_filter.mp hkeep
  obtain ⟨hx, hy, hstart, _⟩ := hgood
  have hm : ends p ∈ pairs P := mem_image_of_mem ends hp'
  have hq := ledger.qpos _ hm
  have hxb := (ledger.xbudget _ hm).1
  have hyb := (ledger.ybudget _ hm).1
  obtain ⟨hux, huz, huy⟩ := sel.mem p hp'
  obtain ⟨a, b, c, d⟩ := sel.row p hp'
  obtain ⟨hs, ht, _, _, herr⟩ := g.edge a
  obtain ⟨hl, hf, _⟩ := g.edge c
  have sep := sel.sep p hp'
  have prim := PathArithmetic.primitive_of_primes hs.prime hl.prime ht.prime hf.prime
    sep.1 sep.2.2.1 sep.2.2.2 sep.2.1
  obtain ⟨u, ⟨hu, hv, huq⟩, _⟩ := PathArithmetic.exact_middle (j := g.j p.x p.z p.s p.t)
    (k := g.j p.z p.y p.l p.f) prim hx hy (rel p hp')
  have hAY : g.A ≤ 4 * g.Y * g.S := g.upper.trans_eq (by rw [g.scales.grid]; ring)
  have hc : g.w p.z (n (ends p)).q u ≤ 13 * g.wx n (ends p) ∧
      g.wx n (ends p) ≤ 13 * g.w p.z (n (ends p)).q u :=
    RichRotate.edge_compare g.spos g.scales.ypos g.apos.le hAY hq hs.lower hs.upper ht.lower
      ht.upper hu herr
  have hF : g.F ≤ 13 * g.F := by linarith only [g.fpos]
  have X := vertex_of_weight g hq hux hx (hxb.trans hF)
  have Y := vertex_of_weight g hq huy hy (hyb.trans hF)
  have Z := vertex_of_weight g hq huz huq (hc.1.trans (mul_le_mul_of_nonneg_left hxb (by norm_num)))
  obtain ⟨a', b'⟩ := edge_in_row g X Z a b hu
  obtain ⟨c', d'⟩ := edge_in_row g Z Y c d hv
  refine ⟨Z.1, ⟨a', b', c', d'⟩, sep, ?_⟩
  unfold Rich.System.W
  rw [X.2, Z.2]
  exact ⟨⟨hstart, hxb⟩, hc⟩

theorem row_vertices (hq : 0 < q) (L : ℝ) (hL : 0 < L) (hb : L ≤ 13 * g.F) :
    (((g.vertices q).filter fun z => g.W q z ≤ L).card : ℝ) ≤ g.G * L := by
  refine le_trans ?_ (g.count q hq L hL (by linarith only [hb, g.fpos]))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz', hw⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz').1, g.num q z, hw⟩

/-- Rotation for each positive denominator, including those with no
assigned paths. All data come from the original system and its ledger. -/
theorem part_row {g : Rich.System V} (h : g.Selected P) (l : g.Ledger (pairs P) (mass P) n)
    (he : g.realizes P n) {q : ℤ} (hq : 0 < q) :
    RichRotate.RowHyp (g.vertices q) (g.row q) (g.part P n q) (g.W q)
      g.S g.F (g.S ^ 3) g.K g.G := by
  have hm := fun p (hp : p ∈ g.part P n q) => part_mem g h l he hp
  have hr := fun p (hp : p ∈ g.part P n q) => (hm p hp).2.1
  have hs := fun p (hp : p ∈ g.part P n q) => (hm p hp).2.2.1
  have hx := fun p (hp : p ∈ g.part P n q) => (hm p hp).2.2.2.1
  refine ⟨fun p hp => (hm p hp).1, hr, hs, hx, fun p hp => (hm p hp).2.2.2.2,
    ?_, fun u hu v _ => row_capacity g hq u hu v, row_vertices g hq⟩
  intro p hp
  refine (row_data g hq).partners hr hs g.rich hp (hx p hp).1.le ?_
  rw [part_sameEnds g hp]
  exact h.many p (mem_filter.mp (mem_filter.mp hp).1).1

#print axioms four_of_contacts
#print axioms row_data
#print axioms row_capacity
#print axioms part_sameEnds
#print axioms part_mem
#print axioms part_row

end Goldbach19.RichPair
