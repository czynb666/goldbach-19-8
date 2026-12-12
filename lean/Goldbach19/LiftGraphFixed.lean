import Goldbach19.LiftGraphContact
import Goldbach19.LiftGraphEdge
import Goldbach19.LiftGraphPath
import Goldbach19.LiftGraphSelect

/-! # One fixed reversible contact graph and its rich endpoint pairs

Use only actual occupancies on the support of the contact counts. The cost
at a graph with many vertices is discounted by the same weight that appears
in the final degree bound, without imposing a separate vertex cutoff.
-/

namespace Goldbach19.LiftGraph

open Finset GraphBounds

noncomputable section

variable (X A Y : Finset ℕ) (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (st : ℕ × ℕ)

def fixedRow : Row (ℕ × ℕ) ℕ :=
  out (vertices X I g st) A (Y ×ˢ Y) (entries X I g st)

def order : ℝ := (vertices X I g st).card

def size : ℝ := ∑ x ∈ vertices X I g st, ((fixedRow X A Y I g st x).card : ℝ)

def degree : ℝ := size X A Y I g st / order X I g st

def supportCost : ℝ :=
  ∑ b ∈ Y ×ˢ Y with 0 < loads X I g A st b, pairWeight I g b ^ 2

/-- This row exposes both contact equalities and both retained records on
each side of an edge. No enlarge-and-forget step is needed here. -/
theorem fixedRow_supports : Supports I g A (fixedRow X A Y I g st) := by
  intro x y p q he
  obtain ⟨_, _, hp, hq, hne, _, _, hx, hy⟩ := mem_out.mp he
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := mem_entries.mp hx
  obtain ⟨_, _, _, h₄, h₅, h₆⟩ := mem_entries.mp hy
  exact ⟨hp, hq, hne, h₁, h₂, h₄, h₅, h₃.trans h₆.symm⟩

theorem fixedRow_closed {x y : ℕ × ℕ} {p q : ℕ} (he : (y, p, q) ∈ fixedRow X A Y I g st x) :
    x ∈ vertices X I g st ∧ y ∈ vertices X I g st ∧ (x, q, p) ∈ fixedRow X A Y I g st y :=
  ⟨(mem_out.mp he).1, (out_reverse he).1, (out_reverse he).2.1⟩

/-- The selected family consists of entire rich endpoint fibres, as far as
the lower bounds are concerned. All four labels are distinct. -/
structure Rich (P : Finset ContactPath) : Prop where
  family : ∀ p ∈ P, p.x ∈ vertices X I g st ∧ p.z ∈ vertices X I g st ∧
    p.y ∈ vertices X I g st ∧ InRow (fixedRow X A Y I g st) p ∧ Separated p ∧
    p.s ≠ p.l ∧ p.t ≠ p.f ∧
      degree X A Y I g st ^ 2 / (4 * order X I g st) ≤ ((sameEnds P p).card : ℝ)
  count : size X A Y I g st * degree X A Y I g st / 4 ≤ (P.card : ℝ)

variable {X A Y I g st} {S V R T μ : ℝ} {U : ℕ → ℝ}

private theorem entries_cellUnique : CellUnique A (Y ×ˢ Y) (entries X I g st) := by
  intro p _ b c _ _ x h h'
  exact entries_unique h h'

private theorem entries_bounds (ht : TwoCells I g) (hμ : 0 ≤ μ)
    (hcap : ∀ y ∈ Y, ∀ p ∈ A, tagged I g y p ≤ μ) (X : Finset ℕ) (st : ℕ × ℕ) :
    ∀ b ∈ Y ×ˢ Y, ∀ p ∈ A, ((entries X I g st b p).card : ℝ) ≤ 3 * μ :=
  fun b hb p hp => (entries_cap ht (hcap b.1 (mem_product.mp hb).1 p hp)).trans
    (by linarith only [hμ])

theorem select_fixed (hA : (A.card : ℝ) ≤ S) (hy : ∀ w ∈ I, g w ∈ Y)
    (ht : TwoCells I g) (hμ : 0 ≤ μ) (hcap : ∀ y ∈ Y, ∀ p ∈ A, tagged I g y p ≤ μ)
    (hS : 0 < S) (hT : 0 < T) (hV : 0 < V) (hR : 0 < R)
    (henergy : (∑ y ∈ Y, occupancy I g y ^ 2) = V)
    (hu : ∀ s ∈ A, 0 ≤ U s) (hsum : ∑ s ∈ A, U s ≤ T)
    (hpair : ∀ st ∈ A ×ˢ A, supportCost X A Y I g st ^ 2 ≤ U st.1 * U st.2)
    (hmass : R ≤ ∑ st ∈ A ×ˢ A, ∑ b ∈ Y ×ˢ Y, pairWeight I g b * loads X I g A st b)
    (hlarge : 24 * μ * S ≤ R ^ 2 / (4 * S * T * V)) :
    ∃ st ∈ A ×ˢ A, st.1 ≠ st.2 ∧ 0 < order X I g st ∧
      R ^ 2 / (4 * S * T * V) * (1 + S * Real.sqrt (order X I g st / V)) ≤ degree X A Y I g st ∧
      ∃ P : Finset ContactPath, Rich X A Y I g st P := by
  have hv (i : ℕ × ℕ) : 0 ≤ order X I g i := Nat.cast_nonneg _
  have hsv : (∑ i ∈ A ×ˢ A, order X I g i) ≤ V := (sum_vertices_le X A hy).trans_eq henergy
  have hzero (i : ℕ × ℕ) (_ : i ∈ A ×ˢ A) (hz : order X I g i = 0) : size X A Y I g i = 0 := by
    have he : vertices X I g i = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp hz)
    rw [size, he, sum_empty]
  let err := fun i => 3 * μ * S * order X I g i
  have herr : (∑ i ∈ A ×ˢ A, err i) ≤ 3 * μ * S * V := by
    unfold err
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsv (by positivity)
  have hsq := weighted_square_error (A ×ˢ A) (Y ×ˢ Y)
    (fun i => graphWeight S V (order X I g i)) (size X A Y I g) err (loads X I g A)
    (fun i _ => one_le_graphWeight hS.le V _) (fun i _ => mul_nonneg (by positivity) (hv i))
    herr (fun i _ => (out_bounds (fun b _ p _ => entries_sub i b p)
      entries_cellUnique hμ (entries_bounds ht hμ hcap X i) hA).2)
  obtain ⟨hc₁, hc₂⟩ := pair_costs hu hpair hA hsum
  obtain ⟨i, hi, hpos, hd⟩ := select_graph (A ×ˢ A) (Y ×ˢ Y) (order X I g) (supportCost X A Y I g)
    (size X A Y I g) (pairWeight I g) (loads X I g A) hS hT hV hR (fun i _ => hv i)
    hsv hzero hc₁ hc₂ (fun _ _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => le_rfl) hsq hmass hlarge
  have hne : i.1 ≠ i.2 := by
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact (mem_vertices.mp hx).2.1
  have hD : 24 * μ * S ≤ degree X A Y I g i :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 24 * μ * S) (one_le_graphWeight hS.le V _)).trans
      ((mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans (one_le_graphWeight hS.le V _))).trans hd)
  have hrow := (out_bounds (fun b _ p _ => entries_sub i b p)
    entries_cellUnique hμ (entries_bounds ht hμ hcap X i) hA).1
  obtain ⟨P, hp, hcount⟩ := exists_rich_paths (vertices X I g i) (fixedRow X A Y I g i)
    (fun _ _ _ he => out_reverse he) hrow hD
  exact ⟨i, hi, hne, hpos, hd, P, hp, hcount⟩

end

end Goldbach19.LiftGraph
