import Goldbach19.GraphBounds

/-! # Directed edges in one fixed lift graph

For each cell pair, take all ordered pairs of labelled vertices and then
remove the pairs with equal labels. The source and its label recover the
cell pair, so forgetting it does not lose multiplicity.
-/

namespace Goldbach19.LiftGraph

open Finset GraphBounds
open scoped Classical

variable {V β κ : Type*}

/-- Disjointness across cells is only required at a fixed label. -/
def CellUnique (A : Finset β) (B : Finset κ) (F : κ → β → Finset V) : Prop :=
  ∀ ⦃p⦄, p ∈ A → ∀ ⦃b c⦄, b ∈ B → c ∈ B → ∀ ⦃x⦄, x ∈ F b p → x ∈ F c p → b = c

private noncomputable def allOut (W : Finset V) (A : Finset β) (B : Finset κ)
    (F : κ → β → Finset V) : Row V β := fun x =>
  (W ×ˢ (A ×ˢ A)).filter fun e =>
    x ∈ W ∧ ∃ b ∈ B, x ∈ F b e.2.1 ∧ e.1 ∈ F b e.2.2

/-- An edge stores the target and the ordered source and target labels. -/
noncomputable def out (W : Finset V) (A : Finset β) (B : Finset κ)
    (F : κ → β → Finset V) : Row V β := fun x =>
  (allOut W A B F x).filter fun e => e.2.1 ≠ e.2.2

variable {W : Finset V} {A : Finset β} {B : Finset κ} {F : κ → β → Finset V}
  {x : V} {e : V × β × β} {M S : ℝ}

private lemma mem_allOut : e ∈ allOut W A B F x ↔
    e.1 ∈ W ∧ e.2.1 ∈ A ∧ e.2.2 ∈ A ∧ x ∈ W ∧
      ∃ b ∈ B, x ∈ F b e.2.1 ∧ e.1 ∈ F b e.2.2 := by
  simp only [allOut, mem_filter, mem_product, and_assoc]

theorem mem_out : e ∈ out W A B F x ↔
    x ∈ W ∧ e.1 ∈ W ∧ e.2.1 ∈ A ∧ e.2.2 ∈ A ∧ e.2.1 ≠ e.2.2 ∧
      ∃ b ∈ B, x ∈ F b e.2.1 ∧ e.1 ∈ F b e.2.2 := by
  rw [out, mem_filter, mem_allOut]
  constructor
  · rintro ⟨⟨hy, hp, hq, hx, hb⟩, hne⟩
    exact ⟨hx, hy, hp, hq, hne, hb⟩
  · rintro ⟨hx, hy, hp, hq, hne, hb⟩
    exact ⟨⟨hy, hp, hq, hx, hb⟩, hne⟩

theorem out_reverse (he : e ∈ out W A B F x) :
    e.1 ∈ W ∧ (x, e.2.2, e.2.1) ∈ out W A B F e.1 ∧ e.2.1 ≠ e.2.2 := by
  obtain ⟨hx, hy, hp, hq, hne, b, hb, hxb, hyb⟩ := mem_out.mp he
  exact ⟨hy, mem_out.mpr ⟨hy, hx, hq, hp, hne.symm, b, hb, hyb, hxb⟩, hne⟩

/-- This applies to a row, a column or the diagonal of the label square. -/
private lemma card_le_labels (hu : CellUnique A B F) (hM : 0 ≤ M)
    (hc : ∀ b ∈ B, ∀ p ∈ A, ((F b p).card : ℝ) ≤ M)
    {T : Finset (V × β × β)} {L : Finset (β × β)}
    (ht : T ⊆ allOut W A B F x) (hl : ∀ a ∈ T, a.2 ∈ L) (hs : (L.card : ℝ) ≤ S) :
    (T.card : ℝ) ≤ M * S := by
  calc
    (T.card : ℝ) = ∑ k ∈ L, ((T.filter fun a => a.2 = k).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise (s := T) (t := L) (f := Prod.snd) hl, Nat.cast_sum]
    _ ≤ ∑ _k ∈ L, M := by
      apply sum_le_sum
      rintro ⟨p, q⟩ _
      let U := T.filter fun a => a.2 = (p, q)
      have info (a : V × β × β) (ha : a ∈ U) :
          p ∈ A ∧ q ∈ A ∧ ∃ b ∈ B, x ∈ F b p ∧ a.1 ∈ F b q := by
        obtain ⟨ha', heq⟩ := mem_filter.mp ha
        obtain ⟨_, hp, hq, _, hb⟩ := mem_allOut.mp (ht ha')
        rw [heq] at hp hq hb
        exact ⟨hp, hq, hb⟩
      change (U.card : ℝ) ≤ M
      rcases U.eq_empty_or_nonempty with hU | ⟨a, ha⟩
      · simpa only [hU, card_empty, Nat.cast_zero] using hM
      obtain ⟨hp, hq, b, hb, hx, _⟩ := info a ha
      refine le_trans ?_ (hc b hb q hq)
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn Prod.fst
      · intro d hd
        obtain ⟨_, _, c, hc', hx', hy⟩ := info d hd
        rw [hu hp hb hc' hx hx']
        exact hy
      · intro d hd f hf heq
        exact Prod.ext heq ((mem_filter.mp hd).2.trans (mem_filter.mp hf).2.symm)
    _ = M * L.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ M * S := mul_le_mul_of_nonneg_left hs hM

/-- Fix either label position, allowing the specified label to lie outside A. -/
theorem out_label_le (W : Finset V) (hu : CellUnique A B F) (hM : 0 ≤ M)
    (hc : ∀ b ∈ B, ∀ p ∈ A, ((F b p).card : ℝ) ≤ M) (hs : (A.card : ℝ) ≤ S)
    (x : V) (r : β) :
    (((out W A B F x).filter fun a => a.2.1 = r).card : ℝ) ≤ M * S ∧
    (((out W A B F x).filter fun a => a.2.2 = r).card : ℝ) ≤ M * S := by
  constructor
  · apply card_le_labels (W := W) (x := x) (L := ({r} : Finset β) ×ˢ A) hu hM hc
    · intro a ha
      exact (mem_filter.mp (mem_filter.mp ha).1).1
    · intro a ha
      obtain ⟨ha', hr⟩ := mem_filter.mp ha
      exact mem_product.mpr ⟨mem_singleton.mpr hr, (mem_out.mp ha').2.2.2.1⟩
    · simpa using hs
  · apply card_le_labels (W := W) (x := x) (L := A ×ˢ ({r} : Finset β)) hu hM hc
    · intro a ha
      exact (mem_filter.mp (mem_filter.mp ha).1).1
    · intro a ha
      obtain ⟨ha', hr⟩ := mem_filter.mp ha
      exact mem_product.mpr ⟨(mem_out.mp ha').2.2.1, mem_singleton.mpr hr⟩
    · simpa using hs

private lemma sum_sq_le_allOut (hsub : ∀ b ∈ B, ∀ p ∈ A, F b p ⊆ W)
    (hu : CellUnique A B F) :
    (∑ b ∈ B, (∑ p ∈ A, ((F b p).card : ℝ)) ^ 2) ≤
      ∑ x ∈ W, ((allOut W A B F x).card : ℝ) := by
  let P (b : κ) : Finset (Σ _ : β, V) := A.sigma (F b)
  let D := B.sigma fun b => P b ×ˢ P b
  let R := W.sigma (allOut W A B F)
  let enc : (Σ _ : κ, (Σ _ : β, V) × (Σ _ : β, V)) → (Σ _ : V, V × β × β) :=
    fun z => ⟨z.2.1.2, z.2.2.2, z.2.1.1, z.2.2.1⟩
  let dec : κ → (Σ _ : V, V × β × β) → (Σ _ : κ, (Σ _ : β, V) × (Σ _ : β, V)) :=
    fun b z => ⟨b, ⟨z.2.2.1, z.1⟩, ⟨z.2.2.2, z.2.1⟩⟩
  have hh : D.card ≤ R.card := by
    apply card_le_card_of_injOn enc
    · intro z hz
      obtain ⟨hb, hz'⟩ := mem_sigma.mp hz
      obtain ⟨hp, hx⟩ := mem_sigma.mp (mem_product.mp hz').1
      obtain ⟨hq, hy⟩ := mem_sigma.mp (mem_product.mp hz').2
      have hxW := hsub _ hb _ hp hx
      exact mem_sigma.mpr ⟨hxW, mem_allOut.mpr
        ⟨hsub _ hb _ hq hy, hp, hq, hxW, z.1, hb, hx, hy⟩⟩
    · intro z hz w hw he
      obtain ⟨hb, hz'⟩ := mem_sigma.mp hz
      obtain ⟨hc, hw'⟩ := mem_sigma.mp hw
      obtain ⟨hp, hx⟩ := mem_sigma.mp (mem_product.mp hz').1
      have hwx : (enc w).1 ∈ F w.1 (enc w).2.2.1 :=
        (mem_sigma.mp (mem_product.mp hw').1).2
      rw [← he] at hwx
      have hbc : z.1 = w.1 := hu hp hb hc hx hwx
      change dec z.1 (enc z) = dec w.1 (enc w)
      rw [he, hbc]
  simp only [D, R, P, card_sigma, card_product] at hh
  simpa only [sq, Nat.cast_sum, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hh

/-- The equal-label pairs cost at most one fibre per label at each source. -/
theorem sum_sq_le_edges (hsub : ∀ b ∈ B, ∀ p ∈ A, F b p ⊆ W)
    (hu : CellUnique A B F) (hM : 0 ≤ M)
    (hc : ∀ b ∈ B, ∀ p ∈ A, ((F b p).card : ℝ) ≤ M) (hs : (A.card : ℝ) ≤ S) :
    (∑ b ∈ B, (∑ p ∈ A, ((F b p).card : ℝ)) ^ 2) ≤
      (∑ x ∈ W, ((out W A B F x).card : ℝ)) + M * S * W.card := by
  have diag (x : V) :
      (((allOut W A B F x).filter fun a => a.2.1 = a.2.2).card : ℝ) ≤ M * S := by
    apply card_le_labels (W := W) (x := x) (L := A.image fun p => (p, p)) hu hM hc
    · exact filter_subset _ _
    · intro a ha
      obtain ⟨ha', heq⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨a.2.1, (mem_allOut.mp ha').2.1, Prod.ext rfl heq⟩
    · exact (Nat.cast_le.mpr card_image_le).trans hs
  calc
    _ ≤ ∑ x ∈ W, ((allOut W A B F x).card : ℝ) := sum_sq_le_allOut hsub hu
    _ ≤ ∑ x ∈ W, (((out W A B F x).card : ℝ) + M * S) := by
      refine sum_le_sum fun x _ => ?_
      have hsplit : ((allOut W A B F x).filter fun a => a.2.1 = a.2.2).card +
          (out W A B F x).card = (allOut W A B F x).card :=
        card_filter_add_card_filter_not (s := allOut W A B F x) (fun a => a.2.1 = a.2.2)
      rw [← hsplit, Nat.cast_add, add_comm]
      exact add_le_add le_rfl (diag x)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (W.card : ℝ)]

/-- The two bounds at the three-observation fibre cap. -/
theorem out_bounds {μ : ℝ} (hsub : ∀ b ∈ B, ∀ p ∈ A, F b p ⊆ W)
    (hu : CellUnique A B F) (hμ : 0 ≤ μ)
    (hc : ∀ b ∈ B, ∀ p ∈ A, ((F b p).card : ℝ) ≤ 3 * μ) (hs : (A.card : ℝ) ≤ S) :
    (∀ x ∈ W, ∀ r : β,
      (((out W A B F x).filter fun a => a.2.1 = r).card : ℝ) ≤ 3 * μ * S ∧
      (((out W A B F x).filter fun a => a.2.2 = r).card : ℝ) ≤ 3 * μ * S) ∧
    (∑ b ∈ B, (∑ p ∈ A, ((F b p).card : ℝ)) ^ 2) ≤
      (∑ x ∈ W, ((out W A B F x).card : ℝ)) + 3 * μ * S * W.card := by
  have hM : 0 ≤ 3 * μ := mul_nonneg (by norm_num) hμ
  exact ⟨fun x _ => out_label_le W hu hM hc hs x, sum_sq_le_edges hsub hu hM hc hs⟩

#print axioms out_reverse
#print axioms out_bounds

end Goldbach19.LiftGraph
