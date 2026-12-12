import Goldbach19.GraphBounds

/-! # Two-step paths with distinct labels and many paths at the same endpoints

At each middle vertex choose two outgoing edges, reversing the first one.
We discard repeated labels before selecting whole ordered endpoint fibres.
-/

namespace Goldbach19.LiftGraph

open Finset GraphBounds
open scoped Classical

variable {V A : Type*}

private noncomputable def hits (R : Finset (V × A × A)) (a : A) :=
  (R.filter fun e => e.2.1 = a) ∪ (R.filter fun e => e.2.2 = a)

private noncomputable def continuations (R : Finset (V × A × A)) (e : V × A × A) :=
  R \ (hits R e.2.1 ∪ hits R e.2.2)

private lemma continuations_card (R : Finset (V × A × A)) {M : ℝ}
    (hcap : ∀ a : A, ((R.filter fun e => e.2.1 = a).card : ℝ) ≤ M ∧
      ((R.filter fun e => e.2.2 = a).card : ℝ) ≤ M) (e : V × A × A) :
    (R.card : ℝ) - 4 * M ≤ ((continuations R e).card : ℝ) := by
  have hu (B C : Finset (V × A × A)) : ((B ∪ C).card : ℝ) ≤ B.card + (C.card : ℝ) := by
    exact_mod_cast card_union_le B C
  have hh (a : A) : ((hits R a).card : ℝ) ≤ M + M :=
    (hu _ _).trans (add_le_add (hcap a).1 (hcap a).2)
  have he : (R.card : ℝ) ≤ (continuations R e).card +
      ((hits R e.2.1 ∪ hits R e.2.2).card : ℝ) := by
    unfold continuations
    exact_mod_cast card_le_card_sdiff_add_card
  linarith only [he, hu (hits R e.2.1) (hits R e.2.2), hh e.2.1, hh e.2.2]

private abbrev Choices (V A : Type*) := Σ _ : V, Σ _ : V × A × A, V × A × A

private def assemble : Choices V A ↪ GraphBounds.Path V A where
  toFun i := ⟨i.2.1.1, i.1, i.2.2.1, i.2.1.2.2, i.2.1.2.1, i.2.2.2.1, i.2.2.2.2⟩
  inj' := by
    intro i j h
    exact congrArg (fun p : GraphBounds.Path V A =>
      (⟨p.z, (p.x, p.t, p.s), (p.y, p.l, p.f)⟩ : Choices V A)) h

private noncomputable def paths (W : Finset V) (out : Row V A) : Finset (GraphBounds.Path V A) :=
  (W.sigma fun z => (out z).sigma (continuations (out z))).map assemble

private lemma paths_card (W : Finset V) (out : Row V A) {M : ℝ}
    (hcap : ∀ z ∈ W, ∀ a : A, (((out z).filter fun e => e.2.1 = a).card : ℝ) ≤ M ∧
      (((out z).filter fun e => e.2.2 = a).card : ℝ) ≤ M) :
    let E := ∑ z ∈ W, ((out z).card : ℝ)
    E * (E / W.card) - E * (4 * M) ≤ ((paths W out).card : ℝ) := by
  intro E
  let d (z : V) := ((out z).card : ℝ)
  have cs : E * (E / W.card) ≤ ∑ z ∈ W, d z ^ 2 := by
    rw [← mul_div_assoc, ← sq]
    simpa [E, d] using sq_sum_div_le_sum_sq_div W d (g := fun _ => 1) (fun _ _ => zero_lt_one)
  calc
    _ ≤ (∑ z ∈ W, d z ^ 2) - E * (4 * M) := sub_le_sub cs le_rfl
    _ = ∑ z ∈ W, d z * (d z - 4 * M) := by
      simp only [mul_sub, ← sq, sum_sub_distrib, ← sum_mul, d, E]
    _ ≤ _ := by
      simp only [paths, card_map, card_sigma, Nat.cast_sum]
      refine sum_le_sum fun z hz => ?_
      calc
        _ = ∑ _e ∈ out z, (d z - 4 * M) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun e _ => continuations_card (out z) (hcap z hz) e

private lemma paths_mem (W : Finset V) (out : Row V A)
    (hedge : ∀ z ∈ W, ∀ e ∈ out z, e.1 ∈ W ∧ (z, e.2.2, e.2.1) ∈ out e.1 ∧ e.2.1 ≠ e.2.2)
    (p : GraphBounds.Path V A) (hp : p ∈ paths W out) :
    p.x ∈ W ∧ p.z ∈ W ∧ p.y ∈ W ∧ InRow out p ∧ Separated p ∧ p.s ≠ p.l ∧ p.t ≠ p.f := by
  obtain ⟨⟨z, e, f⟩, hi, rfl⟩ := mem_map.mp hp
  obtain ⟨hz, hef⟩ := mem_sigma.mp hi
  obtain ⟨he, hf⟩ := mem_sigma.mp hef
  obtain ⟨hf, hk⟩ := mem_sdiff.mp hf
  have hx := hedge z hz e he
  have hy := hedge z hz f hf
  simp only [hits, mem_union, mem_filter, hf, true_and, not_or, ← ne_eq] at hk
  exact ⟨hx.1, hz, hy.1, ⟨hx.2.1, he, hf, hy.2.1⟩,
    ⟨hx.2.2.symm, hy.2.2, hk.2.2.symm, hk.1.1⟩, hk.2.1.symm, hk.1.2.symm⟩

/-- Retain entire fibres, so their sizes are unchanged in the selected set. -/
private lemma keep_fibres {ι κ : Type*} [DecidableEq κ] (T : Finset ι) (U : Finset κ) (f : ι → κ)
    (hm : ∀ i ∈ T, f i ∈ U) (K : ℝ) (hK : 0 ≤ K) :
    ∃ P ⊆ T, (∀ i ∈ P, K ≤ ((P.filter fun j => f j = f i).card : ℝ)) ∧
      (T.card : ℝ) ≤ P.card + (U.card : ℝ) * K := by
  let F (y : κ) := T.filter fun i => f i = y
  let P := T.filter fun i => K ≤ ((F (f i)).card : ℝ)
  have sub : P ⊆ T := filter_subset _ _
  have keep (y : κ) (hy : K ≤ ((F y).card : ℝ)) :
      ((F y).card : ℝ) ≤ ((P.filter fun i => f i = y).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hi, hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, by rw [hf]; exact hy⟩, hf⟩
  refine ⟨P, sub, ?_, ?_⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact h.trans (keep _ h)
  · have bound (y : κ) (_ : y ∈ U) :
        ((F y).card : ℝ) ≤ ((P.filter fun i => f i = y).card : ℝ) + K := by
      by_cases h : K ≤ ((F y).card : ℝ)
      · exact (keep y h).trans (le_add_of_nonneg_right hK)
      · exact (le_of_not_ge h).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hb := sum_le_sum bound
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hb
    rw [card_eq_sum_card_fiberwise (s := T) (t := U) (f := f) (fun i hi => hm i hi),
      card_eq_sum_card_fiberwise (s := P) (t := U) (f := f) (fun i hi => hm i (sub hi)),
      Nat.cast_sum, Nat.cast_sum]
    exact hb

/-- A reversible row above the average degree threshold supplies many paths
with four distinct labels, each in a large ordered endpoint fibre. -/
theorem exists_rich_paths (W : Finset V) (out : Row V A) {μ S : ℝ}
    (hedge : ∀ z ∈ W, ∀ e ∈ out z, e.1 ∈ W ∧ (z, e.2.2, e.2.1) ∈ out e.1 ∧ e.2.1 ≠ e.2.2)
    (hcap : ∀ z ∈ W, ∀ a : A, (((out z).filter fun e => e.2.1 = a).card : ℝ) ≤ 3 * μ * S ∧
      (((out z).filter fun e => e.2.2 = a).card : ℝ) ≤ 3 * μ * S) :
    let E := ∑ z ∈ W, ((out z).card : ℝ)
    let D := E / W.card
    24 * μ * S ≤ D →
      ∃ P : Finset (GraphBounds.Path V A),
        (∀ p ∈ P, p.x ∈ W ∧ p.z ∈ W ∧ p.y ∈ W ∧ InRow out p ∧ Separated p ∧
          p.s ≠ p.l ∧ p.t ≠ p.f ∧ D ^ 2 / (4 * W.card) ≤ ((sameEnds P p).card : ℝ)) ∧
        E * D / 4 ≤ (P.card : ℝ) := by
  intro E D hD
  have total : E * D / 2 ≤ ((paths W out).card : ℝ) := by
    have hE : 0 ≤ E := sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine le_trans ?_ (paths_card W out hcap)
    change E * D / 2 ≤ E * D - E * (4 * (3 * μ * S))
    linarith only [mul_le_mul_of_nonneg_left hD hE]
  have hm (p) (hp : p ∈ paths W out) : (p.x, p.y) ∈ W ×ˢ W := by
    obtain ⟨hx, _, hy, _⟩ := paths_mem W out hedge p hp
    exact mem_product.mpr ⟨hx, hy⟩
  obtain ⟨P, sub, rich, loss⟩ := keep_fibres (paths W out) (W ×ˢ W)
    (fun p => (p.x, p.y)) hm (D ^ 2 / (4 * W.card)) (by positivity)
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx, hz, hy, hr, hs, hsl, htf⟩ := paths_mem W out hedge p (sub hp)
    refine ⟨hx, hz, hy, hr, hs, hsl, htf, (rich p hp).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
    intro q hq
    obtain ⟨hq, heq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq, Prod.mk.inj heq.symm⟩
  · have scale : (W.card : ℝ) ^ 2 * (D ^ 2 / (4 * W.card)) = E * D / 4 := by
      by_cases h : (W.card : ℝ) = 0
      · simp [D, h]
      · dsimp only [D]
        field_simp
    rw [card_product, Nat.cast_mul, ← sq, scale] at loss
    linarith only [total, loss]

end Goldbach19.LiftGraph
