import Mathlib

open Finset

namespace Goldbach19.Collision

/-- Removing two elements at a time gives a strict lower bound from disjoint pairs. -/
private theorem prod_pairs {α : Type} [DecidableEq α] (x : α → ℝ)
    (hx : ∀ a, 1 ≤ x a) {B : ℝ} (hb : 1 ≤ B) (P : Finset α)
    (hp : ∀ a ∈ P, ∀ c ∈ P, a ≠ c → B < x a * x c)
    (n : ℕ) (hn : 2 * n ≤ P.card) (hpos : 0 < n) : B^n < ∏ a ∈ P, x a := by
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, ha, c, hc, hac⟩ := one_lt_card.mp (show 1 < P.card by omega)
    have hc' : c ∈ P.erase a := mem_erase.mpr ⟨hac.symm, hc⟩
    let Q := (P.erase a).erase c
    have hQ : Q ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
    have hcard : 2 * n ≤ Q.card := by
      unfold Q
      rw [card_erase_of_mem hc', card_erase_of_mem ha]
      omega
    have h1 : 1 ≤ ∏ b ∈ Q, x b := one_le_prod₀ fun b _ => hx b
    have hrest : B^n ≤ ∏ b ∈ Q, x b := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simpa only [pow_zero] using h1
      · exact (ih Q (fun b hb d hd => hp b (hQ hb) d (hQ hd)) hcard h).le
    rw [pow_succ', ← mul_prod_erase _ x ha, ← mul_prod_erase _ x hc', ← mul_assoc]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hp a ha c hc hac) hrest
      (zero_le_one.trans hb) (zero_lt_one.trans_le h1)

/-- There are exactly five atoms above the threshold. Each absorbs the entire
complement below the fourth-root cutoff, and every distinct pair exceeds the gap. -/
theorem five_atoms {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    {M T : ℝ} (hw : ∀ i, 1 ≤ w i) (hm : 1 < M) (ht : 1 ≤ T)
    (hp : ∏ i, w i = M) (hmT : M ≤ T^8) (ha : ∀ i, w i ≤ T^3)
    (hgap : ∀ A : Finset ι, (∏ i ∈ A, w i) ≤ T^3 → (∏ i ∈ A, w i)^4 < M) :
    let A := univ.filter fun i => T < w i
    let R := ∏ i ∈ Aᶜ, w i
    A.card = 5 ∧ (∀ i ∈ A, (w i * R)^4 < M) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → T^3 < w i * w j) := by
  intro A R
  have ht0 : 0 ≤ T := zero_le_one.trans ht
  have h8 : M ≤ (T^2)^4 := by rw [← pow_mul]; exact hmT
  have hR : 1 ≤ R := one_le_prod₀ fun i _ => hw i
  have htotal : (∏ i ∈ A, w i) * R = M := (prod_mul_prod_compl A w).trans hp
  -- Add the small atoms one at a time, starting with an empty set or a singleton.
  have habsorb (S : Finset ι) (hs : S ⊆ A) (hS : ∏ i ∈ S, w i ≤ T^3) :
      ((∏ i ∈ S, w i) * R)^4 < M := by
    have hd : Disjoint Aᶜ S :=
      disjoint_left.mpr fun _ hi hi' => (mem_compl.mp hi) (hs hi')
    have step (B : Finset ι) (hb : B ⊆ Aᶜ) : (∏ i ∈ B ∪ S, w i)^4 < M := by
      induction B using Finset.induction_on with
      | empty => simpa only [empty_union] using hgap S hS
      | @insert j B hj ih =>
        have hjA := mem_compl.mp (hb (mem_insert_self j B))
        have hjT : w j ≤ T :=
          le_of_not_gt fun h => hjA (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hjS : j ∉ B ∪ S := fun h => (mem_union.mp h).elim hj (fun h' => hjA (hs h'))
        have hprev : (∏ i ∈ B ∪ S, w i) ≤ T^2 :=
          le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (sq_nonneg T)
            ((ih ((subset_insert j B).trans hb)).le.trans h8)
        apply hgap
        rw [insert_union, prod_insert hjS, pow_succ']
        exact mul_le_mul hjT hprev (prod_nonneg fun i _ => zero_le_one.trans (hw i)) ht0
    have h := step Aᶜ (Subset.refl _)
    rw [prod_union hd, mul_comm] at h
    exact h
  have hsmall (i : ι) (hi : i ∈ A) : (w i * R)^4 < M := by
    simpa only [prod_singleton] using
      habsorb {i} (singleton_subset_iff.mpr hi) (by simpa using ha i)
  have hpair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → T^3 < w i * w j := by
    intro i hi j hj hij
    by_contra! hle
    have hprod : (∏ k ∈ ({i, j} : Finset ι), w k) = w i * w j := by
      rw [prod_insert (by simp [hij]), prod_singleton]
    have hlt := hgap {i, j} (hprod.trans_le hle)
    rw [hprod] at hlt
    have hlow : T^2 ≤ w i * w j := by
      rw [sq]
      exact mul_le_mul (mem_filter.mp hi).2.le (mem_filter.mp hj).2.le ht0
        (zero_le_one.trans (hw i))
    exact hlt.not_ge (h8.trans (pow_le_pow_left₀ (sq_nonneg T) hlow 4))
  refine ⟨?_, hsmall, hpair⟩
  have hne : A.Nonempty := by
    by_contra! hempty
    have h := habsorb ∅ (empty_subset _) (by rw [prod_empty]; exact one_le_pow₀ ht)
    rw [hempty, prod_empty, one_mul] at htotal
    rw [prod_empty, one_mul, htotal] at h
    exact h.not_ge (le_self_pow₀ hm.le (by decide))
  have hlo : 4 < A.card := by
    by_contra! hle
    have hlt : (∏ i ∈ A, (w i * R)^4) < ∏ _i ∈ A, M :=
      prod_lt_prod_of_nonempty₀
        (fun i _ => pow_pos (mul_pos (zero_lt_one.trans_le (hw i)) (zero_lt_one.trans_le hR)) _)
        hsmall hne
    rw [prod_pow, prod_mul_distrib, prod_const, prod_const] at hlt
    have hM : M ≤ (∏ i ∈ A, w i) * R^A.card := by
      rw [← htotal]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hR (card_pos.mpr hne).ne')
        (prod_nonneg fun i _ => zero_le_one.trans (hw i))
    exact hlt.not_ge ((pow_le_pow_right₀ hm.le hle).trans
      (pow_le_pow_left₀ (zero_le_one.trans hm.le) hM 4))
  have hhi : A.card < 6 := by
    by_contra! hle
    have hlt := prod_pairs w hw (one_le_pow₀ ht) A hpair 3 hle (by decide)
    rw [← pow_mul] at hlt
    have hupper : (∏ i ∈ A, w i) ≤ M := by
      rw [← htotal]
      exact le_mul_of_one_le_right (prod_nonneg fun i _ => zero_le_one.trans (hw i)) hR
    exact hlt.not_ge ((hupper.trans hmT).trans (pow_le_pow_right₀ ht (by decide)))
  omega


end Goldbach19.Collision
