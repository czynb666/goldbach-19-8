import Mathlib

/-! # Disjoint translates of positive frequency pairs -/

namespace Goldbach19.Collision

open Finset

private theorem separate {a b l k u : ℕ} (ha : a ≤ u) (hb : 0 < b) (hl : l < k) :
    a + l*u < b + k*u := by
  have h := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at h
  omega

/-- Translate all hits by multiples of a hit with maximum first
coordinate. Each copy has a disjoint first-coordinate interval.
The second coordinate can be arbitrary within the original box. -/
theorem translated_sum (S : Finset (ℕ × ℕ)) (L : ℕ) {H C : ℝ}
    (hh : 0 ≤ H) (hs : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ H ∧ (p.2:ℝ) ≤ H)
    (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hc : ∀ p ∈ S, ∀ q ∈ S, ∀ l < L, C ≤ f (p.1 + l*q.1) (p.2 + l*q.2)) :
    (S.card:ℝ) * L * C ≤
      ∑ a ∈ Icc 0 ⌊H*L⌋₊, ∑ b ∈ Icc 0 ⌊H*L⌋₊, f a b := by
  by_cases hne : S.Nonempty
  · obtain ⟨q,hq,hmax⟩ := exists_max_image S Prod.fst hne
    let I := Icc 0 ⌊H*L⌋₊
    let A := S ×ˢ range L
    let T (a : (ℕ × ℕ) × ℕ) := (a.1.1 + a.2*q.1, a.1.2 + a.2*q.2)
    have hi : Set.InjOn T A := by
      rintro ⟨p,l⟩ hpl ⟨r,k⟩ hrk he
      obtain ⟨hp,_⟩ := mem_product.mp hpl
      obtain ⟨hr,_⟩ := mem_product.mp hrk
      simp only [T, Prod.mk.injEq] at he
      have hel : l = k := by
        rcases lt_trichotomy l k with h|h|h
        · exact False.elim ((separate (hmax p hp) (hs r hr).1 h).ne he.1)
        · exact h
        · exact False.elim ((separate (hmax r hr) (hs p hp).1 h).ne he.1.symm)
      subst k
      exact Prod.ext (Prod.ext (Nat.add_right_cancel he.1) (Nat.add_right_cancel he.2)) rfl
    have hI (a b l : ℕ) (ha : (a:ℝ) ≤ H) (hb : (b:ℝ) ≤ H) (hl : l < L) :
        a+l*b ∈ I := by
      refine mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor ?_⟩
      push_cast
      have h : (l:ℝ)+1 ≤ L := by exact_mod_cast hl
      nlinarith only [ha, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) l),
        mul_le_mul_of_nonneg_left h hh]
    have hsub : A.image T ⊆ I ×ˢ I := by
      intro v hv
      obtain ⟨⟨p,l⟩,hp,rfl⟩ := mem_image.mp hv
      obtain ⟨h,hl⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨hI _ _ _ (hs p h).2.1 (hs q hq).2.1 (mem_range.mp hl),
        hI _ _ _ (hs p h).2.2 (hs q hq).2.2 (mem_range.mp hl)⟩
    let F (r : ℕ × ℕ) := f r.1 r.2
    calc
      _ = ∑ _v ∈ A, C := by rw [sum_const,nsmul_eq_mul]; simp [A,card_product]
      _ ≤ ∑ v ∈ A, F (T v) := by
        apply sum_le_sum
        rintro ⟨p,l⟩ h
        obtain ⟨hp,hl⟩ := mem_product.mp h
        exact hc p hp q hq l (mem_range.mp hl)
      _ = ∑ v ∈ A.image T, F v := (sum_image hi).symm
      _ ≤ ∑ v ∈ I ×ˢ I, F v :=
        sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hf _ _)
      _ = _ := by rw [sum_product]
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hf _ _

end Goldbach19.Collision
