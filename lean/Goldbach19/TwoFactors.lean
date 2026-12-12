import Goldbach19.GroupSizes

/-! # Removing two distinct factors from a dyadic product -/

namespace Goldbach19.Boxes

open ArithmeticFunction Finset

variable {Y j : ℕ}

theorem rest_two (s : Shape Y j) {i l : Part j} (hne : i ≠ l) :
    rest s i = band (atom Y j l) (level s l) * side s ({i,l} : Finset (Part j))ᶜ := by
  have hl : (∏ a : Part j, if a = l then band (atom Y j a) (level s a) else 1) =
      band (atom Y j l) (level s l) := by simp
  rw [rest, ← hl, side, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  by_cases ha : a = l
  · subst a
    simp [other, hne.symm]
  simp [other, ha]

private theorem side_upper_card (s : Shape Y j) (A : Finset (Part j)) {n : ℕ}
    (hn : side s A n ≠ 0) : n ≤ 2^A.card * mass s A := by
  unfold side at hn
  obtain ⟨m, hm, h⟩ := prod_nonzero _ hn
  have hu (a : Part j) : m a ≤ if a ∈ A then 2 * 2^(level s a) else 1 := by
    have ha := h a
    by_cases he : a ∈ A
    · rw [ite_eq_left he] at ha ⊢
      exact (band_mem ha).2.1.le
    rw [ite_eq_right he] at ha ⊢
    exact le_of_eq (Classical.byContradiction fun hne => ha (one_apply_ne hne))
  rw [← hm]
  apply (prod_le_prod fun a _ => hu a).trans_eq
  rw [← prod_filter, filter_mem_eq_of_subset (subset_univ A), prod_mul_distrib, prod_const, mass]

theorem two_support (s : Shape Y j) {i l : Part j} (hne : i ≠ l) (hj : j ∈ Icc 1 40)
    {n : ℕ} (hn : side s ({i,l} : Finset (Part j))ᶜ n ≠ 0) :
    0 < n ∧ n * width s i * width s l ≤ 2^78 * length s := by
  refine ⟨(mass_pos s _).trans_le (side_support s _ hj hn).1, ?_⟩
  have hc : (({i,l} : Finset (Part j))ᶜ).card ≤ 78 := by
    rw [card_compl, part_card (mem_Icc.mp hj).1, card_pair hne]
    have := (mem_Icc.mp hj).2
    omega
  have hw : mass s {i,l} = width s i * width s l := by
    rw [mass, prod_pair hne, width, width]
  have hu := (side_upper_card s _ hn).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc))
  rw [mul_assoc, ← hw]
  apply (Nat.mul_le_mul_right _ hu).trans_eq
  rw [mul_assoc, mul_comm (mass s ({i,l} : Finset (Part j))ᶜ), mass_split]

end Goldbach19.Boxes
