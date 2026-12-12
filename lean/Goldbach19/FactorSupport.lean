import Mathlib

/-!
# Extracting factors from a nonzero Dirichlet convolution

Each witness is positive since every arithmetic function vanishes at zero.
The empty product is the unit mass at one.
-/

namespace Goldbach19.Boxes

open ArithmeticFunction Finset

/-- A nonzero Dirichlet convolution has a nonzero summand. -/
theorem pair_nonzero {f g : ArithmeticFunction ℝ} {n : ℕ} (h : (f*g) n ≠ 0) :
    ∃ a b : ℕ, a * b = n ∧ f a ≠ 0 ∧ g b ≠ 0 := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨p, hp, hfg⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1, p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1,
    left_ne_zero_of_mul hfg, right_ne_zero_of_mul hfg⟩

private theorem prod_nonzero_on {ι : Type*} (f : ι → ArithmeticFunction ℝ)
    (s : Finset ι) {n : ℕ} (h : (∏ i ∈ s, f i) n ≠ 0) :
    ∃ m : ι → ℕ, (∏ i ∈ s, m i) = n ∧ ∀ i ∈ s, f i (m i) ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty] at h
    have hn : n = 1 := Classical.byContradiction fun hne => h (one_apply_ne hne)
    exact ⟨fun _ => 1, by rw [prod_empty, hn], by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi] at h
    obtain ⟨a, b, hab, ha, hb⟩ := pair_nonzero h
    obtain ⟨m, hm, hf⟩ := ih hb
    refine ⟨Function.update m i a, ?_, ?_⟩
    · rw [prod_insert hi, Function.update_self, prod_update_of_notMem hi, hm, hab]
    · intro j hj
      rcases mem_insert.mp hj with rfl | hjs
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)]
        exact hf j hjs

/-- A nonzero product coefficient supplies one simultaneous tuple of factors. -/
theorem prod_nonzero {ι : Type*} [Fintype ι] (f : ι → ArithmeticFunction ℝ)
    {n : ℕ} (h : (∏ i, f i) n ≠ 0) :
    ∃ m : ι → ℕ, (∏ i, m i) = n ∧ ∀ i, f i (m i) ≠ 0 := by
  obtain ⟨m, hm, hf⟩ := prod_nonzero_on f univ h
  exact ⟨m, hm, fun i => hf i (mem_univ i)⟩


end Goldbach19.Boxes
