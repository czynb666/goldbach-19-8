import Mathlib

/-!
# From eventual integer scales to all real scales

The summands must form the same nonnegative sequence for every scale.
A single interval at floor x can omit the last odd integer.
-/

namespace Goldbach19.RealScales

open Finset

/-- The exact membership convention for the dyadic sum at a real scale. -/
theorem mem_real_interval {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ↔ x < n ∧ (n : ℝ) ≤ 2 * x := by
  rw [mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]

/-- Cover the interval by two consecutive integer blocks. -/
theorem cover (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, f n ≤
      (∑ n ∈ Ioc ⌊x⌋₊ (2 * ⌊x⌋₊), f n) +
       ∑ n ∈ Ioc (⌊x⌋₊ + 1) (2 * (⌊x⌋₊ + 1)), f n := by
  let I := Ioc ⌊x⌋₊ (2 * ⌊x⌋₊)
  let J := Ioc (⌊x⌋₊ + 1) (2 * (⌊x⌋₊ + 1))
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have h2 : ⌊2 * x⌋₊ < 2 * (⌊x⌋₊ + 1) := by
    apply (Nat.floor_lt (by linarith)).mpr
    push_cast
    linarith [Nat.lt_floor_add_one x]
  have sub : Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ⊆ I ∪ J := by
    intro n hn
    simp only [I, J, mem_union, mem_Ioc] at hn ⊢
    omega
  calc
    _ ≤ ∑ n ∈ I ∪ J, f n :=
      sum_le_sum_of_subset_of_nonneg sub fun n _ _ => hf n
    _ ≤ (∑ n ∈ I ∪ J, f n) + ∑ n ∈ I ∩ J, f n :=
      le_add_of_nonneg_right (sum_nonneg fun n _ => hf n)
    _ = _ := sum_union_inter

/-- The finite initial range costs only an increase of the constant. -/
theorem all_integers (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {p : ℝ} (hp : 0 ≤ p)
    (h : ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Ioc X (2 * X), f n ≤ A * (X : ℝ) ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Ioc X (2 * X), f n ≤ C * (X : ℝ) ^ p := by
  obtain ⟨A, N, hN⟩ := h
  let S := ∑ n ∈ range (2 * N + 1), f n
  let C := max 1 (max A S)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro X hX
  by_cases hNX : N ≤ X
  · apply (hN X hNX).trans
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hsub : Ioc X (2 * X) ⊆ range (2 * N + 1) := by
    intro n hn
    rw [mem_range]
    rw [mem_Ioc] at hn
    omega
  have hS : S ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ ≤ S := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hf n
    _ ≤ C := hS
    _ ≤ _ := le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (by exact_mod_cast hX) hp)

/-- The exponent and epsilon are unchanged. -/
theorem all_real (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {p : ℝ} (hp : 0 ≤ p)
    (h : ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Ioc X (2 * X), f n ≤ A * (X : ℝ) ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, f n ≤ C * x ^ p := by
  obtain ⟨K, hK, hb⟩ := all_integers f hf hp h
  refine ⟨K * (1 + (2 : ℝ)^p), by positivity, ?_⟩
  intro x hx
  have h1 : 1 ≤ x := by linarith
  have hm : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have hle := Nat.floor_le (by linarith : 0 ≤ x)
  have hle' : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
  apply (cover f hf h1).trans
  have hL := (hb _ hm).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hle hp) hK.le)
  have hR := (hb (⌊x⌋₊ + 1) (by omega)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hle' hp) hK.le)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at hR
  exact (add_le_add hL hR).trans_eq (by ring)

end Goldbach19.RealScales
