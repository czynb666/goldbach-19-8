import Mathlib

/-!
# A finite tuple expansion of Dirichlet convolution

At a fixed index `n`, truncate each factor to divisors of `n` and expand it in
point masses. The coefficient is a sum over labelled tuples, allowing repetitions
and factors equal to one. Nonnegative weights rule out cancellation.
-/

namespace Goldbach19.Boxes

open ArithmeticFunction Finset
open scoped Classical

/-- Positive factorizations indexed by `ι`. At zero the set is empty. -/
noncomputable def factorTuples (ι : Type*) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => n.divisors).filter fun m => (∏ i, m i) = n ∧ n ≠ 0

theorem mem_factorTuples {ι : Type*} [Fintype ι] {n : ℕ} {m : ι → ℕ} :
    m ∈ factorTuples ι n ↔ (∏ i, m i) = n ∧ n ≠ 0 := by
  rw [factorTuples, mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h => ⟨fun i => Nat.mem_divisors.mpr ⟨?_, h.2⟩, h⟩⟩
  rw [← h.1]
  exact dvd_prod_of_mem m (mem_univ i)

private noncomputable def point (d : ℕ) (x : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k => if d = k ∧ k ≠ 0 then x else 0, by simp⟩

private theorem point_apply (d : ℕ) (x : ℝ) (k : ℕ) :
    point d x k = if d = k ∧ k ≠ 0 then x else 0 := rfl

private theorem point_mul (a b : ℕ) (x y : ℝ) :
    point a x * point b y = point (a * b) (x * y) := by
  ext k
  rw [ArithmeticFunction.mul_apply]
  calc
    _ = ∑ p ∈ k.divisorsAntidiagonal, if (a, b) = p then x * y else 0 := by
      refine sum_congr rfl ?_
      rintro ⟨u, v⟩ hp
      obtain ⟨hu, hv⟩ : u ≠ 0 ∧ v ≠ 0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      by_cases ha : a = u <;> by_cases hb : b = v <;> simp [point_apply, ha, hb, hu, hv]
    _ = _ := by simp [point_apply]

private theorem point_prod {ι : Type*} (s : Finset ι) (m : ι → ℕ) (x : ι → ℝ) :
    (∏ i ∈ s, point (m i) (x i)) = point (∏ i ∈ s, m i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    ext k
    by_cases hk : k = 1 <;> simp [point_apply, hk, eq_comm]
  | insert i s hi ih => rw [prod_insert hi, ih, point_mul, prod_insert hi, prod_insert hi]

private theorem prod_congr_divisors {ι : Type*} {f g : ι → ArithmeticFunction ℝ}
    {n : ℕ} (h : ∀ i, ∀ d ∈ n.divisors, f i d = g i d)
    (s : Finset ι) {k : ℕ} (hk : k ∈ n.divisors) :
    (∏ i ∈ s, f i) k = (∏ i ∈ s, g i) k := by
  induction s using Finset.induction_on generalizing k with
  | empty => rw [prod_empty, prod_empty]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hk
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1] at hd
    rw [h i _ (Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd, hn⟩),
      ih (Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd, hn⟩)]

/-- Exact coefficient formula for signed real arithmetic functions. -/
theorem prod_apply_eq_sum_factorTuples {ι : Type*} [Fintype ι]
    (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∏ i, f i) n = ∑ m ∈ factorTuples ι n, ∏ i, f i (m i) := by
  by_cases hn : n = 0
  · simp [hn, factorTuples]
  have h (i : ι) (d : ℕ) (hd : d ∈ n.divisors) :
      f i d = (∑ a ∈ n.divisors, point a (f i a)) d := by
    have hne := (Nat.pos_of_mem_divisors hd).ne'
    simp [sum_apply, point_apply, hne, hd]
  rw [prod_congr_divisors (g := fun i => ∑ a ∈ n.divisors, point a (f i a))
        h univ (Nat.mem_divisors_self n hn),
    prod_univ_sum (κ := fun _ => ℕ) (fun _ : ι => n.divisors) (fun i a => point a (f i a)),
    sum_apply, factorTuples, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [point_prod univ m (fun i => f i (m i)), point_apply]

/-- With nonnegative weights a single nonzero tuple suffices. -/
theorem prod_nonzero_of_nonneg {ι : Type*} [Fintype ι]
    {f : ι → ArithmeticFunction ℝ} (hf : ∀ i d, 0 ≤ f i d)
    {n : ℕ} {m : ι → ℕ} (hm : (∏ i, m i) = n) (hx : ∀ i, f i (m i) ≠ 0) :
    (∏ i, f i) n ≠ 0 := by
  have hn : n ≠ 0 := by
    rw [← hm, prod_ne_zero_iff]
    intro i _ hi
    exact hx i (by rw [hi, ArithmeticFunction.map_zero])
  rw [prod_apply_eq_sum_factorTuples]
  exact (sum_pos' (fun _ _ => prod_nonneg fun i _ => hf i _)
    ⟨m, mem_factorTuples.mpr ⟨hm, hn⟩, prod_pos fun i _ => (hf i _).lt_of_ne (hx i).symm⟩).ne'


end Goldbach19.Boxes
