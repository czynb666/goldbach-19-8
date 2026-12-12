import Mathlib

open Finset

namespace Goldbach19.Collision

/-- Bounds for the remaining product and each of the five large atoms. -/
theorem atom_remainder {ι : Type} [DecidableEq ι] (A : Finset ι) (w : ι → ℝ)
    {M T R : ℝ} (ha : A.card = 5) (hw : ∀ i ∈ A, 1 ≤ w i)
    (hm : 1 < M) (ht : 1 ≤ T) (hr : 1 ≤ R) (hp : (∏ i ∈ A, w i)*R = M)
    (hsmall : ∀ i ∈ A, (w i * R)^4 < M)
    (hpair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → T^3 < w i * w j) :
    R^16 < M ∧ R^2 * T^15 < M^2 ∧ ∀ i ∈ A, T^12 * R < (w i)^3 * M := by
  have hA : A.Nonempty := card_pos.mp (by rw [ha]; decide)
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hT : 0 < T := zero_lt_one.trans_le ht
  constructor
  · have h : (∏ i ∈ A, (w i * R)^4) < ∏ _i ∈ A, M :=
      prod_lt_prod_of_nonempty₀
        (fun i hi => pow_pos (mul_pos (zero_lt_one.trans_le (hw i hi)) hR) 4) hsmall hA
    rw [prod_pow, prod_mul_distrib, prod_const, prod_const, ha] at h
    refine lt_of_mul_lt_mul_left ?_ (pow_nonneg (zero_le_one.trans hm.le) 4)
    calc
      M^4 * R^16 = ((∏ i ∈ A, w i) * R^5)^4 := by rw [← hp]; ring
      _ < M^5 := h
      _ = M^4 * M := pow_succ M 4
  -- Multiply the four pair inequalities incident to i.
  have hrow : ∀ i ∈ A, T^12 < (w i)^3 * (∏ j ∈ A, w j) := by
    intro i hi
    have hc : (A.erase i).card = 4 := by rw [card_erase_of_mem hi, ha]
    have h : (∏ _j ∈ A.erase i, T^3) < ∏ j ∈ A.erase i, w i * w j :=
      prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos hT 3)
        (fun j hj => hpair i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
        (card_pos.mp (by rw [hc]; decide))
    rw [prod_const, prod_mul_distrib, prod_const, hc, ← pow_mul] at h
    rw [← mul_prod_erase A w hi, ← mul_assoc, ← pow_succ]
    exact h
  constructor
  · -- Each unordered pair occurs twice in the product of all five rows.
    have h : (∏ _i ∈ A, T^12) < ∏ i ∈ A, (w i)^3 * (∏ j ∈ A, w j) :=
      prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos hT 12) hrow hA
    rw [prod_const, prod_mul_distrib, prod_pow, prod_const, ha] at h
    have htotal : T^15 < (∏ j ∈ A, w j)^2 := by
      apply lt_of_pow_lt_pow_left₀ 4 (sq_nonneg _)
      calc
        (T^15)^4 = (T^12)^5 := by ring
        _ < (∏ j ∈ A, w j)^3 * (∏ j ∈ A, w j)^5 := h
        _ = ((∏ j ∈ A, w j)^2)^4 := by ring
    rw [← hp, mul_comm _ R, mul_pow]
    exact mul_lt_mul_of_pos_left htotal (pow_pos hR 2)
  · intro i hi
    rw [← hp, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (hrow i hi) hR


end Goldbach19.Collision
