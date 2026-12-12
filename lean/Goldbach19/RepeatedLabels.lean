import Mathlib

/-! # Transport of sums and pair counts with repeated labels

Only a bound for the cardinalities of the fibers is needed. A pair of
coincident values can come from two different labels. -/

namespace Goldbach19.Collision

open Finset

variable {α β : Type} [DecidableEq β] {E : Finset α} {S : Finset β}
  {q : α → β} {D : ℝ}

theorem sum_by_label (E : Finset α) (S : Finset β) (q : α → β)
    (hq : ∀ a ∈ E, q a ∈ S) {M : Type} [AddCommMonoid M] (g : α → M) :
    (∑ a ∈ E, g a) = ∑ b ∈ S, ∑ a ∈ E with q a = b, g a := by
  rw [sum_fiberwise_eq_sum_filter]
  exact (congrArg (fun U : Finset α => ∑ a ∈ U, g a) (filter_eq_self.mpr hq)).symm

theorem sum_repeated (f : β → ℝ) (hq : ∀ a ∈ E, q a ∈ S)
    (hm : ∀ b ∈ S, ((E.filter fun a => q a = b).card:ℝ) ≤ D)
    (hf : ∀ b ∈ S, 0 ≤ f b) :
    (∑ a ∈ E, f (q a)) ≤ D * ∑ b ∈ S, f b := by
  rw [sum_by_label E S q hq, mul_sum]
  refine sum_le_sum fun b hb => ?_
  calc
    _ = ∑ _a ∈ E with q _a = b, f b :=
      sum_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2
    _ = ((E.filter fun a => q a = b).card:ℝ) * f b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm b hb) (hf b hb)

theorem pair_repeated (f : β → β → ℝ) (hd : 0 ≤ D) (hq : ∀ a ∈ E, q a ∈ S)
    (hm : ∀ b ∈ S, ((E.filter fun a => q a = b).card:ℝ) ≤ D)
    (hf : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ f a b) :
    (∑ a ∈ E, ∑ b ∈ E, f (q a) (q b)) ≤ D^2 * ∑ a ∈ S, ∑ b ∈ S, f a b := by
  calc
    _ ≤ ∑ a ∈ E, D * ∑ b ∈ S, f (q a) b :=
      sum_le_sum fun a ha => sum_repeated (f (q a)) hq hm (hf _ (hq _ ha))
    _ = D * ∑ a ∈ E, ∑ b ∈ S, f (q a) b := by rw [mul_sum]
    _ ≤ _ := by
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (sum_repeated (fun a => ∑ b ∈ S, f a b) hq hm (fun a ha => sum_nonneg (hf a ha))) hd

end Goldbach19.Collision
