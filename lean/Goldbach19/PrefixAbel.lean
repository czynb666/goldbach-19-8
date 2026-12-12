import Mathlib

namespace Goldbach19.Collision

open Finset

/-- A decreasing cutoff on a finite set is bounded in norm by one unweighted prefix. -/
theorem prefix_abel (S : Finset ℕ) (f : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : AntitoneOn w (S : Set ℕ)) (hw0 : ∀ s ∈ S, 0 ≤ w s)
    (hw1 : ∀ s ∈ S, w s ≤ 1) :
    ∃ k : ℕ, ‖∑ s ∈ S, (w s:ℂ) * f s‖ ≤ ‖∑ s ∈ S with s < k, f s‖ := by
  -- Subtract a common lower bound c, leaving each weight at most 1 - c.
  have aux (T : Finset ℕ) (hT : T ⊆ S) (c : ℝ) (hc : ∀ s ∈ T, c ≤ w s) :
      ∃ k : ℕ, ‖∑ s ∈ T, ((w s - c : ℝ) : ℂ) * f s‖ ≤
        (1 - c) * ‖∑ s ∈ T with s < k, f s‖ := by
    induction T using Finset.induction_on_max generalizing c with
    | empty => exact ⟨0, by simp⟩
    | insert m T hlt ih =>
      have hm : m ∉ T := fun h => (hlt m h).false
      have hmS : m ∈ S := hT (mem_insert_self m T)
      have htS : T ⊆ S := (subset_insert m T).trans hT
      have hcm := sub_nonneg.mpr (hc m (mem_insert_self m T))
      have hm1 := sub_nonneg.mpr (hw1 m hmS)
      obtain ⟨k, hrest⟩ := ih htS (w m) (fun s hs => hw (htS hs) hmS (hlt s hs).le)
      -- Both the old prefix and the full sum are prefixes after inserting m.
      have hp : (insert m T).filter (fun s => s < min k m) = T.filter (fun s => s < k) := by
        rw [filter_insert, ite_eq_right (not_lt_of_ge (min_le_right k m))]
        exact filter_congr fun s hs => by simp [lt_min_iff, hlt s hs]
      have hall : (insert m T).filter (fun s => s < m + 1) = insert m T := by
        apply filter_true_of_mem
        intro s hs
        rcases mem_insert.mp hs with rfl | hs
        · exact Nat.lt_succ_self _
        · exact (hlt s hs).trans (Nat.lt_succ_self m)
      obtain ⟨j, hfull, hpre⟩ : ∃ j : ℕ,
          ‖∑ s ∈ insert m T, f s‖ ≤ ‖∑ s ∈ insert m T with s < j, f s‖ ∧
          ‖∑ s ∈ T with s < k, f s‖ ≤ ‖∑ s ∈ insert m T with s < j, f s‖ := by
        rcases le_total ‖∑ s ∈ insert m T, f s‖ ‖∑ s ∈ T with s < k, f s‖ with h | h
        · exact ⟨min k m, by rw [hp]; exact ⟨h, le_rfl⟩⟩
        · exact ⟨m + 1, by rw [hall]; exact ⟨le_rfl, h⟩⟩
      have hsplit : (∑ s ∈ insert m T, ((w s - c : ℝ) : ℂ) * f s) =
          ((w m - c : ℝ) : ℂ) * (∑ s ∈ insert m T, f s) +
          ∑ s ∈ T, ((w s - w m : ℝ) : ℂ) * f s := by
        rw [sum_insert hm, sum_insert hm, mul_add, add_assoc, mul_sum, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun s _ => ?_
        rw [← add_mul, ← Complex.ofReal_add]
        ring_nf
      refine ⟨j, ?_⟩
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcm]
      refine (add_le_add (mul_le_mul_of_nonneg_left hfull hcm)
        (hrest.trans (mul_le_mul_of_nonneg_left hpre hm1))).trans ?_
      rw [← add_mul, sub_add_sub_cancel']
  simpa using aux S (Subset.refl S) 0 hw0

#print axioms prefix_abel

end Goldbach19.Collision
