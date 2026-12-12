import Mathlib

namespace Goldbach19.Collision

open Finset

private lemma prefix_norm_add {n : ℝ} (hn : 0 < n) (x y : ℂ) :
    n * ‖x + y‖^2 ≤ (n+1) * (n * ‖x‖^2 + ‖y‖^2) := by
  calc
    _ ≤ n * (‖x‖ + ‖y‖)^2 := by gcongr; exact norm_add_le x y
    _ ≤ _ := by linarith only [sq_nonneg (n * ‖x‖ - ‖y‖)]

/-- At most one child prefix is needed at any cutoff. The other term,
when present, is the full left child. -/
private lemma prefix_step (E S : Finset ℕ) (f : ℕ → ℕ → ℂ) (k : ℕ → ℕ)
    (d : ℕ) {n : ℝ} (hn : 0 < n) :
    let L := S.filter (fun s => s < d)
    let R := S.filter (fun s => ¬ s < d)
    n * (∑ m ∈ E, ‖∑ s ∈ S with s < k m, f m s‖^2) ≤
      (n+1) * (n * (∑ m ∈ E, ‖∑ s ∈ L, f m s‖^2) +
        ((∑ m ∈ E, ‖∑ s ∈ L with s < k m, f m s‖^2) +
         (∑ m ∈ E, ‖∑ s ∈ R with s < k m, f m s‖^2))) := by
  intro L R
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have split_sum : (∑ s ∈ S with s < k m, f m s) =
      (∑ s ∈ L with s < k m, f m s) + (∑ s ∈ R with s < k m, f m s) := by
    rw [sum_filter (s := S), sum_filter (s := L), sum_filter (s := R)]
    exact (sum_filter_add_sum_filter_not S (fun s => s < d)
      (fun s => if s < k m then f m s else 0)).symm
  rw [split_sum]
  by_cases hcut : d < k m
  · have hL : L.filter (fun s => s < k m) = L :=
      filter_eq_self.mpr fun _ hs => lt_trans (mem_filter.mp hs).2 hcut
    rw [hL]
    refine (prefix_norm_add hn _ _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)
  · have hR : R.filter (fun s => s < k m) = ∅ := by
      refine filter_eq_empty_iff.mpr fun s hs hsk => ?_
      exact (mem_filter.mp hs).2 (lt_of_lt_of_le hsk (le_of_not_gt hcut))
    rw [hR, sum_empty, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity))
      (sq_nonneg _) (by positivity)

/-- Finite Rademacher–Menshov inequality for a different cutoff in each row. -/
theorem prefix_energy (E S : Finset ℕ) (f : ℕ → ℕ → ℂ) (w : ℕ → ℝ) (k : ℕ → ℕ)
    {l b : ℕ} (hs : ∀ s ∈ S, l ≤ s ∧ s < l + 2^b)
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    (∑ m ∈ E, ‖∑ s ∈ S with s < k m, f m s‖^2) ≤
      ((b:ℝ)+1)^2 * ∑ s ∈ S, w s := by
  induction b generalizing S l with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul]
    refine le_trans ?_ (h S (Subset.refl _))
    refine sum_le_sum fun m _ => ?_
    by_cases hcut : l < k m
    · have hS : S.filter (fun s => s < k m) = S := by
        refine filter_eq_self.mpr fun s hmem => ?_
        have hbound := (hs s hmem).2
        rw [pow_zero] at hbound
        omega
      rw [hS]
    · have hS : S.filter (fun s => s < k m) = ∅ :=
        filter_eq_empty_iff.mpr fun s hmem hsk => hcut (lt_of_le_of_lt (hs s hmem).1 hsk)
      simp only [hS, sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  | succ b ih =>
    let d := l + 2^b
    let L := S.filter (fun s => s < d)
    let R := S.filter (fun s => ¬ s < d)
    have hLS : L ⊆ S := filter_subset _ _
    have hRS : R ⊆ S := filter_subset _ _
    have hL := ih (S := L) (l := l)
      (fun s hmem => ⟨(hs s (hLS hmem)).1, (mem_filter.mp hmem).2⟩)
      (fun s hmem => hw s (hLS hmem)) (fun T ht => h T (ht.trans hLS))
    have hR := ih (S := R) (l := d) (by
      intro s hmem
      refine ⟨le_of_not_gt (mem_filter.mp hmem).2, ?_⟩
      have hbound := (hs s (hRS hmem)).2
      rw [pow_succ] at hbound
      dsimp only [d]
      omega)
      (fun s hmem => hw s (hRS hmem)) (fun T ht => h T (ht.trans hRS))
    have hsum : (∑ s ∈ L, w s) + (∑ s ∈ R, w s) = ∑ s ∈ S, w s :=
      sum_filter_add_sum_filter_not S (fun s => s < d) w
    have hchild := add_le_add hL hR
    rw [← mul_add, hsum] at hchild
    have hfull := (h L hLS).trans
      (sum_le_sum_of_subset_of_nonneg hLS (fun s hmem _ => hw s hmem))
    let n := (b : ℝ) + 1
    have hn : 0 < n := by unfold n; positivity
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_right₀ hn).mp
    refine (prefix_step E S f k d hn).trans ?_
    calc
      _ ≤ (n+1) * (n * (∑ s ∈ S, w s) + n^2 * (∑ s ∈ S, w s)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hfull hn.le) hchild) (by positivity)
      _ = n * ((n+1)^2 * ∑ s ∈ S, w s) := by ring

#print axioms prefix_energy

end Goldbach19.Collision
