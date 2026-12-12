import Mathlib

namespace Goldbach19.Collision

open AddCircle Finset

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Count ordered close pairs on the two orbits by their positive index gaps. -/
theorem orbit_returns (M : ℕ) (θ φ : AddCircle (1:ℝ)) {R : ℝ} (hr : 0 ≤ R) :
    ∑ m ∈ range M, (((range M).filter (fun n =>
      ‖m • θ - n • θ‖ ≤ R ∧ ‖m • (-φ) - n • (-φ)‖ ≤ R)).card:ℝ) ≤
      (M:ℝ) * (1 + 2 * (((range M).filter (fun z =>
        0 < z ∧ ‖z • θ‖ ≤ R ∧ ‖z • φ‖ ≤ R)).card:ℝ)) := by
  let S := (range M).filter (fun z => 0 < z ∧ ‖z • θ‖ ≤ R ∧ ‖z • φ‖ ≤ R)
  let N (m : ℕ) := (range M).filter (fun n =>
    ‖m • θ - n • θ‖ ≤ R ∧ ‖m • (-φ) - n • (-φ)‖ ≤ R)
  have gap {i j : ℕ} (hij : j < i) (hi : i < M) (hθ : ‖i • θ - j • θ‖ ≤ R)
      (hφ : ‖i • (-φ) - j • (-φ)‖ ≤ R) : i - j ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_pos_of_lt hij, ?_, ?_⟩
    · rw [sub_nsmul θ hij.le, ← sub_eq_add_neg]
      exact hθ
    · have h : ‖(i - j) • (-φ)‖ ≤ R := by
        rw [sub_nsmul (-φ) hij.le, ← sub_eq_add_neg]
        exact hφ
      simpa only [smul_neg, norm_neg] using h
  have bound (m : ℕ) (hm : m ∈ range M) : (N m).card ≤ 1 + 2 * S.card := by
    have hdiag : m ∈ N m := mem_filter.mpr ⟨hm, by simp [hr]⟩
    let T := (N m).erase m
    have hlo : (T.filter (fun n => n < m)).card ≤ S.card := by
      apply card_le_card_of_injOn (fun n => m - n)
      · intro n hn
        obtain ⟨hnT, hnm⟩ := mem_filter.mp hn
        obtain ⟨_, hθ, hφ⟩ := mem_filter.mp (mem_erase.mp hnT).2
        exact gap hnm (mem_range.mp hm) hθ hφ
      · intro a ha b hb hab
        have ham := (mem_filter.mp ha).2
        have hbm := (mem_filter.mp hb).2
        dsimp only at hab
        omega
    have hhi : (T.filter (fun n => ¬ n < m)).card ≤ S.card := by
      apply card_le_card_of_injOn (fun n => n - m)
      · intro n hn
        obtain ⟨hnT, hnm⟩ := mem_filter.mp hn
        obtain ⟨hne, hnN⟩ := mem_erase.mp hnT
        obtain ⟨hnM, hθ, hφ⟩ := mem_filter.mp hnN
        rw [← dist_eq_norm, dist_comm, dist_eq_norm] at hθ hφ
        exact gap (by omega) (mem_range.mp hnM) hθ hφ
      · intro a ha b hb hab
        have ham := (mem_filter.mp ha).2
        have hbm := (mem_filter.mp hb).2
        dsimp only at hab
        omega
    have hparts := card_filter_add_card_filter_not (s := T) (fun n => n < m)
    have hcard : T.card + 1 = (N m).card := card_erase_add_one hdiag
    omega
  calc
    ∑ m ∈ range M, ((N m).card : ℝ) ≤ ∑ _m ∈ range M, (1 + 2 * (S.card : ℝ)) := by
      refine sum_le_sum fun m hm => ?_
      exact_mod_cast bound m hm
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

#print axioms orbit_returns

end Goldbach19.Collision
