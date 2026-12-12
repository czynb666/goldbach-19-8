import Mathlib

namespace Goldbach19.Collision

open Finset

private lemma key_norm_add {n : ℝ} (hn : 0 < n) (x y : ℂ) :
    n * ‖x + y‖^2 ≤ (n+1) * (n * ‖x‖^2 + ‖y‖^2) := by
  calc
    _ ≤ n * (‖x‖ + ‖y‖)^2 := by gcongr; exact norm_add_le x y
    _ ≤ _ := by linarith only [sq_nonneg (n * ‖x‖ - ‖y‖)]

/-- At most one child prefix is needed at any cutoff. The other term,
when present, is the full left child. -/
private lemma key_step {α β : Type} (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (q : α → ℕ) (k : β → ℕ)
    (d : ℕ) {n : ℝ} (hn : 0 < n) :
    let L := S.filter (fun s => q s < d)
    let R := S.filter (fun s => ¬ q s < d)
    n * (∑ m ∈ E, ‖∑ s ∈ S with q s < k m, f m s‖^2) ≤
      (n+1) * (n * (∑ m ∈ E, ‖∑ s ∈ L, f m s‖^2) +
        ((∑ m ∈ E, ‖∑ s ∈ L with q s < k m, f m s‖^2) +
         (∑ m ∈ E, ‖∑ s ∈ R with q s < k m, f m s‖^2))) := by
  intro L R
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have split_sum : (∑ s ∈ S with q s < k m, f m s) =
      (∑ s ∈ L with q s < k m, f m s) + (∑ s ∈ R with q s < k m, f m s) := by
    rw [sum_filter (s := S), sum_filter (s := L), sum_filter (s := R)]
    exact (sum_filter_add_sum_filter_not S (fun s => q s < d)
      (fun s => if q s < k m then f m s else 0)).symm
  rw [split_sum]
  by_cases hcut : d < k m
  · have hL : L.filter (fun s => q s < k m) = L :=
      filter_eq_self.mpr fun _ hs => lt_trans (mem_filter.mp hs).2 hcut
    rw [hL]
    refine (key_norm_add hn _ _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)
  · have hR : R.filter (fun s => q s < k m) = ∅ := by
      refine filter_eq_empty_iff.mpr fun s hs hsk => ?_
      exact (mem_filter.mp hs).2 (lt_of_lt_of_le hsk (le_of_not_gt hcut))
    rw [hR, sum_empty, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity))
      (sq_nonneg _) (by positivity)

/-- Finite Rademacher–Menshov inequality for a different cutoff in each row. -/
private lemma key_energy_range {α β : Type} (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (w : α → ℝ) (q : α → ℕ) (k : β → ℕ)
    {l b : ℕ} (hs : ∀ s ∈ S, l ≤ q s ∧ q s < l + 2^b)
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    (∑ m ∈ E, ‖∑ s ∈ S with q s < k m, f m s‖^2) ≤
      ((b:ℝ)+1)^2 * ∑ s ∈ S, w s := by
  induction b generalizing S l with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul]
    refine le_trans ?_ (h S (Subset.refl _))
    refine sum_le_sum fun m _ => ?_
    by_cases hcut : l < k m
    · have hS : S.filter (fun s => q s < k m) = S := by
        refine filter_eq_self.mpr fun s hmem => ?_
        have hbound := (hs s hmem).2
        rw [pow_zero] at hbound
        omega
      rw [hS]
    · have hS : S.filter (fun s => q s < k m) = ∅ :=
        filter_eq_empty_iff.mpr fun s hmem hsk => hcut (lt_of_le_of_lt (hs s hmem).1 hsk)
      simp only [hS, sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  | succ b ih =>
    let d := l + 2^b
    let L := S.filter (fun s => q s < d)
    let R := S.filter (fun s => ¬ q s < d)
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
      sum_filter_add_sum_filter_not S (fun s => q s < d) w
    have hchild := add_le_add hL hR
    rw [← mul_add, hsum] at hchild
    have hfull := (h L hLS).trans
      (sum_le_sum_of_subset_of_nonneg hLS (fun s hmem _ => hw s hmem))
    let n := (b : ℝ) + 1
    have hn : 0 < n := by unfold n; positivity
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_right₀ hn).mp
    refine (key_step E S f q k d hn).trans ?_
    calc
      _ ≤ (n+1) * (n * (∑ s ∈ S, w s) + n^2 * (∑ s ∈ S, w s)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hfull hn.le) hchild) (by positivity)
      _ = n * ((n+1)^2 * ∑ s ∈ S, w s) := by ring

/-- A prefix in the key order for each row. Labels with the same key
are retained together, without requiring the key to be injective. -/
theorem key_energy {α β : Type} (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (w : α → ℝ) (q : α → ℕ) (k : β → ℕ)
    {b : ℕ} (hs : ∀ s ∈ S, q s < 2^b)
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    (∑ m ∈ E, ‖∑ s ∈ S with q s < k m, f m s‖^2) ≤
      ((b:ℝ)+1)^2 * ∑ s ∈ S, w s := by
  exact key_energy_range E S f w q k (l := 0) (b := b)
    (fun s hmem => ⟨Nat.zero_le _, by simpa using hs s hmem⟩) hw h

/-- Each further comparison costs a factor of (b+1)². The estimate remains
uniform on every subset of the original label set, with the original weights. -/
theorem key_energy_list {α β : Type} (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (w : α → ℝ) (cuts : List ((α → ℕ) × (β → ℕ)))
    {b : ℕ} (hs : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^b)
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s *
      (if cuts.all (fun c => decide (c.1 s < c.2 m)) then 1 else 0)‖^2) ≤
      ((b:ℝ)+1)^(2*cuts.length) * ∑ s ∈ T, w s := by
  induction cuts with
  | nil =>
    intro T hT
    simpa using h T hT
  | cons c cuts ih =>
    intro T hT
    let C := ((b:ℝ)+1)^(2*cuts.length)
    let g (m : β) (s : α) := f m s *
      (if cuts.all (fun a => decide (a.1 s < a.2 m)) then (1 : ℂ) else 0)
    have hprev := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    have hen : ∀ U ⊆ T, (∑ m ∈ E, ‖∑ s ∈ U, g m s‖^2) ≤ ∑ s ∈ U, C * w s := by
      intro U hU
      rw [← mul_sum]
      exact hprev U (hU.trans hT)
    have hC : 0 ≤ C := by unfold C; positivity
    have hc := key_energy E T g (fun s => C * w s) c.1 c.2 (b := b)
      (fun s hmem => hs c (List.mem_cons_self ..) s (hT hmem))
      (fun s hmem => mul_nonneg hC (hw s (hT hmem))) hen
    calc
      _ = ∑ m ∈ E, ‖∑ s ∈ T with c.1 s < c.2 m, g m s‖^2 := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_filter]
        congr 2
        refine sum_congr rfl fun s _ => ?_
        rw [List.all_cons]
        by_cases hcut : c.1 s < c.2 m
        · rw [decide_eq_true hcut, Bool.true_and]
          simp [g, hcut]
        · rw [decide_eq_false hcut, Bool.false_and]
          simp [hcut]
      _ ≤ ((b:ℝ)+1)^2 * ∑ s ∈ T, C * w s := hc
      _ = _ := by
        unfold C
        rw [← mul_sum, ← mul_assoc, ← pow_add, List.length_cons, Nat.mul_succ,
          add_comm 2]


end Goldbach19.Collision
