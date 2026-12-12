import Goldbach19.HighMinor

/-! # A finite fourth-moment estimate from counts at comparable heights -/

namespace Goldbach19.Levels

open Finset

variable {ι : Type*} {f : ι → ℝ} {B : ℝ}

private theorem weak (hb : 0 ≤ B) (s : Finset ι)
    (h : ∀ t ⊆ s, ∀ V : ℝ, 0 < V → (∀ j ∈ t, V ≤ f j ∧ f j < 2 * V) →
      (t.card : ℝ) * V^4 ≤ B) :
    ∀ W : ℝ, 0 < W → (∀ j ∈ s, W ≤ f j) → (s.card : ℝ) * W^4 ≤ 2*B := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro W hW hs
    by_cases hne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_min_image f hne
      have hpos := hW.trans_le (hs _ hi)
      let t := s.filter fun j => f j < 2*f i
      let u := s.filter fun j => ¬ f j < 2*f i
      have hu : u ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨i,hi,by simp [hi,show f i < 2*f i by linarith]⟩
      have ht := h t (filter_subset _ _) (f i) hpos (fun j hj =>
        ⟨hm j (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩)
      have hu' := ih u hu (fun v hv => h v (hv.trans hu.1)) (2 * f i)
        (by positivity) (fun j hj => le_of_not_gt (mem_filter.mp hj).2)
      have hc : (t.card:ℝ) + u.card = s.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := s) (fun j => f j < 2*f i)
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le (hs i hi) 4)
        (Nat.cast_nonneg s.card)).trans
      rw [← hc]
      linarith only [ht,hu',hb]
    · simp [not_nonempty_iff_eq_empty.mp hne,hb]

theorem sum_fourth (hb : 0 ≤ B) (s : Finset ι) (hp : ∀ j ∈ s, 0 < f j)
    (h : ∀ t ⊆ s, ∀ V : ℝ, 0 < V → (∀ j ∈ t, V ≤ f j ∧ f j < 2 * V) →
      (t.card : ℝ) * V^4 ≤ B) :
    ∑ j ∈ s, (f j)^4 ≤ 2*B * (harmonic s.card : ℝ) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_min_image f hne
      have hit := erase_ssubset hi
      have hw := weak hb s h (f i) (hp _ hi) hm
      have hsum := ih _ hit (fun j hj => hp j (hit.1 hj)) (fun v hv => h v (hv.trans hit.1))
      have hc := card_erase_add_one hi
      have hval : (f i)^4 ≤ 2*B / ((s.erase i).card + 1 : ℝ) := by
        apply (le_div_iff₀ (by positivity)).mpr
        rw [mul_comm, ← Nat.cast_succ, Nat.succ_eq_add_one, hc]
        exact hw
      rw [← sum_erase_add s _ hi, ← hc, harmonic_succ]
      push_cast
      rw [mul_add, ← div_eq_mul_inv]
      exact add_le_add hsum hval
    · simp [not_nonempty_iff_eq_empty.mp hne]


/-- Partition comparable heights further by an auxiliary parameter.
Each removal doubles the lower endpoint for the remaining parameters. -/
theorem bands (hb : 0 ≤ B) (s : Finset ι) {g : ι → ℝ} {R v : ℝ}
    (hg : ∀ j ∈ s, 1 ≤ g j ∧ g j ≤ R) (hR : 1 ≤ R)
    (h : ∀ t ⊆ s, ∀ P : ℝ, 1 ≤ P → (∀ j ∈ t, P ≤ g j ∧ g j < 2 * P) →
      (t.card : ℝ) * v ≤ B) :
    (s.card : ℝ) * v ≤ B * (1 + Real.log R / Real.log 2) := by
  classical
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices ∀ P : ℝ, 1 ≤ P → P ≤ R → (∀ j ∈ s, P ≤ g j) →
      (s.card : ℝ) * v ≤ B * (1 + (Real.log R - Real.log P) / Real.log 2) by
    simpa using this 1 le_rfl hR (fun j hj => (hg j hj).1)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro P hp hpr hs
    have hp0 : 0 < P := by linarith
    have hn := sub_nonneg.mpr (Real.log_le_log hp0 hpr)
    have he : B ≤ B * (1 + (Real.log R - Real.log P) / Real.log 2) :=
      le_mul_of_one_le_right hb (le_add_of_nonneg_right (div_nonneg hn h2.le))
    by_cases hne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_min_image g hne
      have hi' := (hg i hi).1
      let t := s.filter fun j => g j < 2 * g i
      let u := s.filter fun j => ¬ g j < 2 * g i
      have ht := h t (filter_subset _ _) (g i) hi' (fun j hj =>
        ⟨hm j (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩)
      have hc : (t.card:ℝ) + u.card = s.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := s) (fun j => g j < 2*g i)
      rw [← hc,add_mul]
      by_cases hu' : u.Nonempty
      · have hu : u ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
          ⟨i,hi,by simp [hi,show g i < 2*g i by linarith]⟩
        have hlo (j : ι) (hj : j ∈ u) : 2 * P ≤ g j :=
          (mul_le_mul_of_nonneg_left (hs i hi) (by norm_num : (0:ℝ) ≤ 2)).trans
            (le_of_not_gt (mem_filter.mp hj).2)
        obtain ⟨k,hk⟩ := hu'
        have hiu := ih u hu (fun j hj => hg j (hu.1 hj)) (fun w hw => h w (hw.trans hu.1))
          (2*P) (by linarith) ((hlo k hk).trans (hg k (hu.1 hk)).2) hlo
        apply (add_le_add ht hiu).trans_eq
        rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp0.ne']
        field_simp
        ring
      · rw [not_nonempty_iff_eq_empty.mp hu', card_empty, Nat.cast_zero, zero_mul, add_zero]
        exact ht.trans he
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]
      exact hb.trans he

end Goldbach19.Levels
