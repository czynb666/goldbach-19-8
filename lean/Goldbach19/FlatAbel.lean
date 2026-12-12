import Mathlib

namespace Goldbach19.Boxes

open AddCircle Finset

/-- A monotone weight attains its minimum at an endpoint. Removing that
endpoint leaves a subinterval with one fewer term. -/
private theorem min_endpoint {w : ℕ → ℝ} (hw : Monotone w ∨ Antitone w)
    {l r n : ℕ} (hn : l + n.succ = r) :
    ∃ m l' r' : ℕ, m ∈ Ico l r ∧ l ≤ l' ∧ r' ≤ r ∧ l' + n = r' ∧
      (∀ k ∈ Ico l' r', w m ≤ w k) ∧
      ∀ k ∈ Ico l r, k ∉ Ico l' r' → k = m := by
  simp only [mem_Ico]
  rcases hw with hw | hw
  · refine ⟨l, l + 1, r, ⟨le_rfl, by omega⟩, by omega, le_rfl, by omega, ?_, ?_⟩
    · intro k hk
      exact hw (by omega)
    · intro k hk hk'
      omega
  · refine ⟨r - 1, l, r - 1, by omega, le_rfl, by omega, by omega, ?_, ?_⟩
    · intro k hk
      exact hw (by omega)
    · intro k hk hk'
      omega

/-- Abel summation with either direction of monotonicity. The induction
subtracts the minimum weight from every term before removing its endpoint. -/
private theorem abel_interval {L R : ℕ} (hLR : L ≤ R) (z : ℕ → ℂ) (w : ℕ → ℝ) {B D : ℝ}
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hw : Monotone w ∨ Antitone w)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k ∈ Ico L R, w k ≤ B)
    (hp : ∀ l r : ℕ, L ≤ l → l ≤ r → r ≤ R → ‖∑ k ∈ Ico l r, z k‖ ≤ D) :
    ‖∑ k ∈ Ico L R, (w k : ℂ) * z k‖ ≤ B * D := by
  have aux (n l r : ℕ) (hl : L ≤ l) (hr : r ≤ R) (hn : l + n = r)
      (c : ℝ) (hcB : c ≤ B) (hc : ∀ k ∈ Ico l r, c ≤ w k) :
      ‖∑ k ∈ Ico l r, ((w k - c : ℝ) : ℂ) * z k‖ ≤ (B - c) * D := by
    induction n generalizing l r c with
    | zero =>
      rw [Ico_eq_empty_of_le (show r ≤ l by omega), sum_empty, norm_zero]
      exact mul_nonneg (sub_nonneg.mpr hcB) hd
    | succ n ih =>
      have hlr : l < r := by omega
      obtain ⟨m, l', r', hm, hl', hr', hlen, hmin, hdrop⟩ := min_endpoint hw hn
      have hcm := sub_nonneg.mpr (hc m hm)
      have hmB := hw1 m (Ico_subset_Ico hl hr hm)
      have hrest := ih l' r' (hl.trans hl') (hr'.trans hr) hlen (w m) hmB hmin
      have heq : (∑ k ∈ Ico l r, ((w k - c : ℝ) : ℂ) * z k) =
          ((w m - c : ℝ) : ℂ) * (∑ k ∈ Ico l r, z k) +
          ∑ k ∈ Ico l' r', ((w k - w m : ℝ) : ℂ) * z k := by
        rw [mul_sum, sum_subset (Ico_subset_Ico hl' hr') (f := fun k =>
          ((w k - w m : ℝ) : ℂ) * z k) (by
            intro k hk hk'
            simp [hdrop k hk hk']), ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [← add_mul, ← Complex.ofReal_add]
        ring_nf
      rw [heq]
      refine (norm_add_le _ _).trans ((add_le_add ?_ hrest).trans
        (show (w m - c) * D + (B - w m) * D ≤ (B - c) * D by linarith))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcm]
      exact mul_le_mul_of_nonneg_left (hp l r hl hlr.le hr) hcm
  simpa using aux (R - L) L R le_rfl le_rfl (Nat.add_sub_of_le hLR) 0 hb (fun k _ => hw0 k)

/-- Successive Abel summation for an increasing factor and a decreasing cutoff. -/
theorem flat_abel {W : ℕ} (hw : 0 < W) (z : ℕ → ℂ) (a b : ℕ → ℝ) {B D : ℝ}
    (hb : 0 ≤ B) (hd : 0 ≤ D) (ha : Antitone a) (hh : Monotone b)
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1)
    (hb0 : ∀ k, 0 ≤ b k) (hb1 : ∀ k ∈ Ico W (2*W), b k ≤ B)
    (hp : ∀ l r : ℕ, W ≤ l → l ≤ r → r ≤ 2*W → ‖∑ k ∈ Ico l r, z k‖ ≤ D) :
    ‖∑ k ∈ Ico W (2*W), (b k:ℂ)*(a k:ℂ)*z k‖ ≤ B*D := by
  simp only [mul_assoc]
  refine abel_interval (show W ≤ 2 * W by omega) (fun k => (a k : ℂ) * z k) b
    hb hd (.inl hh) hb0 hb1 ?_
  intro l r hl hlr hr
  simpa only [one_mul] using abel_interval hlr z a zero_le_one hd
    (.inr ha) ha0 (fun k _ => ha1 k)
    (fun i j hi hij hj => hp i j (hl.trans hi) hij (hj.trans hr))


end Goldbach19.Boxes
