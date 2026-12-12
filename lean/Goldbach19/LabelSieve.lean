import Goldbach19.LabelPrefix
import Goldbach19.ReturnSum

/-! # A collision estimate with repetitions and several comparisons

Right labels may give the same integer frequency. Left labels may give the
same point, and neither the comparisons nor the smooth weight need to
separate those repetitions. -/

namespace Goldbach19.Collision

open AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {α β γ : Type} {Z A D : ℝ} {S : Finset α} {E : Finset β}

noncomputable def closePairs (S : Finset α) (x : α → AddCircle (1:ℝ)) (Z : ℝ) : ℝ :=
  ∑ s ∈ S, ((S.filter fun t => ‖x s - x t‖ ≤ 1/(8*Z)).card:ℝ)

noncomputable def labelledPhase (x : α → AddCircle (1:ℝ)) (a : α → ℂ) (f : β → ℕ)
    (m : β) (s : α) : ℂ := a s * fourier (f m:ℤ) (x s)

noncomputable def perLabel (S : Finset α) (x : α → AddCircle (1:ℝ)) (D Z A : ℝ)
    (s : α) : ℝ :=
  D * (32 * Z * A^2) * ((S.filter fun t => ‖x s - x t‖ ≤ 1/(8*Z)).card:ℝ)

theorem labelled_energy (x : α → AddCircle (1:ℝ)) (a : α → ℂ) (f : β → ℕ)
    (hz : 1 ≤ Z) (hd : 0 ≤ D)
    (hf : ∀ m ∈ E, (f m:ℝ) ≤ Z)
    (hD : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ A) (T : Finset α) (ht : T ⊆ S) :
    (∑ m ∈ E, ‖∑ s ∈ T, labelledPhase x a f m s‖^2) ≤
      ∑ s ∈ T, perLabel S x D Z A s := by
  have hM (n : ℕ) (hn : n ∈ E.image f) : (n:ℝ) ≤ Z := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact hf _ hm
  have h := large_sieve T x a (E.image f) hz (fun s h => ha s (ht h)) hM
  have hu := sum_repeated (fun n : ℕ => ‖∑ s ∈ T, a s * fourier (n:ℤ) (x s)‖^2)
    (fun _ hm => mem_image_of_mem f hm) hD (fun _ _ => sq_nonneg _)
  apply hu.trans
  apply (mul_le_mul_of_nonneg_left h hd).trans
  unfold perLabel
  rw [← mul_sum, ← mul_assoc]
  have hz' := zero_lt_one.trans_le hz
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card fun t ht' =>
    mem_filter.mpr ⟨ht (mem_filter.mp ht').1, (mem_filter.mp ht').2⟩

theorem label_sieve (x : α → AddCircle (1:ℝ)) (a : α → ℂ) (f : β → ℕ)
    (b : β → ℂ) (cuts : List ((α → ℕ) × (β → ℕ)))
    (q : α → ℕ) (v : β → ℕ → ℝ) {d : ℕ}
    (hz : 1 ≤ Z) (hd : 0 ≤ D)
    (hf : ∀ m ∈ E, (f m:ℝ) ≤ Z)
    (hD : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ A)
    (hs : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^d)
    (hq : ∀ s ∈ S, q s < 2^d)
    (hv : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1)) :
    ‖∑ m ∈ E, b m * ∑ s ∈ S, (v m (q s):ℂ) *
      screened (labelledPhase x a f) cuts m s‖^2 ≤
      (∑ m ∈ E, ‖b m‖^2) * (((d:ℝ)+1)^(2*(cuts.length+1)) *
        (D * (32 * Z * A^2) * closePairs S x Z)) := by
  have hz' := zero_lt_one.trans_le hz
  have he := screened_energy E S (labelledPhase x a f) (perLabel S x D Z A)
    cuts q v hs hq hv (fun _ _ => by unfold perLabel; positivity)
    (labelled_energy x a f hz hd hf hD ha)
  unfold perLabel at he
  rw [← mul_sum] at he
  let g (m : β) := ∑ s ∈ S, (v m (q s):ℂ) * screened (labelledPhase x a f) cuts m s
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq E (fun m => ‖b m‖) (fun m => ‖g m‖)).trans
  exact mul_le_mul_of_nonneg_left he (sum_nonneg fun _ _ => sq_nonneg _)

end Goldbach19.Collision
