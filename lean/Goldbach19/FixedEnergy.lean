import Goldbach19.BilinearCount

/-! # A single energy budget for every subset of short frequencies

Keeping neighbours from the full set in the upper bound supplies an
additive cost on short frequencies. This is the input for prefix selection. -/

namespace Goldbach19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def phase (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (ρ a : ℕ → ℂ)
    (m s : ℕ) : ℂ :=
  ∑ i ∈ J, ρ i * a s * fourier (m:ℤ) (s • θ i)

noncomputable def charge (J S : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (Z B : ℝ)
    (s : ℕ) : ℝ :=
  32 * Z * B^2 * ∑ i ∈ J, (((J ×ˢ S).filter (fun q =>
      ‖s • θ i - q.2 • θ q.1‖ ≤ 1/(8*Z))).card:ℝ)

variable {Z B : ℝ} {J E S : Finset ℕ} {ρ a : ℕ → ℂ}

theorem phase_energy (θ : ℕ → AddCircle (1:ℝ)) (hz : 1 ≤ Z)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) (T : Finset ℕ) (ht : T ⊆ S) :
    (∑ m ∈ E, ‖∑ s ∈ T, phase J θ ρ a m s‖^2) ≤ ∑ s ∈ T, charge J S θ Z B s := by
  let x (p : ℕ × ℕ) := p.2 • θ p.1
  let w (p : ℕ × ℕ) := ρ p.1 * a p.2
  have hw : ∀ p ∈ J ×ˢ T, ‖w p‖ ≤ B := by
    intro p hp
    obtain ⟨hi,hs⟩ := mem_product.mp hp
    unfold w
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ _ hi)).trans (ha _ (ht hs))
  have h := large_sieve (J ×ˢ T) x w E hz hw hm
  simp only [sum_product_right] at h
  apply h.trans
  unfold charge
  rw [← mul_sum]
  have hz' := zero_lt_one.trans_le hz
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => sum_le_sum fun i _ => ?_)
    (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).1,ht (mem_product.mp hp).2⟩,hp'⟩

theorem charge_sum (J S : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (Z B : ℝ) :
    ∑ s ∈ S, charge J S θ Z B s =
    32 * B^2 * ((∑ i ∈ J, ∑ j ∈ J, ((relations S (θ i) (θ j) Z).card:ℝ)) * Z) := by
  rw [← relation_sum J S θ Z,sum_product_right]
  unfold charge
  rw [← mul_sum]
  ring

end Goldbach19.Collision
