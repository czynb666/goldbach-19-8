import Goldbach19.FixedEnergy
import Goldbach19.PrefixAbel
import Goldbach19.PrefixEnergy

/-! # Monotone weights on the short variable

The cutoff can vary arbitrarily with the long variable. It is applied only
after the signed sum over all observations. No twist selection is needed. -/

namespace Goldbach19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def weighted (J S E : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ))
    (ρ a b : ℕ → ℂ) (w : ℕ → ℕ → ℝ) : ℂ :=
  ∑ m ∈ E, b m * ∑ s ∈ S, (w m s:ℂ) * phase J θ ρ a m s

variable {X L l d : ℕ} {Z B V P δ H : ℝ} {J E S : Finset ℕ} {ρ a : ℕ → ℂ}
  {t : AddCircle (1:ℝ)} {w : ℕ → ℕ → ℝ}

/-- A logarithmic loss for keeping the cutoff directly on the product. -/
theorem weighted_energy (θ : ℕ → AddCircle (1:ℝ)) (b : ℕ → ℂ)
    (hz : 1 ≤ Z) (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) (hs : ∀ s ∈ S, l ≤ s ∧ s < l + 2^d)
    (hw : ∀ m, AntitoneOn (w m) (S : Set ℕ) ∧
      (∀ s ∈ S, 0 ≤ w m s) ∧ (∀ s ∈ S, w m s ≤ 1)) :
    ‖weighted J S E θ ρ a b w‖^2 ≤
      (∑ m ∈ E, ‖b m‖^2) * (((d:ℝ)+1)^2 * ∑ s ∈ S, charge J S θ Z B s) := by
  classical
  let f := phase J θ ρ a
  have hab (m : ℕ) := prefix_abel S (f m) (w m)
    (hw m).1 (hw m).2.1 (hw m).2.2
  choose k hk using hab
  have hp := zero_lt_one.trans_le hz
  have hE := prefix_energy E S f (charge J S θ Z B) k hs
    (fun _ _ => by unfold charge; positivity) (phase_energy θ hz hρ ha hm)
  let g (m : ℕ) := ∑ s ∈ S, (w m s:ℂ) * f m s
  unfold weighted
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq E (fun m => ‖b m‖) (fun m => ‖g m‖)).trans
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum (fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hk m) 2)).trans hE)
    (sum_nonneg fun _ _ => sq_nonneg _)

/-- A scale small enough to remove the diagonal by integrality. The
statement uses the long-variable energy itself and keeps the original V. -/
theorem weighted_sparse (b : ℕ → ℂ) (hx : 0 < X) (hv : 0 < V)
    (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hsmall : 16384*(H*L)^2 ≤ Z) (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ H)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) (hS : ∀ s ∈ S, l ≤ s ∧ s < l + 2^d)
    (hw : ∀ m, AntitoneOn (w m) (S : Set ℕ) ∧
      (∀ s ∈ S, 0 ≤ w m s) ∧ (∀ s ∈ S, w m s ≤ 1)) :
    ‖weighted J S E (fun i => t + sample X i) ρ a b w‖^2 ≤
      1048576 * (∑ m ∈ E, ‖b m‖^2) * (((d:ℝ)+1)*B)^2 *
        J.card * (H*L)^2 * rowCost X δ V H Z L := by
  have h := weighted_energy (fun i => t + sample X i) b hz hρ ha hm hS hw
  rw [charge_sum] at h
  have ht := all_relations hx hv hc hh hz hl hu hs
  rw [diagonal,ite_eq_left hsmall,mul_zero,zero_add] at ht
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 32*B^2)) (sq_nonneg ((d:ℝ)+1)))
    (show 0 ≤ ∑ m ∈ E, ‖b m‖^2 from sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
  ring

end Goldbach19.Collision
