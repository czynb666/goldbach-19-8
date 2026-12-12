import Goldbach19.WeightedPair

/-! # The weighted bilinear estimate with the diagonal retained -/

namespace Goldbach19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {X L d M : ℕ} {B V P δ H : ℝ} {J S : Finset ℕ} {ρ a : ℕ → ℂ}
  {t : AddCircle (1:ℝ)} {w : ℕ → ℕ → ℝ}

theorem weighted_group (b : ℕ → ℂ) (hx : 0 < X) (hv : 0 < V)
    (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ (M:ℝ)) (hl : 0 < L) (hu : (M:ℝ)/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ H)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hb : ∀ m ∈ Icc 1 M, ‖b m‖ ≤ B)
    (hS : ∀ s ∈ S, s < 2^d)
    (hw : ∀ m, AntitoneOn (w m) (S : Set ℕ) ∧
      (∀ s ∈ S, 0 ≤ w m s) ∧ (∀ s ∈ S, w m s ≤ 1)) :
    ‖weighted J S (Icc 1 M) (fun i => t + sample X i) ρ a b w‖^2 ≤
      524288*M*(B^2*((d:ℝ)+1))^2 * J.card * (H*L)^2 *
        (J.card*diagonal (H*L) M + 2*rowCost X δ V H M L) := by
  have hm (m : ℕ) (h : m ∈ Icc 1 M) : (m:ℝ) ≤ M := by
    exact_mod_cast (mem_Icc.mp h).2
  have hs' (s : ℕ) (h : s ∈ S) : 0 ≤ s ∧ s < 0 + 2^d :=
    ⟨Nat.zero_le _, by simpa using hS s h⟩
  have h := weighted_energy (fun i => t + sample X i) b hz hρ ha hm hs' hw
  rw [charge_sum] at h
  have hE : (∑ m ∈ Icc 1 M, ‖b m‖^2) ≤ (M:ℝ)*B^2 := by
    calc
      _ ≤ ∑ _m ∈ Icc 1 M, B^2 :=
        sum_le_sum fun m h' => pow_le_pow_left₀ (norm_nonneg _) (hb m h') 2
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have ht := all_relations hx hv hc hh hz hl hu hs
  apply h.trans
  apply (mul_le_mul hE (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 32*B^2)) (sq_nonneg ((d:ℝ)+1))) (by positivity) (by positivity)).trans_eq
  ring

end Goldbach19.Collision
