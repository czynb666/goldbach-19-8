import Goldbach19.SignedBoxes
import Goldbach19.PieceSupport

/-! # A single product with a large pairing on the original observations -/

namespace Goldbach19.Boxes

open ArcChoice ExtendedModel AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def total : ℝ := 1 + ∑ j ∈ Icc 1 40, ‖scalar j‖

noncomputable def loss (Y : ℕ) : ℝ := total * (depth Y : ℝ)^80

theorem total_pos : 0 < total :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => norm_nonneg _)

theorem depth_ge (Y : ℕ) : 1 ≤ (depth Y:ℝ) := by
  exact_mod_cast Nat.succ_pos (Nat.log 2 Y)

set_option maxRecDepth 4096 in
theorem loss_pos (Y : ℕ) : 0 < loss Y := by
  unfold loss
  exact mul_pos total_pos (pow_pos (zero_lt_one.trans_le (depth_ge Y)) 80)

set_option maxRecDepth 4096 in
theorem select_piece {Y : ℕ} (hy : 16 ≤ Y) (w : ℕ → ℂ) {M : ℝ} (hm : 0 < M)
    (h : M ≤ ‖evaluate Y w (fun n => ArithmeticFunction.vonMangoldt n)‖) :
    ∃ j ∈ Icc 1 40, ∃ s : Shape Y j,
      M ≤ loss Y * ‖evaluate Y w (piece Y j s)‖ := by
  have ht := total_pos
  have hd : 0 < (depth Y:ℝ) := zero_lt_one.trans_le (depth_ge Y)
  by_contra! hf
  have hi (j : ℕ) (hj : j ∈ Icc 1 40) :
      ‖∑ s : Shape Y j, evaluate Y w (piece Y j s)‖ ≤ M/total := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have hh (s : Shape Y j) : ‖evaluate Y w (piece Y j s)‖ ≤ M / loss Y :=
      (le_div_iff₀' (loss_pos Y)).mpr (hf j hj s).le
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun s _ => hh s).trans
    rw [sum_const,nsmul_eq_mul,card_univ,shape_card Y h1,Nat.cast_pow]
    have hh' := pow_le_pow_right₀ (depth_ge Y) (show 2*j ≤ 80 by omega)
    apply (mul_le_mul_of_nonneg_right hh' (div_nonneg hm.le (loss_pos Y).le)).trans_eq
    unfold loss
    field_simp
  rw [signed_expansion hy] at h
  have hle : M ≤ (∑ j ∈ Icc 1 40, ‖scalar j‖) * (M/total) := by
    rw [sum_mul]
    apply (h.trans (norm_sum_le _ _)).trans
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hi j hj) (norm_nonneg _)
  rw [← mul_div_assoc,le_div_iff₀ ht] at hle
  unfold total at hle
  linarith

variable {ψ : ℝ → ℝ} {X : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}

def Large (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (V : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop :=
  (J.card:ℝ) * V ≤ loss (4*X) * ‖evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s)‖

theorem selected (hψ : Cutoff ψ) (hx : 4 ≤ X)
    (hb : Block ψ X δ t J V P) (hn : J.Nonempty) :
    ∃ j ∈ Icc 1 40, ∃ s : Shape (4*X) j, Large ψ X t J V j s ∧
      length s < 4*X ∧
      ∀ i : Fin j, ((2^(s.1 i).val : ℕ) : ℝ) ≤ (⌊Real.sqrt (4*X:ℕ)⌋₊:ℝ)^(1/16:ℝ) := by
  have hm : 0 < (J.card:ℝ) * V := mul_pos (Nat.cast_pos.mpr (card_pos.mpr hn)) hb.2.1
  obtain ⟨j,hj,s,hs⟩ := select_piece (show 16 ≤ 4*X by omega)
    _ hm (block_lower hψ (by omega) hb)
  have hz : evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s) ≠ 0 := by
    intro he
    rw [he,norm_zero,mul_zero] at hs
    exact hm.not_ge hs
  obtain ⟨n,hn',hnz⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hw : piece (4*X) j s n ≠ 0 := by
    intro he
    exact hnz (by simp [he])
  exact ⟨j,hj,s,hs,(piece_support (mem_Icc.mp hj).1 hw).1.trans_lt (mem_range.mp hn'),
    restricted_width hw⟩

end Goldbach19.Boxes
