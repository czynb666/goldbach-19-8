import Goldbach19.GridCount

/-! # Separation and simultaneous discrepancy comparisons on a finite block -/

namespace Goldbach19.ArcChoice

open ExtendedModel AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

private theorem multiples {j k : ℕ} (hj : j < 4*X) (hk : k < 4*X)
    (hne : j ≠ k) (z : ℤ) :
    (1 : ℝ) ≤ |(j:ℝ) - (k:ℝ) - (z:ℝ) * (4*(X:ℝ))| := by
  have hn : (j:ℤ) - (k:ℤ) - z * (4*(X:ℤ)) ≠ 0 := by
    have h0 : 0 ≤ 4*(X:ℤ) := by positivity
    rcases lt_trichotomy z 0 with h | h | h
    · have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) h0
      omega
    · rw [h,zero_mul]
      omega
    · have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ z by omega) h0
      omega
  have ha := abs_pos.mpr hn
  have hp : (1:ℤ) ≤ |(j:ℤ) - (k:ℤ) - z * (4*(X:ℤ))| := ha
  exact_mod_cast hp

theorem Block.separated (h : Block ψ X δ t J V P)
    {j k : ℕ} (hj : j ∈ J) (hk : k ∈ J) (hne : j ≠ k) :
    1 / (4*(X:ℝ)) ≤ dist (t + sample X j) (t + sample X k) := by
  have hj' := mem_range.mp (h.1 hj)
  have hk' := mem_range.mp (h.1 hk)
  have hx : 0 < X := by omega
  have h4 : 0 < 4*(X:ℝ) := by positivity
  rw [dist_eq_norm, add_sub_add_left_eq_sub, sample, sample,
    ← AddCircle.coe_sub, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  let z := round ((j:ℝ)/(4*X) - (k:ℝ)/(4*X))
  apply (div_le_iff₀ h4).mpr
  apply (multiples hj' hk' hne z).trans_eq
  rw [← abs_of_pos h4, ← abs_mul]
  congr 1
  dsimp only [z]
  simp only [abs_of_pos h4]
  field_simp

theorem Block.comparison (h : Block ψ X δ t J V P) {j : ℕ} (hj : j ∈ J)
    (i : ℕ × ℕ) (hi : i ∈ GoldbachDensityCircle.majorArcIndices (4*X)) :
    let x := t + sample X j
    V ≤ 2 * ‖discrepancy ψ X (fun _ => i) x‖ ∧
      ‖discrepancy ψ X (fun _ => i) x‖ < 3 * V := by
  let x := t + sample X j
  let M := localModel ψ X (fun _ => i) x
  let S := signal ψ X x
  obtain ⟨_,hd,⟨hv,hv'⟩,_⟩ := h.2.2.2 j hj
  have hm : 2*‖M‖ ≤ ‖S‖ := hd i hi
  change V ≤ ‖S‖ at hv
  change ‖S‖ < 2*V at hv'
  change V ≤ 2 * ‖S - M‖ ∧ ‖S - M‖ < 3*V
  constructor
  · linarith only [norm_sub_norm_le S M, hm, hv]
  · linarith only [norm_sub_le S M, hm, hv']

end Goldbach19.ArcChoice
