import Goldbach19.GridParseval
import Goldbach19.SelectPiece

/-! # Discrete Parseval on the common translate and the selected product -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}

private theorem restrict_grid (hx : 0 < X) (hJ : J ⊆ range (4*X)) (t : AddCircle (1:ℝ))
    (w : ℕ → ℂ) :
    (∑ i ∈ J, ‖∑ k ∈ range (4*X), w k * fourier (k:ℤ) (t + sample X i)‖^2) ≤
      4*(X:ℝ) * ∑ k ∈ range (4*X), ‖w k‖^2 := by
  apply (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => sq_nonneg _)).trans_eq
  simpa only [sample,Nat.cast_mul,Nat.cast_ofNat] using
    (parseval (show 0 < 4*X by positivity) w t)

theorem block_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : Block ψ X δ t J V P) :
    (J.card:ℝ) * V^2 ≤ (4*(X:ℝ))^2 * Real.log (4*(X:ℝ))^2 := by
  have hl (i : ℕ) (hi : i ∈ J) :
      V^2 ≤ ‖∑ k ∈ range (4*X), primeWeights ψ X k * fourier (k:ℤ) (t + sample X i)‖^2 := by
    have h : V ≤ ‖signal ψ X (t + sample X i)‖ := (hb.2.2.2 i hi).2.2.1.1
    rw [prime_poly hψ hx] at h
    exact pow_le_pow_left₀ hb.2.1.le h 2
  have hs := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul] at hs
  apply (hs.trans (restrict_grid hx hb.1 t _)).trans
  have ha := prime_energy_log hψ hm hx
  rw [series_energy (primeWeights_summable hψ hx)] at ha
  have hv (k : ℕ) (hk : k ∉ range (4*X)) : ‖primeWeights ψ X k‖^2 = 0 := by
    have hh : (4:ℝ)*X ≤ k := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hk))
    simp [primeWeights,weights,hψ.zero _ ((one_le_div (by positivity : 0 < (4:ℝ)*X)).mpr hh)]
  rw [tsum_eq_sum (s := range (4*X)) hv] at ha
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4*(X:ℝ))).trans_eq
  ring

theorem pairing_energy (hx : 0 < X) (hb : Block ψ X δ t J V P) (f : ℕ → ℝ) :
    ‖evaluate (4*X) (testWeight ψ X t J) f‖^2 ≤
      (J.card:ℝ) * (4*(X:ℝ) * ∑ k ∈ range (4*X), ‖(f k:ℂ)*weights ψ X k‖^2) := by
  let w := fun k => (f k:ℂ)*weights ψ X k
  let F := fun i => ∑ k ∈ range (4*X), w k * fourier (k:ℤ) (t + sample X i)
  have hu (i : ℕ) (hi : i ∈ J) : ‖direction (signal ψ X (t + sample X i))‖ = 1 :=
    direction_unit (norm_pos_iff.mp (hb.2.1.trans_le (hb.2.2.2 i hi).2.2.1.1))
  have ho : ‖evaluate (4*X) (testWeight ψ X t J) f‖ ≤ ∑ i ∈ J, 1 * ‖F i‖ := by
    rw [pairing]
    apply (norm_sum_le _ _).trans_eq
    exact sum_congr rfl fun i hi => by rw [norm_mul,hu i hi]
  apply (pow_le_pow_left₀ (norm_nonneg _) ho 2).trans
  apply (sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) fun i => ‖F i‖).trans
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (restrict_grid hx hb.1 t w) (Nat.cast_nonneg _)

end Goldbach19.Boxes
