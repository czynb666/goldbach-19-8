import Goldbach19.HighMinor

/-! # Simultaneous control of the models at every reduced rational on the grids -/

namespace Goldbach19.ArcChoice

open GoldbachDensity GoldbachDensityCircle ExtendedModel AddCircle Finset MeasureTheory Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def signal (ψ : ℝ → ℝ) (X : ℕ) :=
  positiveFrequencySeries (primeWeights ψ X)

def dominant (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) : Prop :=
  ∀ j ∈ majorArcIndices (4 * X), 2 * ‖localModel ψ X (fun _ => j) t‖ ≤ ‖signal ψ X t‖

variable {ψ : ℝ → ℝ} {X : ℕ} {t : AddCircle (1:ℝ)}

theorem high_avoids_all (hx : 0 < X) (ht : t ∈ highMinor ψ X)
    (j : ℕ × ℕ) (hj : j ∈ majorArcIndices (4*X)) : ¬ Short X j t := by
  intro h
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hq : j.1 ≤ order X := by
    apply Nat.le_floor
    apply h.1.trans
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/3 ≤ 1/2)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  obtain ⟨hi, _, ha, hg⟩ := mem_majorArcIndices.mp hj
  exact ht.2 j (mem_majorArcIndices.mpr ⟨hi, hq, ha, hg⟩) h

theorem high_dominant (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t ∈ highMinor ψ X, dominant ψ X t := by
  obtain ⟨C,hC,hφ⟩ := totient_ratio_bound (by norm_num : (0:ℝ)<1/192)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/192)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hpow.eventually (eventually_ge_atTop (8*C*4^(1/192:ℝ))))
  refine ⟨max 1 N, ?_⟩
  intro X hX t ht j hj
  have hx : 0 < X := (le_max_left _ _).trans hX
  have hx' : 0 < (X:ℝ) := by positivity
  obtain ⟨hi, hq, _, _⟩ := mem_majorArcIndices.mp hj
  have hp : 8*C*4^(1/192:ℝ) ≤ (X:ℝ)^(1/192:ℝ) := hN X ((le_max_right _ _).trans hX)
  have hr : (j.1 : ℝ) / j.1.totient ≤ C * (4*(X:ℝ))^(1/192:ℝ) :=
    (hφ j.1 hi).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) (by norm_num)) hC.le)
  apply le_trans _ (show (X:ℝ) ^ (65/96:ℝ) ≤ ‖signal ψ X t‖ from ht.1.le)
  rw [localModel, norm_mul, norm_div, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le j.1)
    (Nat.cast_nonneg _)) (kernel_outside hψ hm hx (high_avoids_all hx ht j hj))
    (norm_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans
  calc
    _ = 8 * ((j.1:ℝ) / j.1.totient) * (X:ℝ)^(2/3:ℝ) := by ring
    _ ≤ 8 * (C * (4*(X:ℝ))^(1/192:ℝ)) * (X:ℝ)^(2/3:ℝ) := by gcongr
    _ = 8*C*4^(1/192:ℝ) * ((X:ℝ)^(1/192:ℝ) * (X:ℝ)^(2/3:ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx'.le]
      ring
    _ ≤ (X:ℝ)^(1/192:ℝ) * ((X:ℝ)^(1/192:ℝ) * (X:ℝ)^(2/3:ℝ)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add hx', ← Real.rpow_add hx']; norm_num

end Goldbach19.ArcChoice
