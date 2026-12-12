import Goldbach19.ExponentialGrid
import Goldbach19.Cumulative
import Goldbach19.KernelPacking

/-! # A weighted estimate for the full additive grid on the circle -/

namespace Goldbach19.Additive

open AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def gridEnergy (Y : ℝ) (q : ℕ) [NeZero q] (z : AddCircle (1:ℝ)) : ℝ :=
  ∑ a ∈ range q, ‖residual Y q a z‖^2

theorem energy_continuous {Y : ℝ} (hY : 1 ≤ Y) (q : ℕ) [NeZero q] :
    Continuous (gridEnergy Y q) :=
  continuous_finsetSum _ fun a _ => (residual_continuous hY q a).norm.pow _

theorem weighted_grid (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Y : ℝ), 4 ≤ Y → (q:ℝ) ≤ Y →
      (∫ z, gridEnergy Y q z / (1 + Y*‖z‖) ∂haarAddCircle) ≤
        C * (q:ℝ) * Real.log (3*Y)^3 := by
  obtain ⟨A,hA,h⟩ := periodic_grid hg
  obtain ⟨B,hB,g⟩ := cumulative
  refine ⟨B*A, mul_pos hB hA, ?_⟩
  intro q hq Y hY hqY
  have hc := (energy_continuous (show 1 ≤ Y by linarith) q).comp (AddCircle.continuous_mk' 1)
  have hF := g Y (A * (q:ℝ) * Real.log (3*Y)^2)
    (fun u => gridEnergy Y q (u : AddCircle (1:ℝ))) hY (by positivity) hc
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun r hr hr' => h q Y r hY hqY hr hr')
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul, ← AddCircle.integral_preimage 1 (-(1/2)),
    show (-(1/2):ℝ) + 1 = 1/2 by norm_num,
    ← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  refine le_trans (le_of_eq ?_) (hF.trans_eq (by ring))
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  intro u hu
  dsimp only
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; exact abs_le.mpr hu)]

end Goldbach19.Additive
