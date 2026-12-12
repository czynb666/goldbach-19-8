import Goldbach19.LiftGraphSpectrum

/-! # Total Fejer cost of the squared cell counts -/

namespace Goldbach19.LiftGraph

open Finset Sample

/-- The cell cap controls the fourth moment; only the zero frequency needs
the comparison of the bandwidth `B` with the grid size `K`. -/
theorem fejer_total {K S : ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {B Q P V : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hKS : K < S^6)
    (hB : 0 < B) (hQ : 0 < Q) (hP : 0 ≤ P) (hBK : B ≤ (K:ℝ))
    (hcap : ∀ y ∈ range K, n I g y ≤ 128 * (P*S/Q)) (hV : energy I g K = V) :
    (∑ s ∈ band S, specCost K (spanLen K S) (fun y => (n I g y)^2) s) ≤
      2^28 * (S:ℝ)^3 * V * ((P/Q)^2 + V / (B*S)) := by
  unfold energy at hV
  have hv : 0 ≤ V := (sum_nonneg fun _ _ => sq_nonneg _).trans_eq hV
  have h4 : (∑ y ∈ range K, ((n I g y)^2)^2) ≤ (128 * (P*S/Q))^2 * V := by
    rw [← hV, mul_sum]
    refine sum_le_sum fun y hy => ?_
    have hn : 0 ≤ n I g y := Nat.cast_nonneg _
    have hr : 0 ≤ 128 * (P*S/Q) := by positivity
    rw [pow_two ((n I g y)^2)]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hn hr).mpr (hcap y hy)) (sq_nonneg _)
  apply (specCost_band hK hS hKS (fun y => (n I g y)^2)).trans
  rw [hV]
  calc
    _ ≤ 256 * (S:ℝ) / K * (S * V^2 + 10 * (K:ℝ) * ((128 * (P*S/Q))^2 * V)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by positivity))) (by positivity)
    _ = (S:ℝ)^3 * V * (256 * 10 * 128^2 * (P/Q)^2 + 256 * (V / ((K:ℝ)*S))) := by
      field_simp
      ring
    _ ≤ (S:ℝ)^3 * V * (2^28 * (P/Q)^2 + 2^28 * (V / (B*S))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      · exact mul_le_mul (by norm_num) (div_le_div_of_nonneg_left hv (by positivity)
          (mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg _))) (by positivity) (by positivity)
    _ = _ := by ring

#print axioms fejer_total

end Goldbach19.LiftGraph
