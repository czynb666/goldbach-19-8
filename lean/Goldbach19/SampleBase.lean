import Goldbach19.FinitePowers

/-! # Sampling bounds in the normalized finite scales -/

namespace Goldbach19.Sample

open EndpointPowers

variable {p : Params} {Q S N V P τ F M : ℝ}

/-- The fine-grid energy lower bound retains a factor of `2^227` after
paying for the sampling losses and replacing the block length by `Q^2`. -/
theorem sample_base (h : FiniteScales p Q S N (V^2/(4*τ)) P)
    (hF : 0 < F) (hm : 0 < M) (hslack : 2^320*F^2 ≤ τ) (hM : M ≤ Q^2) :
    2^227*N*S^2*Q^(-p.u) ≤ N^2*V^2*S^2/(32*1024*F^2*2^80*(Q^2)*M) := by
  have hq := zero_lt_one.trans h.base
  have hn : 0 < N := by rw [h.count]; positivity
  have ht : 0 < τ := lt_of_lt_of_le (by positivity) hslack
  have hmass : 4*τ * ((Q^2)^2*Q^(-p.u)) = N*V^2 := by
    rw [← h.mass, mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = N*S^2 * (4*(2^320*F^2) * (Q^2*M*Q^(-p.u))) := by
      rw [show (2:ℝ)^320 = 2^227 * 2^93 from pow_add _ 227 93]
      ring
    _ ≤ N*S^2 * (4*τ * (Q^2*Q^2*Q^(-p.u))) := by gcongr
    _ = N^2*V^2*S^2 := by rw [← sq (Q^2), hmass]; ring

/-- The normalized height controls the multiplicity for one denominator. -/
theorem sample_multiplicity (h : FiniteScales p Q S N (V^2/(4*τ)) P) :
    2*τ*Q^3/V^2 ≤ Q^(2*p.v) := by
  have hq := zero_lt_one.trans h.base
  have hl : 0 < V^2/(4*τ) := by rw [h.height]; positivity
  obtain ⟨hv, ht⟩ := (div_pos_iff.mp hl).resolve_right (fun hn => (sq_nonneg V).not_gt hn.1)
  have h3 : Q^3 = Q^(2*p.v) * (V^2/(4*τ)) := by
    rw [h.height, ← Real.rpow_add hq, show 2*p.v + (2+p.g) = 3 by
      rw [p.scales.2.1]; ring, Real.rpow_ofNat]
  apply (div_le_iff₀ hv).mpr
  calc
    _ ≤ 4*τ*Q^3 := mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)
    _ = Q^(2*p.v)*V^2 := by rw [h3, mul_left_comm, mul_div_cancel₀ _ ht.ne']

end Goldbach19.Sample
