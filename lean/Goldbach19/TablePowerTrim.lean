import Goldbach19.EndpointPowers

/-! # The fine-grid pruning and moment thresholds

`W` is a lower bound for the initial energy, `V` the retained energy.
These estimates only use the parameters known before computing the retained density.
-/

namespace Goldbach19.TablePower

open EndpointPowers

variable (p : Params) {Q S N W V L R : ℝ}

/-- The denominator multiplicity scale in the folding bound. -/
theorem multiplicity_power (hQ : 0 < Q) : Q * Q^(-p.g) = Q^(2*p.v) := by
  rw [show 2*p.v = 1 + -p.g by linarith only [p.scales.2.1], Real.rpow_add hQ,
    Real.rpow_one]

private theorem trim_scales (hQ : 1 ≤ Q) (hS : S = Q^p.a) :
    Q^(2*p.v) ≤ S * Q^(-p.u) ∧ 1 ≤ S * (Q^(-p.u))^3 := by
  have hq := zero_lt_one.trans_le hQ
  rw [hS, ← Real.rpow_add hq, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hQ
    have hs := (p.sample_tests (r := 1) (sub_le_self _ p.hu) le_rfl).2.2.2.2.2.1
    linarith only [hs, p.hu]
  · apply Real.one_le_rpow hQ
    push_cast
    linarith only [p.scales.2.2.1, p.budget, p.hw]

/-- The first deletion fits `Sample.trim` even without the factor 1/2 in L. -/
theorem trim_budget (hQ : 1 ≤ Q) (hS : S = Q^p.a) (hN : 0 < N)
    (hL : L ≤ Q^(2*p.v)) (hW : 2^227*N*S^2*Q^(-p.u) ≤ W) :
    0 < W ∧ 69*S*N*L ≤ W/4 := by
  have hq := zero_lt_one.trans_le hQ
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos hq _
  have hu := Real.rpow_pos_of_pos hq (-p.u)
  refine ⟨lt_of_lt_of_le (by positivity) hW, ?_⟩
  calc
    69*S*N*L ≤ 69*S*N*(S*Q^(-p.u)) :=
      mul_le_mul_of_nonneg_left (hL.trans (trim_scales p hQ hS).1) (by positivity)
    _ = 69 * (N*S^2*Q^(-p.u)) := by ring
    _ ≤ (2^227 / 4) * (N*S^2*Q^(-p.u)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2^227*N*S^2*Q^(-p.u))/4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hW (by norm_num)

/-- These are the two inputs for the diagonal losses in the incidence moment.
The cubic comparison uses `S * Q^(-3*u) ≥ 1` before taking the third power. -/
theorem retained_moments (hQ : 1 ≤ Q) (hS : S = Q^p.a) (hN : 0 < N)
    (hW : 2^227*N*S^2*Q^(-p.u) ≤ W) (hkeep : W/2 ≤ V) (hR : R ≤ 128*S) :
    0 < V ∧ 2*R*N ≤ V ∧ 2^27*S^5*N^3 ≤ V^3 := by
  have hq := zero_lt_one.trans_le hQ
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos hq _
  have hu := Real.rpow_pos_of_pos hq (-p.u)
  obtain ⟨hm, hc⟩ := trim_scales p hQ hS
  have h1 : 1 ≤ S * Q^(-p.u) := by
    have hv : 0 ≤ 2 * p.v := by unfold Params.v; linarith only [p.hw]
    exact (Real.one_le_rpow hQ hv).trans hm
  have hlow : 512 * (N*S^2*Q^(-p.u)) ≤ V := by
    calc
      _ ≤ (2^227/2)*(N*S^2*Q^(-p.u)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2^227*N*S^2*Q^(-p.u))/2 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right hW (by norm_num)).trans hkeep
  refine ⟨lt_of_lt_of_le (by positivity) hlow, ?_, ?_⟩
  · calc
      2*R*N ≤ 2*(128*S)*N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (by norm_num)) hN.le
      _ ≤ 512*S*N := by linarith only [mul_pos hs hN]
      _ ≤ 512*S*N*(S*Q^(-p.u)) := le_mul_of_one_le_right (by positivity) h1
      _ = 512*(N*S^2*Q^(-p.u)) := by ring
      _ ≤ _ := hlow
  · calc
      2^27*S^5*N^3 ≤ 2^27*S^5*N^3*(S*(Q^(-p.u))^3) :=
        le_mul_of_one_le_right (by positivity) hc
      _ = (512*(N*S^2*Q^(-p.u)))^3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow 3

end Goldbach19.TablePower
