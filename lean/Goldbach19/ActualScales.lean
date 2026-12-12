import Goldbach19.FinitePowers
import Goldbach19.RichLift
import Goldbach19.TablePowerScales

/-! # Scales of the fixed graph over the original sample grid -/

namespace Goldbach19.Actual

open EndpointPowers RichLift

set_option maxRecDepth 16384

variable {p : Params} {Q S N H P B : ℝ}

/-- The folded estimate and the endpoint bounds use the same density,
including the factor four in the normalized squared height. -/
theorem folding_density {X : ℕ} {δ V : ℝ}
    (hs : FiniteScales p Q S N (V ^ 2 / (4 * (X : ℝ) ^ (δ / 4))) P)
    (hx : Q ^ 2 = 4 * (X : ℝ)) :
    Q ^ (-p.g) = 4 * (X : ℝ) ^ (δ / 4) * (4 * X) / V ^ 2 := by
  have hq := zero_lt_one.trans hs.base
  calc
    Q ^ (-p.g) = Q ^ (2 : ℝ) / Q ^ (2 + p.g) := by
      rw [← Real.rpow_sub hq, show (2 : ℝ) - (2 + p.g) = -p.g by ring]
    _ = _ := by
      rw [Real.rpow_two, hx, ← hs.height, div_div_eq_mul_div, mul_comm (4 * (X : ℝ))]

theorem grid_scales (hs : FiniteScales p Q S N H P) {Y : ℝ}
    (hy : Q ^ 2 = Y) (hb : B = Y / S) : Scales S B Y ∧ S ^ 5 ≤ Y := by
  have hs₁ := TablePower.S_lower p hs.base hs.gap hs.width
  have hs₀ : 0 < S := by linarith only [hs₁]
  have hb' : B = Q ^ 2 / S := by rw [hy, hb]
  have hs₂ := TablePower.mul_128_S_le_B p hs.base hs.gap hs.width hb'
  exact ⟨⟨by linarith only [hs₁], by linarith only [hs₀, hs₂],
    by rw [hb, mul_div_cancel₀ _ hs₀.ne']⟩,
    (TablePower.S_fifth_le_Q_sq p hs.base hs.width).trans_eq hy⟩

/-- The new density parameter returned by graph selection leaves the
original sample count, prime band and height unchanged. -/
theorem transfer {r : Params} (hs : FiniteScales p Q S N H P)
    (hu : r.u = p.u) (hw : r.w = p.w) (hd : r.d = p.d)
    (he : r.e₀ = r.u - r.σ) (hpi : r.π₀ = 0) (hxi : r.ξ = 0) :
    FiniteScales r Q S N H P := by
  refine ⟨hs.base, ?_, ?_, ?_, ?_, hs.upper, ?_, he, hpi, hxi⟩
  · simpa only [Params.a, hd] using hs.width
  · simpa only [Params.ν, hw, hu] using hs.count
  · simpa only [Params.g, hw] using hs.height
  · simpa only [hu] using hs.lower
  · simpa only [Params.gap, hu, hw] using hs.gap

#print axioms folding_density
#print axioms grid_scales
#print axioms transfer

end Goldbach19.Actual
