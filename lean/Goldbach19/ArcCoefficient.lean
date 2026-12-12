import Mathlib

namespace Goldbach19.Collision

open AddCircle MeasureTheory Metric Finset

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Use the representative closest to zero so the chord bound also applies
to points on the arc approaching zero from the left. -/
lemma fourier_chord (m : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖fourier (m : ℤ) t - 1‖ ≤ 2 * Real.pi * m * ‖t‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  let y := x - round x
  have hz : ((round x : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round x, by simp [zsmul_eq_mul]⟩
  have hy : (y : AddCircle (1 : ℝ)) = ↑x := by
    rw [show y = x - round x from rfl, AddCircle.coe_sub, hz, sub_zero]
  have hnorm : ‖(x : AddCircle (1 : ℝ))‖ = |y| := UnitAddCircle.norm_eq
  rw [hnorm, ← hy, fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (m : ℤ) * y / (1 : ℝ) =
      Complex.I * ((2 * Real.pi * m * y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * m)]

/-- On a sufficiently short arc the Fourier coefficient retains at least
half of the mass of the arc. -/
theorem arc_lower {R : ℝ} {m : ℕ} (hr : 0 < R) (hr' : 2*R ≤ 1)
    (hm : (m:ℝ)*R ≤ 1/16) :
    R ≤ ‖fourierCoeff ((Metric.closedBall (0 : AddCircle (1:ℝ)) R).indicator (fun _ => (1:ℂ))) (-(m:ℤ))‖ := by
  let s := Metric.closedBall (0 : AddCircle (1 : ℝ)) R
  have hvol : volume.real s = 2 * R := by
    rw [Measure.real, AddCircle.volume_closedBall, min_eq_right hr', ENNReal.toReal_ofReal]
    positivity
  have hi : IntegrableOn (fourier (m : ℤ)) s volume :=
    (fourier _).continuous.continuousOn.integrableOn_compact isClosed_closedBall.isCompact
  have herr : ‖∫ t in s, fourier (m : ℤ) t - 1‖ ≤ 1 / 2 * volume.real s := by
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun t ht => ?_
    have ht' : ‖t‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right, s] using ht
    calc
      _ ≤ 2 * Real.pi * m * ‖t‖ := fourier_chord m t
      _ ≤ 2 * 4 * m * R := by gcongr; exact Real.pi_lt_four.le
      _ ≤ 1 / 2 := by linarith
  rw [integral_sub hi (integrable_const _), norm_sub_rev, hvol] at herr
  have hlower := (norm_sub_norm_le _ _).trans herr
  rw [setIntegral_const, hvol, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    at hlower
  rw [fourierCoeff, neg_neg, integral_haarAddCircle, inv_one, one_smul,
    ← Set.indicator_smul, integral_indicator measurableSet_closedBall]
  simp only [smul_eq_mul, mul_one]
  change R ≤ ‖∫ t in s, fourier (m : ℤ) t‖
  linarith

#print axioms arc_lower

end Goldbach19.Collision
