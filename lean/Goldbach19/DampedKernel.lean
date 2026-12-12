import Goldbach19.DampedArc

/-! # The periodic geometric kernel and the pole term -/

namespace Goldbach19.Damped

open GoldbachDensity GoldbachDensityCircle AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def rate (X : ℝ) := Real.exp (-(X⁻¹))
noncomputable def geom (X : ℝ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (1 - (rate X : ℂ) * fourier 1 t)⁻¹

variable {X : ℝ}

theorem rate_pos (X : ℝ) : 0 < rate X := Real.exp_pos _

theorem rate_lt (hx : 0 < X) : rate X < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hx))

theorem rate_pow (X : ℝ) (n : ℕ) : rate X ^ n = Real.exp (-(n:ℝ)/X) := by
  rw [rate, ← Real.exp_nat_mul]
  congr 1
  ring

theorem rate_gap (hX : 1 ≤ X) : 1 ≤ 2 * X * (1 - rate X) := by
  have hx : 0 < X := by linarith
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp X⁻¹) (rate_pos X).le
  have ht : rate X * Real.exp X⁻¹ = 1 := by rw [rate, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [ht] at he
  have h := mul_le_mul_of_nonneg_right he hx.le
  have hi : X⁻¹ * X = 1 := inv_mul_cancel₀ hx.ne'
  have hr := rate_lt hx
  nlinarith only [h, congrArg (fun u => rate X * u) hi, mul_le_mul_of_nonneg_right hX
    (sub_nonneg.mpr hr.le)]

theorem geom_summable (hx : 0 < X) :
    Summable fun n : ℕ => ‖(rate X : ℂ) ^ n‖ := by
  simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rate_pos X)] using
    (summable_geometric_of_lt_one (rate_pos X).le (rate_lt hx))

private theorem geom_denom (_hx : 0 < X) (t : AddCircle (1 : ℝ)) :
    1 - rate X ≤ ‖1 - (rate X : ℂ) * fourier 1 t‖ := by
  simpa [abs_of_pos (rate_pos X)] using norm_sub_norm_le (1 : ℂ) ((rate X : ℂ) * fourier 1 t)

theorem geom_eq (hx : 0 < X) (t : AddCircle (1 : ℝ)) :
    positiveFrequencySeries (fun n => (rate X : ℂ) ^ n) t = geom X t := by
  have h : ‖(rate X : ℂ) * fourier 1 t‖ < 1 := by
    simpa [abs_of_pos (rate_pos X)] using rate_lt hx
  rw [geom, ← tsum_geometric_of_norm_lt_one h, positiveFrequencySeries]
  apply tsum_congr
  intro n
  rw [mul_pow]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

theorem geom_size (hX : 1 ≤ X) (t : AddCircle (1 : ℝ)) :
    ‖geom X t‖ ≤ 2 * X := by
  have hx : 0 < X := by linarith
  rw [geom, norm_inv, ← one_div]
  apply (one_div_le_one_div_of_le (sub_pos.mpr (rate_lt hx)) (geom_denom hx t)).trans
  exact (div_le_iff₀ (sub_pos.mpr (rate_lt hx))).mpr (rate_gap hX)

theorem geom_decay (hX : 1 ≤ X) {s : ℝ} (hs : |s| ≤ 1/2) :
    ‖geom X (s : AddCircle (1 : ℝ))‖ ≤ 4 * X / (1 + X * |s|) := by
  let t := (s : AddCircle (1 : ℝ))
  let u := fourier 1 t
  let D := ‖1 - (rate X : ℂ) * u‖
  have hx : 0 < X := by linarith
  have hg : 1 - rate X ≤ D := geom_denom hx t
  have hr := rate_lt hx
  have hd : 0 < D := (sub_pos.mpr hr).trans_le hg
  have he : ‖u - (rate X : ℂ) * u‖ = 1 - rate X := by
    rw [show u - (rate X : ℂ) * u = ((1 - rate X : ℝ) : ℂ) * u by push_cast; ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr)]
    simp [u]
  have htri := norm_sub_le_norm_sub_add_norm_sub u ((rate X : ℂ) * u) 1
  rw [he, norm_sub_rev ((rate X : ℂ) * u) (1 : ℂ)] at htri
  have hch : 4 * |s| ≤ ‖u - 1‖ := Goldbach19.ExtendedModel.chord hs
  have hdist : |s| ≤ D := by
    change ‖u - 1‖ ≤ 1 - rate X + D at htri
    linarith
  rw [geom, norm_inv]
  change D⁻¹ ≤ _
  rw [← one_div, div_le_div_iff₀ hd (by positivity)]
  nlinarith only [rate_gap hX, mul_le_mul_of_nonneg_left hdist hx.le,
    mul_le_mul_of_nonneg_left hg hx.le, mul_pos hx hd]

/-- On a small complex disc the first neglected exponential term
contributes a bounded error after inversion. -/
theorem pole_error {z : ℂ} (hz : 0 < ‖z‖) (hm : ‖z‖ ≤ 1/2) :
    ‖(Complex.exp z - 1)⁻¹ - z⁻¹‖ ≤ 2 := by
  let w := Complex.exp z - 1
  have ht : ‖w - z‖ ≤ ‖z‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le (by linarith)
  have he := norm_sub_norm_le z w
  rw [norm_sub_rev z w] at he
  have hw : ‖z‖ ≤ 2 * ‖w‖ := by nlinarith
  have hwp : 0 < ‖w‖ := by linarith
  have ei : w⁻¹ - z⁻¹ = (z-w)/(w*z) := by
    have hw0 := norm_pos_iff.mp hwp
    have hz0 := norm_pos_iff.mp hz
    field_simp
  change ‖w⁻¹ - z⁻¹‖ ≤ 2
  rw [ei, norm_div, norm_mul, norm_sub_rev z w, div_le_iff₀ (mul_pos hwp hz)]
  nlinarith only [ht, mul_le_mul_of_nonneg_right hw hz.le]

/-- The geometric series starting at frequency one. -/
theorem geom_phase (hx : 0 < X) (u : ℝ) :
    geom X (u : AddCircle (1 : ℝ)) - 1 = (Complex.exp (phase X u) - 1)⁻¹ := by
  let z := phase X u
  have hz : 0 < z.re := by unfold z; rw [phase_re]; positivity
  have hne : Complex.exp z ≠ 1 := by
    have h : 1 < ‖Complex.exp z‖ := by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.mpr hz
    exact fun he => by rw [he,norm_one] at h; exact lt_irrefl _ h
  have he : (rate X : ℂ) * fourier 1 (u : AddCircle (1 : ℝ)) = (Complex.exp z)⁻¹ := by
    rw [rate, Complex.ofReal_exp, fourier_coe_apply, ← Complex.exp_add, ← Complex.exp_neg]
    unfold z phase
    push_cast
    congr 1
    ring
  rw [geom, he]
  change (1 - (Complex.exp z)⁻¹)⁻¹ - 1 = (Complex.exp z - 1)⁻¹
  have h0 := Complex.exp_ne_zero z
  have h1 := sub_ne_zero.mpr hne
  rw [show (1 : ℂ) - (Complex.exp z)⁻¹ =
      (Complex.exp z - 1)/(Complex.exp z) by field_simp, inv_div]
  field_simp
  ring

end Goldbach19.Damped
