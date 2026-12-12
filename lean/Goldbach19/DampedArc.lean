import Goldbach19.ShortArcs

/-!
# Retaining the scale in the exponentially damped estimate

Parts of this argument adapt the proof of additive_dirichlet_arc_bound
in GrhGoldbachExceptionDensity.lean (CGandGameEngineLearner/goldbach-proofs
af7ca74c, Apache License 2.0, see Conjectures/LICENSE). We keep the factor
sqrt(q T X) before estimating the phase, and assume GRH only for primitive
characters.
-/

namespace Goldbach19

/-- Dirichlet GRH in the strip for all primitive characters, including
the primitive character of conductor one. -/
def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

end Goldbach19

namespace Goldbach19.Damped

open GoldbachDensity GoldbachDensityCircle ArithmeticFunction AddCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def phase (X b : ℝ) : ℂ :=
  ((X⁻¹ : ℝ) : ℂ) - 2*(Real.pi : ℂ)*(b : ℂ)*Complex.I

theorem phase_re (X b : ℝ) : (phase X b).re = X⁻¹ := by
  simp [phase, Complex.mul_re, Complex.mul_im]

theorem phase_bound {X : ℝ} (hx : 0 < X) (b : ℝ) :
    ‖phase X b‖ ≤ X⁻¹ + 8 * |b| := by
  have h : ‖phase X b‖ ≤ X⁻¹ + 2 * Real.pi * |b| := by
    apply (norm_sub_le _ _).trans_eq
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, abs_of_pos Real.pi_pos]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_lt_d2]) (abs_nonneg _)))

private theorem bad_bound {X : ℝ} (hX : 1 ≤ X) {q : ℕ} [NeZero q] (hqx : (q : ℝ) ≤ X) :
    badMass q X ≤ (20 / Real.log 2) * Real.sqrt X := by
  let P := X ^ (1/4 : ℝ)
  have hx : 0 < X := by linarith
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hP : 1 ≤ P := Real.one_le_rpow hX (by norm_num)
  have hlogq := Real.log_le_log hq hqx
  have H := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/4)
  have hlogX : Real.log X ≤ 4 * P := by simpa only [P, div_div_eq_mul_div, div_one, mul_comm] using H
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlex : Real.log X + 1 ≤ 5 * P := by linarith
  have he : P^2 = Real.sqrt X := by
    unfold P
    rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow]
    norm_num
  apply (badMass_bound q hX).trans
  apply (mul_le_mul (div_le_div_of_nonneg_right (hlogq.trans hlogX) hl₂.le) hlex
    (by linarith [Real.log_nonneg hX]) (by positivity)).trans_eq
  rw [← he]
  ring

private theorem factor {X : ℝ} (hx : 0 < X) {z : ℂ} (hz : 0 < ‖z‖) (q : ℕ) :
    Real.sqrt q * (‖z‖ ^ (-(1/2) : ℝ) * (X * ‖z‖)) =
      Real.sqrt ((q : ℝ) * (X * ‖z‖)) * Real.sqrt X := by
  rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg q),
    Real.sqrt_mul hx.le]
  have hs := Real.sqrt_pos.mpr hz
  field_simp
  rw [Real.sq_sqrt hz.le, Real.sq_sqrt hx.le]
  ring

/-- The rational approximation is uniform in the whole small phase
region, with the imaginary part retained in the Mellin scale. -/
theorem exponential_arc (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (q a : ℕ) (b : ℝ), 1 ≤ X → 0 < q →
      a.Coprime q → (q : ℝ) ≤ X → ‖phase X b‖ ≤ 1 →
      ‖positiveFrequencySeries (mangoldtWeight X)
          ((b + arcCenter (q,a) : ℝ) : AddCircle (1 : ℝ)) - majorProfile X q b‖ ≤
        C * Real.sqrt ((q : ℝ) * (X * ‖phase X b‖)) * Real.sqrt X *
          X ^ (1/144 : ℝ) := by
  obtain ⟨C,hC,hprimitive⟩ := primitive_smoothedTwist_bound
  let A := 20 / Real.log 2
  have hA : 0 < A := by unfold A; positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  refine ⟨2*A + C*300, by positivity, ?_⟩
  intro X q a b hX hq ha hqx hnorm
  have : NeZero q := ⟨hq.ne'⟩
  let z := phase X b
  let T := X * ‖z‖
  let U := ‖z‖ ^ (-(1/2) : ℝ) * T
  let L := Real.log ((q:ℝ)*(2+T)) + 2
  let V := X ^ (1/144 : ℝ)
  let W := Real.sqrt ((q : ℝ) * T) * Real.sqrt X
  have hx : 0 < X := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := by positivity
  have hV : 1 ≤ V := Real.one_le_rpow hX (by norm_num)
  have hz : z.re = X⁻¹ := phase_re X b
  have hzpos : 0 < z.re := hz ▸ inv_pos.mpr hx
  have hzp := hzpos.trans_le (Complex.re_le_norm z)
  have ht : ‖z‖ / z.re = T := by rw [hz,div_inv_eq_mul,mul_comm]
  have hT : 1 ≤ T := ht ▸ (one_le_div hzpos).mpr (Complex.re_le_norm z)
  have htx : T ≤ X := mul_le_of_le_one_right hx.le hnorm
  have hU : 0 ≤ U := mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (by linarith)
  have hL : 0 ≤ L := by
    have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith : 1≤2+T))
    unfold L; linarith
  have hlog : L ≤ 300 * V := by
    have hh : (q:ℝ)*(2+T) ≤ 3 * X^2 := by
      apply (mul_le_mul hqx (by linarith : 2+T ≤ 3*X) (by linarith) hx.le).trans_eq
      ring
    have hg := Real.log_le_log (by positivity : 0 < (q:ℝ)*(2+T)) hh
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity), Real.log_pow] at hg
    push_cast at hg
    have hp := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/144)
    change Real.log X ≤ V / (1/144) at hp
    unfold L
    linarith only [hg, hp, hV, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hw (n : ℕ) : ‖arcDampedWeight z n‖ = ‖mangoldtWeight X n‖ := norm_arcDampedWeight X b n
  have hprim (d : ℕ) [NeZero d] (hd : d ∣ q) (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) :
      ‖sequenceTwist χ (arcDampedWeight z) - (if χ=1 then z⁻¹ else 0)‖ ≤ C*U*L := by
    have heq : sequenceTwist χ (arcDampedWeight z) = smoothedTwist χ z := by
      simp only [sequenceTwist,smoothedTwist,arcDampedWeight,mul_assoc]
    rw [heq]
    have hdl : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hdq : (d:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hd
    have h := hprimitive d χ hp (hGRH d χ hp) z hzpos hnorm
    dsimp only at h
    rw [ht] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log (mul_pos hdl (by linarith : 0<2+T))
      (mul_le_mul_of_nonneg_right hdq (by linarith))) (le_refl 2)) (mul_nonneg hC.le hU)
  have hs := additive_from_primitive q (rationalAdditivePhase q a)
    (norm_rationalAdditivePhase q a) hX _ hw z⁻¹ (C*U*L) (by positivity) hprim
  rw [rationalAdditive_principal q a ha] at hs
  rw [local_mangoldt_sum,majorProfile,div_eq_mul_inv _ (((X⁻¹ : ℝ) : ℂ) - 2*(Real.pi : ℂ)*(b : ℂ)*Complex.I)]
  apply hs.trans
  have hφ : Real.sqrt q.totient ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
  have hφ1 : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have hmass := bad_bound hX hqx
  have hb0 : 0 ≤ badMass q X := tsum_nonneg fun n => by
    split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]
  have hW : 0 ≤ W := by unfold W; positivity
  have hf : Real.sqrt q * U = W := factor hx hzp q
  have ht' : Real.sqrt q * Real.sqrt X ≤ W := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hqp.le hT)
  have hsmall : (1 + Real.sqrt q.totient) * badMass q X ≤ 2 * A * (W * V) := by
    calc
      _ ≤ 2 * Real.sqrt q * (A * Real.sqrt X) :=
        mul_le_mul (by linarith) hmass hb0 (by positivity)
      _ = 2 * A * (Real.sqrt q * Real.sqrt X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht'.trans (le_mul_of_one_le_right hW hV)) (by positivity)
  have hbig : Real.sqrt q.totient * (C * U * L) ≤ C * 300 * (W * V) := by
    calc
      _ = C * (Real.sqrt q.totient * U) * L := by ring
      _ ≤ C * W * (300 * V) := mul_le_mul
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hφ hU).trans_eq hf) hC.le)
        hlog hL (by positivity)
      _ = _ := by ring
  change _ ≤ (2*A + C*300) * Real.sqrt ((q:ℝ)*T) * Real.sqrt X * V
  calc
    _ ≤ 2 * A * (W * V) + C * 300 * (W * V) := by linarith only [hsmall,hbig]
    _ = _ := by unfold W; ring

end Goldbach19.Damped
