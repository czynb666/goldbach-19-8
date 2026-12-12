import Goldbach19.PrimeEnergy
import Goldbach19.ArcChoice

/-! # Second moment of the model on the selected arcs -/

namespace Goldbach19.ArcChoice

open AddCircle MeasureTheory GoldbachDensityCircle GoldbachDensity Finset
open ExtendedModel ArithmeticFunction

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Q : ℕ}

private theorem kernel_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (c : AddCircle (1 : ℝ)) :
    (∫ t, ‖positiveFrequencySeries (weights ψ X) (t-c)‖ ^ 2 ∂haarAddCircle) ≤ 4 * (X : ℝ) := by
  let f := fun t => ‖positiveFrequencySeries (weights ψ X) (t-c)‖ ^ 2
  have he : (∫ t, f t ∂haarAddCircle) =
      ∫ t, ‖positiveFrequencySeries (weights ψ X) t‖ ^ 2 ∂haarAddCircle := by
    rw [← integral_add_right_eq_self (μ := haarAddCircle) f c]
    simp only [f, add_sub_cancel_right]
  change (∫ t, f t ∂haarAddCircle) ≤ _
  rw [he, series_energy (weights_flat hψ hx).summable, tsum_eq_sum (s := range (4*X))]
  · apply le_trans (b := ∑ _j ∈ range (4*X), (1 : ℝ) ^ 2)
    · exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (weight_norm hψ hm X j) 2
    · simp
  · intro j hj
    have hh : (4 : ℝ) * X ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
    simp [weights, hψ.zero _ ((one_le_div (by positivity : 0 < (4 : ℝ) * X)).mpr hh)]

private theorem single_label (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (j : ℕ × ℕ) :
    (∫ t, ‖localModel ψ X (fun _ => j) t‖ ^ 2 ∂haarAddCircle) ≤
      (1 / (j.1.totient : ℝ)) ^ 2 * (4 * (X : ℝ)) := by
  have h := kernel_energy hψ hm hx (arcCenter j : AddCircle (1 : ℝ))
  simp only [localModel, norm_mul, mul_pow, norm_div, Complex.norm_natCast]
  rw [integral_const_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (norm_moebius_le j.1) (Nat.cast_nonneg _)) _)
    h (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

/-- This bound permits all reduced labels and pays for each whole
translated polynomial. It needs no formula for the cell endpoints. -/
theorem selected_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hQ : 0 < Q) :
    (∫ t, ‖localModel ψ X (pick Q) t‖ ^ 2 ∂haarAddCircle) ≤
      4 * (X : ℝ) * ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) := by
  let F := fun j : ℕ × ℕ => localModel ψ X (fun _ => j)
  have hc (j) : Continuous (F j) :=
    continuous_const.mul ((series_continuous (weights_flat hψ hx).summable).comp
      (continuous_id.sub continuous_const))
  have hi (j) (_ : j ∈ majorArcIndices Q) :
      Integrable (fun t => ‖F j t‖ ^ 2) haarAddCircle :=
    ((hc j).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hsel,hp⟩ := pick_spec hQ
  have hmem := memLp_select _ (pick Q) (fun t => (hp t).1)
    (fun i _ => measurableSet_eq_fun hsel measurable_const) F hc
  have hle (t) : ‖F (pick Q t) t‖ ^ 2 ≤ ∑ i ∈ majorArcIndices Q, ‖F i t‖ ^ 2 :=
    single_le_sum (f := fun i => ‖F i t‖ ^ 2) (fun _ _ => sq_nonneg _) (hp t).1
  calc
    _ ≤ ∫ t, ∑ i ∈ majorArcIndices Q, ‖F i t‖ ^ 2 ∂haarAddCircle :=
      integral_mono hmem.norm.integrable_sq (integrable_finsetSum _ hi) hle
    _ ≤ ∑ i ∈ majorArcIndices Q, (1 / (i.1.totient : ℝ)) ^ 2 * (4 * (X : ℝ)) := by
      rw [integral_finsetSum _ hi]
      exact sum_le_sum fun j _ => single_label hψ hm hx j
    _ = _ := by
      rw [sum_arcIndices, mul_sum]
      apply sum_congr rfl
      intro q hq
      have hφ : 0 < (q.totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
      have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
        simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
      simp only [sum_const, nsmul_eq_mul, hcard]
      field_simp

/-- At the order used here there is at most a small power loss in
summation over the reduced centres. -/
theorem local_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
      ∀ X : ℕ, 4 ≤ X →
        (∫ t, ‖localModel ψ X (pick (order X)) t‖ ^ 2 ∂haarAddCircle) ≤
          C * (X : ℝ) ^ (1 + 1/48 : ℝ) := by
  obtain ⟨A,hA,hφ⟩ := totient_ratio_bound (by norm_num : (0 : ℝ) < 1/96)
  refine ⟨4 * A * 97, by positivity, ?_⟩
  intro ψ hψ hm X hX
  have hx : 0 < X := by omega
  have hx4 : 4 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := by positivity
  have h2 := order_ge_two hx
  have hq : 0 < order X := by omega
  have hle : (order X : ℝ) ≤ X :=
    (Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_iff.mpr ⟨hx'.le, by nlinarith⟩)
  have hh : ∑ q ∈ Icc 1 (order X), (q : ℝ)⁻¹ ≤ 97 * (X : ℝ) ^ (1/96 : ℝ) := by
    have h := harmonic_le_one_add_log (order X)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    have hl := Real.log_le_log (Nat.cast_pos.mpr hq) hle
    linarith only [h, hl, Real.log_le_rpow_div hx'.le (by norm_num : (0 : ℝ) < 1/96),
      Real.one_le_rpow (by linarith : 1 ≤ (X : ℝ)) (by norm_num : (0 : ℝ) ≤ 1/96)]
  apply (selected_energy hψ hm hx hq).trans
  let B := A * (X : ℝ) ^ (1/96 : ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hs : ∑ q ∈ Icc 1 (order X), (1 / (q.totient : ℝ)) ≤ B * (97 * (X : ℝ) ^ (1/96 : ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh hB.le)
    rw [mul_sum]
    apply sum_le_sum
    intro q h
    obtain ⟨h1, h2'⟩ := mem_Icc.mp h
    have hp : 0 < (q : ℝ) := by exact_mod_cast h1
    have hqx := (Nat.cast_le.mpr h2').trans hle
    have hr : (q : ℝ) / q.totient ≤ B := (hφ q h1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hp.le hqx (by norm_num)) hA.le)
    rw [← div_eq_mul_inv, le_div_iff₀ hp, one_div, mul_comm, ← div_eq_mul_inv]
    exact hr
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * (X : ℝ))).trans_eq
  unfold B
  rw [Real.rpow_add hx', Real.rpow_one, show (1/48 : ℝ) = 1/96 + 1/96 by norm_num,
    Real.rpow_add hx']
  ring

end Goldbach19.ArcChoice
