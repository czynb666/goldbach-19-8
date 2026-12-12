import Goldbach19.WeightDecay

/-! # Elementary bounds on the actual two trigonometric polynomials -/

namespace Goldbach19.ExtendedModel

open Finset AddCircle GoldbachDensityCircle ArithmeticFunction

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X : ℕ}

private theorem vanish (hψ : Cutoff ψ) (hX : 0 < X) {j : ℕ}
    (hj : j ∉ range (4 * X)) : weights ψ X j = 0 := by
  have hh : (4 : ℝ) * X ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
  simp [weights, hψ.zero _ ((one_le_div (by positivity : 0 < (4 : ℝ) * X)).mpr hh)]

theorem weight_norm (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (X j : ℕ) :
    ‖weights ψ X j‖ ≤ 1 := by
  let u := (j : ℝ) / (4 * X)
  have hp : 0 ≤ u := by unfold u; positivity
  have hu : ψ u ≤ 1 := (hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hp hp).trans_eq (hψ.one 0 le_rfl (by norm_num))
  have hl : 0 ≤ ψ u := by
    rcases le_total 1 u with h | h
    · exact (hψ.zero _ h).ge
    · exact (hψ.zero 1 le_rfl).ge.trans (hm hp (by norm_num : (1 : ℝ) ∈ Set.Ici 0) h)
  rw [weights]
  split
  · simp
  · change ‖(ψ u : ℂ)‖ ≤ 1
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]

theorem kernel_size (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hX : 0 < X)
    (t : AddCircle (1 : ℝ)) :
    ‖positiveFrequencySeries (weights ψ X) t‖ ≤ 4 * (X : ℝ) := by
  rw [positiveFrequencySeries, tsum_eq_sum (s := range (4*X))]
  · apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _j ∈ range (4*X), (1 : ℝ))
    · apply sum_le_sum
      intro j _
      simpa using weight_norm hψ hm X j
    · simp
  · intro j hj
    rw [vanish hψ hX hj, zero_mul]

/-- Parseval with the logarithmic weight loss made explicit. -/
theorem prime_energy_log (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hX : 0 < X) :
    (∫ t, ‖positiveFrequencySeries (primeWeights ψ X) t‖ ^ 2 ∂haarAddCircle) ≤
      4 * (X : ℝ) * Real.log (4 * (X : ℝ)) ^ 2 := by
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  rw [series_energy (primeWeights_summable hψ hX), tsum_eq_sum (s := range (4*X))]
  · calc
      _ ≤ ∑ _j ∈ range (4*X), Real.log (4 * (X : ℝ)) ^ 2 := by
        refine sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) ?_ _
        rw [primeWeights, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg vonMangoldt_nonneg]
        apply (mul_le_of_le_one_right vonMangoldt_nonneg (weight_norm hψ hm X j)).trans
        by_cases hz : j = 0
        · subst j
          simp only [ArithmeticFunction.map_zero]
          exact Real.log_nonneg (by linarith)
        have hjp : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        have hb : (j : ℝ) ≤ 4 * X := by exact_mod_cast (mem_range.mp hj).le
        apply (vonMangoldt_le_log (n := j)).trans
        exact Real.log_le_log hjp hb
      _ = _ := by simp
  · intro j hj
    simp [primeWeights, vanish hψ hX hj]

/-- Parseval at the actual cutoff. The factor 96 absorbs the
logarithm in each prime weight. -/
theorem prime_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hX : 0 < X) :
    (∫ t, ‖positiveFrequencySeries (primeWeights ψ X) t‖ ^ 2 ∂haarAddCircle) ≤
      40000 * (X : ℝ) ^ (1 + 1/48 : ℝ) := by
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := by positivity
  have hlog : Real.log (4*(X:ℝ)) ≤ 100 * (X:ℝ)^(1/96:ℝ) := by
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 96),
      Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 96)]
  apply (prime_energy_log hψ hm hX).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_nonneg (by linarith : 1 ≤ 4*(X:ℝ))) hlog 2) (by positivity :
      0 ≤ 4*(X:ℝ))).trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, Real.rpow_add hx, Real.rpow_one]
  norm_num
  ring

end Goldbach19.ExtendedModel
