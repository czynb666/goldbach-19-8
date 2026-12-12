import Goldbach19.GoldbachTransfer

/-!
# Dyadic error of the truncated singular-series model

The Rankin tail estimate enters as a hypothesis. Its exponent 3/4 saves
3/8 at a square-root cutoff. After allowing 1/16 for the growth of the
singular series, this gives a pointwise exponent of 11/16.
-/

namespace Goldbach19

open GoldbachDensity Finset

/-- The integer cutoff used at scale `4 * X` has square at least `X`. -/
lemma scale_square (X : ℕ) : X ≤ (⌊Real.sqrt (4 * (X : ℝ))⌋₊) ^ 2 := by
  by_cases h : X = 0
  · simp [h]
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hs : 2 ≤ Real.sqrt (4 * (X : ℝ)) :=
    Real.le_sqrt_of_sq_le (by linarith only [hX])
  have hf := Nat.lt_floor_add_one (Real.sqrt (4 * (X : ℝ)))
  have hhalf : Real.sqrt (4 * (X : ℝ)) / 2 ≤ (⌊Real.sqrt (4 * (X : ℝ))⌋₊ : ℝ) := by
    linarith only [hs, hf]
  have hsq := pow_le_pow_left₀ (by positivity) hhalf 2
  rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
  exact_mod_cast (show (X : ℝ) ≤ (⌊Real.sqrt (4 * (X : ℝ))⌋₊ : ℝ) ^ 2 by
    linarith only [hsq])

private lemma model_error_pointwise {X P n : ℕ} {C : ℝ} (hC : 0 < C)
    (hX : 0 < X) (hP : 0 < P) (hXP : X ≤ P ^ 2) (hn : n ≤ 2 * X)
    (hT : |truncatedSingular n P| ≤ C * (n : ℝ) ^ (1 / 16 : ℝ))
    (hR : |singularSeries n - truncatedSingular n P| ≤
      C * (n : ℝ) ^ (1 / 16 : ℝ) / (P : ℝ) ^ (3 / 4 : ℝ)) :
    |((n : ℝ) - 1) * truncatedSingular n P - (n : ℝ) * singularSeries n| ≤
      6 * C * (X : ℝ) ^ (11 / 16 : ℝ) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X from hX)
  have hn' : (n : ℝ) ≤ 2 * X := by exact_mod_cast hn
  have hcut : (X : ℝ) ^ (3 / 8 : ℝ) ≤ (P : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ ((P : ℝ) ^ 2) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow hx.le (by exact_mod_cast hXP) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg P)]
        congr 1
        norm_num
  have htwo : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 16 : ℝ) ≤ 1)
  have hg : C * (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * C * (X : ℝ) ^ (1 / 16 : ℝ) := by
    calc
      _ ≤ C * (2 * (X : ℝ)) ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hn'
          (by norm_num)) hC.le
      _ ≤ C * (2 * (X : ℝ) ^ (1 / 16 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hx.le]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo
          (by positivity)) hC.le
      _ = _ := by ring
  have htr : |truncatedSingular n P| ≤ 2 * C * (X : ℝ) ^ (11 / 16 : ℝ) :=
    (hT.trans hg).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity))
  have htail : (n : ℝ) * |singularSeries n - truncatedSingular n P| ≤
      4 * C * (X : ℝ) ^ (11 / 16 : ℝ) := by
    refine (mul_le_mul hn' hR (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 2 * (X : ℝ) * (2 * C * (X : ℝ) ^ (1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 4 * C * (X : ℝ) ^ (11 / 16 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
        rw [mul_assoc (4 * C), ← Real.rpow_add hx,
          show (11 / 16 : ℝ) + 3 / 8 = 1 + 1 / 16 by norm_num, Real.rpow_add hx,
          Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcut (by positivity)
  calc
    _ = |(n : ℝ) * (singularSeries n - truncatedSingular n P) + truncatedSingular n P| := by
      rw [abs_sub_comm]
      congr 1
      ring
    _ ≤ |(n : ℝ) * (singularSeries n - truncatedSingular n P)| +
        |truncatedSingular n P| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      linarith only [htail, htr]

/-- The dyadic squared error is uniform in all cutoffs with `X ≤ P ^ 2`. -/
theorem model_error_of_tail
    (ht : ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → 0 < P →
      |truncatedSingular n P| ≤ C * (n : ℝ) ^ (1 / 16 : ℝ) ∧
      |singularSeries n - truncatedSingular n P| ≤
        C * (n : ℝ) ^ (1 / 16 : ℝ) / (P : ℝ) ^ (3 / 4 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X P : ℕ), 0 < X → X ≤ P ^ 2 →
      ∑ n ∈ Ioc X (2 * X),
        (((n : ℝ) - 1) * truncatedSingular n P - (n : ℝ) * singularSeries n) ^ 2 ≤
            K * (X : ℝ) ^ (19 / 8 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := ht
  refine ⟨(6 * C) ^ 2, by positivity, ?_⟩
  intro X P hX hXP
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hP : 0 < P := by
    apply Nat.pos_of_ne_zero
    intro he
    have hp := hX.trans_le hXP
    simp [he] at hp
  calc
    _ ≤ ∑ _n ∈ Ioc X (2 * X), (6 * C * (X : ℝ) ^ (11 / 16 : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnx, hn2⟩ := mem_Ioc.mp hn
      obtain ⟨hT, hR⟩ := hb n P (hX.trans hnx) hP
      have h := model_error_pointwise hC hX hP hXP hn2 hT hR
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
    _ = (X : ℝ) * (6 * C * (X : ℝ) ^ (11 / 16 : ℝ)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2 * X - X = X by omega]
    _ = _ := by
      rw [mul_pow (6 * C), ← Real.rpow_mul_natCast hx.le,
        show (19 / 8 : ℝ) = 1 + (11 / 16 : ℝ) * (↑(2 : ℕ) : ℝ) by norm_num,
        Real.rpow_add hx, Real.rpow_one]
      ring

end Goldbach19
