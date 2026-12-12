import Goldbach19.GoldbachTransfer

/-!
# Uniform denominator tails for the binary Goldbach singular series

Parts of the Euler bound below are adapted from
`Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean` in
CGandGameEngineLearner/goldbach-proofs, revision af7ca74cd72348f7786722e0e3f59ae2cc05890b
(Apache License 2.0, see `Conjectures/LICENSE`). The Rankin weight here is
`q^(3/4)`, and we compare two denominator cutoffs on a common finite set
before passing to the full series.
-/

namespace Goldbach19

open GoldbachDensity Finset Filter

/-- Enlarging the prime set leaves the sum with denominator cutoff `P` unchanged.
Every prime in a support divides its squarefree modulus. -/
private theorem enlarge_support (n : ℕ) {P M : ℕ} (hPM : P ≤ M) :
    truncatedSingular n P = ∑ s ∈ (primesThrough M).powerset,
      if modulusOf s ≤ P then localProduct n s else 0 := by
  have hsub : primesThrough P ⊆ primesThrough M :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ hPM))
  unfold truncatedSingular
  apply sum_subset (powerset_mono.mpr hsub)
  intro s hs hout
  refine ite_eq_right fun hq => hout (mem_powerset.mpr ?_)
  have hprime : ∀ p ∈ s, Nat.Prime p :=
    fun _ hp => (mem_filter.mp (mem_powerset.mp hs hp)).2
  have he : (modulusOf s).primeFactors = s := Nat.primeFactors_prod hprime
  intro p hp
  have hle : p ≤ modulusOf s := Nat.le_of_mem_primeFactors (by rwa [he])
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hq)), hprime p hp⟩

/-- Multiplicativity of the weight on a prime support gives a finite Euler product. -/
private theorem weighted_support_sum (n P : ℕ) (r : ℝ) :
    (∑ s ∈ (primesThrough P).powerset, (modulusOf s : ℝ) ^ r * |localProduct n s|) =
      ∏ p ∈ primesThrough P, (1 + (p : ℝ) ^ r * |localTerm n p|) := by
  rw [prod_one_add]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, Real.finsetProd_rpow s (fun p : ℕ => (p : ℝ))
    (fun p _ => Nat.cast_nonneg p), modulusOf, localProduct, Nat.cast_prod, abs_prod]

/-- At a prime dividing `n`, the weighted local term has absolute value at most two. -/
private theorem weighted_divisor {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| ≤ 3 := by
  have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  have hpow : (p : ℝ) ^ (3 / 4 : ℝ) ≤ p :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (p : ℝ))
      (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  rw [localTerm, ite_eq_left hd, abs_of_pos (one_div_pos.mpr hpos), mul_one_div]
  have hle := (div_le_iff₀ hpos).mpr (show (p : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (p - 1) by linarith)
  linarith

/-- At the other primes the weighted coefficients have a summable majorant. -/
private theorem weighted_nondivisor {n p : ℕ} (hp : p.Prime) (hd : ¬ p ∣ n) :
    (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| ≤ 4 * (p : ℝ) ^ (-(5 / 4) : ℝ) := by
  have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h₀ : 0 < (p : ℝ) := by linarith
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  have hpow : (p : ℝ) ^ (-(5 / 4) : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_sub h₀]
    norm_num
  rw [hpow, localTerm, ite_eq_right hd, abs_div, abs_neg, abs_one,
    abs_of_nonneg (sq_nonneg _), mul_one_div, mul_div_assoc']
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos h₀)).mpr
  have hs : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (by linarith : 0 ≤ 3 * (p : ℝ) - 2)]
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- Absorb the bounded factors at prime divisors into an arbitrarily small power
of `n`. Only the factors at primes below the fixed threshold cost a constant. -/
private theorem divisor_factors {ε : ℝ} (he : 0 < ε) {K n : ℕ}
    (hK : ∀ p : ℕ, K ≤ p → 3 ≤ (p : ℝ) ^ ε) (hn : 0 < n)
    (D : Finset ℕ) (hD : D ⊆ n.primeFactors) :
    (∏ _p ∈ D, (3 : ℝ)) ≤ 3 ^ K * (n : ℝ) ^ ε := by
  let L := D.filter (fun p => ¬ p < K)
  have hL : L ⊆ n.primeFactors := (filter_subset ..).trans hD
  have hprod : (∏ p ∈ L, p) ≤ n := Nat.le_of_dvd hn
    ((prod_dvd_prod_of_subset _ _ id hL).trans (Nat.prod_primeFactors_dvd n))
  rw [← prod_filter_mul_prod_filter_not D (fun p => p < K)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa using card_le_card (show D.filter (fun p => p < K) ⊆ range K from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  · calc
      _ ≤ ∏ p ∈ L, (p : ℝ) ^ ε :=
        prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => hK p (le_of_not_gt (mem_filter.mp hp).2)
      _ = ((∏ p ∈ L, p : ℕ) : ℝ) ^ ε := by
        rw [Nat.cast_prod, Real.finsetProd_rpow L (fun p : ℕ => (p : ℝ))
          (fun p _ => Nat.cast_nonneg p)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hprod) he.le

/-- Rankin's bound with exponent `3/4`, uniform in the cutoff. -/
private theorem rankin_sum {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ), 0 < n →
      (∑ s ∈ (primesThrough M).powerset,
        (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) ≤ C * (n : ℝ) ^ ε := by
  have htop := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htop.eventually_ge_atTop 3)
  let f := fun p : ℕ => 4 * (p : ℝ) ^ (-(5 / 4) : ℝ)
  have hf : Summable f :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 4
  let A := ∑' p, f p
  refine ⟨3 ^ K * Real.exp A, by positivity, ?_⟩
  intro n M hn
  let D := (primesThrough M).filter (fun p => p ∣ n)
  let U := (primesThrough M).filter (fun p => ¬ p ∣ n)
  have hD : D ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpm, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpm).2, hd, hn.ne'⟩
  let g := fun p : ℕ => 1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p|
  have hg (p : ℕ) : 0 ≤ g p := by
    unfold g
    positivity
  have hd : (∏ p ∈ D, g p) ≤ 3 ^ K * (n : ℝ) ^ ε := by
    refine le_trans ?_ (divisor_factors he hK hn D hD)
    apply prod_le_prod₀ (fun p _ => hg p)
    intro p hp
    obtain ⟨hpm, hdiv⟩ := mem_filter.mp hp
    exact weighted_divisor (mem_filter.mp hpm).2 hdiv
  have hu : (∏ p ∈ U, g p) ≤ Real.exp A := by
    calc
      _ ≤ ∏ p ∈ U, Real.exp (f p) := by
        apply prod_le_prod₀ (fun p _ => hg p)
        intro p hp
        obtain ⟨hpm, hdiv⟩ := mem_filter.mp hp
        refine (add_le_add le_rfl (weighted_nondivisor (mem_filter.mp hpm).2 hdiv)).trans ?_
        exact (add_comm (1 : ℝ) (f p)).le.trans (Real.add_one_le_exp (f p))
      _ ≤ _ := by
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        apply hf.sum_le_tsum U
        intro p _
        unfold f
        positivity
  rw [weighted_support_sum, ← prod_filter_mul_prod_filter_not (primesThrough M) (fun p => p ∣ n)]
  exact (mul_le_mul hd hu (prod_nonneg fun p _ => hg p) (by positivity)).trans_eq
    (mul_right_comm _ _ _)

/-- For a common upper cutoff, the difference is supported on moduli
strictly greater than `P`. -/
private theorem finite_tail (n : ℕ) {P M : ℕ} (hPM : P ≤ M) :
    (P : ℝ) ^ (3 / 4 : ℝ) * |truncatedSingular n M - truncatedSingular n P| ≤
      ∑ s ∈ (primesThrough M).powerset,
        (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s| := by
  rw [enlarge_support n hPM, truncatedSingular, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  by_cases h : modulusOf s ≤ P
  · rw [ite_eq_left h, ite_eq_left (h.trans hPM), sub_self, abs_zero, mul_zero]
    positivity
  rw [ite_eq_right h, sub_zero]
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (not_le.mp h).le) (by norm_num))
      (abs_nonneg _)
  · rw [abs_zero, mul_zero]
    positivity

/-- The finite sum and the tail of the full singular series have
uniform bounds with the same constant, for all positive `n` and `P`. -/
theorem rankin_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → 0 < P →
      |truncatedSingular n P| ≤ C * (n : ℝ) ^ (1 / 16 : ℝ) ∧
      |singularSeries n - truncatedSingular n P| ≤
        C * (n : ℝ) ^ (1 / 16 : ℝ) / (P : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := rankin_sum (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨C, hC, ?_⟩
  intro n P hn hP
  constructor
  · unfold truncatedSingular
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (hbound n P hn))
    apply sum_le_sum
    intro s hs
    split_ifs
    · have hpos : 1 ≤ modulusOf s := prod_pos fun p hp =>
        (mem_filter.mp (mem_powerset.mp hs hp)).2.pos
      exact le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hpos) (by norm_num))
    · rw [abs_zero]
      positivity
  · apply le_of_tendsto ((truncatedSingular_tendsto hn).sub_const (truncatedSingular n P)).abs
    filter_upwards [eventually_ge_atTop P] with M hM
    exact (le_div_iff₀' (by positivity : 0 < (P : ℝ) ^ (3 / 4 : ℝ))).mpr
      ((finite_tail n hM).trans (hbound n M hn))

end Goldbach19
