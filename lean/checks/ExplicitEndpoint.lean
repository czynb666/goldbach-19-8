import Goldbach19

/-!
# An independent statement check for the two Goldbach estimates

`Endpoint` is the exact type expected from the analytic proof. `Paper` uses
only the explicit strip hypothesis, a positive-modulus Ramanujan series and
the ordinary two-prime predicate. `endpoint_iff` compares the two types;
`exact_type` and `paper_bounds` check the actual proof at each interface.
-/

namespace ExplicitEndpoint

open ArithmeticFunction Finset Filter Goldbach19 GoldbachDensity GoldbachDensityTransfer
open scoped Classical Topology

def Bounds (ε : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
      |(∑ k ∈ Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
        (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε))

def Endpoint : Prop := DirichletGRH → ∀ {ε : ℝ}, 0 < ε → Bounds ε

noncomputable def term (n q : ℕ) : ℂ :=
  (((moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q)

noncomputable def S (n : ℕ) : ℝ := (∑' q : ℕ+, term n q).re

theorem positive_moduli {n : ℕ} (hn : 0 < n) :
    HasSum (fun q : ℕ+ => term n q) (singularSeries n : ℂ) := by
  rw [hasSum_pnat_iff (f := term n), show term n 0 = 0 by simp [term], add_zero]
  exact CombinedAudit.positive_phase hn

theorem series_eq {n : ℕ} (hn : 0 < n) : S n = singularSeries n := by
  rw [S, (positive_moduli hn).tsum_eq, Complex.ofReal_re]

/-- A second normalization check: prime cutoffs have the same limit as
denominator cutoffs, although their finite sums are generally different. -/
theorem euler_limit {n : ℕ} (hn : 0 < n) :
    Tendsto (fun P : ℕ => ∏ p ∈ (range (P + 1)).filter Nat.Prime,
      (1 + if p ∣ n then 1 / ((p : ℝ) - 1) else -1 / ((p : ℝ) - 1)^2))
      atTop (𝓝 (S n)) := by
  rw [series_eq hn]
  obtain ⟨C, _, he⟩ := truncated_singular_error (show (0 : ℝ) < 1 by norm_num)
  have h := truncatedSingular_tendsto hn
  have hz := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop
    (C * (n : ℝ) ^ (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using h.sub hz) (by simpa only [add_zero] using h.add hz) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with P hP
    exact sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp (he n P hn hP)).1)
  · filter_upwards [eventually_gt_atTop 0] with P hP
    exact sub_le_iff_le_add'.mp (abs_le.mp (he n P hn hP)).2

/-- Normalize by the p = 2 factor. The next limit identifies this number
without taking any previous convention for the twin-prime constant as input. -/
noncomputable def C₂ : ℝ := S 2 / 2

theorem C₂_pos : 0 < C₂ := by
  rw [C₂, series_eq (show 0 < 2 by decide)]
  linarith [singularSeries_lower (n := 2) (by decide) (by decide)]

private theorem two_mem {P : ℕ} (hP : 2 ≤ P) : 2 ∈ primesThrough P :=
  mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩

theorem twin_limit :
    Tendsto (fun P : ℕ => ∏ p ∈ (primesThrough P).filter (fun p => 2 < p),
      (1 - 1 / ((p : ℝ) - 1)^2)) atTop (𝓝 C₂) := by
  refine ((euler_limit (n := 2) (by decide)).div_const 2).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with P hP
  have hs : (primesThrough P).filter (fun p => 2 < p) = (primesThrough P).erase 2 := by
    ext p
    rw [mem_filter, mem_erase]
    by_cases hp : p ∈ primesThrough P
    · have := (mem_filter.mp hp).2.two_le
      simp only [hp, true_and, and_true]
      omega
    · simp [hp]
  change (∏ p ∈ primesThrough P, (1 + localTerm 2 p)) / 2 = _
  rw [← mul_prod_erase _ _ (two_mem hP), show 1 + localTerm 2 2 = 2 by norm_num [localTerm],
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine prod_congr hs.symm ?_
  intro p hp
  have hp2 := (mem_filter.mp hp).2
  have hd : ¬ p ∣ 2 := fun h => hp2.not_ge (Nat.le_of_dvd (by decide) h)
  rw [localTerm, ite_eq_right hd, neg_div, ← sub_eq_add_neg]

/-- For odd n the p = 2 factor vanishes. For even n the only changes
from the product for n = 2 occur at the odd primes dividing n. -/
theorem classical_series {n : ℕ} (hn : 0 < n) :
    S n = if Even n then 2 * C₂ * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
      (((p : ℝ) - 1) / (p - 2)) else 0 := by
  apply tendsto_nhds_unique (euler_limit hn)
  by_cases he : Even n
  · rw [ite_eq_left he, show 2 * C₂ = S 2 by unfold C₂; ring]
    refine ((euler_limit (n := 2) (by decide)).mul_const _).congr' ?_
    filter_upwards [eventually_ge_atTop n] with P hP
    have hs : n.primeFactors.filter (fun p => 2 < p) =
        (primesThrough P).filter (fun p => 2 < p ∧ p ∣ n) := by
      ext p
      simp only [primesThrough, mem_filter, mem_range, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hp, hd, _⟩, h2⟩
        exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hn hd).trans hP), hp⟩, h2, hd⟩
      · rintro ⟨⟨_, hp⟩, h2, hd⟩
        exact ⟨⟨hp, hd, hn.ne'⟩, h2⟩
    rw [hs, prod_filter (fun p => 2 < p ∧ p ∣ n), primesThrough, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro p hp
    rcases (mem_filter.mp hp).2.two_le.eq_or_lt with h | h
    · subst p
      norm_num [even_iff_two_dvd.mp he]
    have hnd : ¬ p ∣ 2 := fun hd => h.not_ge (Nat.le_of_dvd (by decide) hd)
    by_cases hd : p ∣ n
    · rw [ite_eq_right hnd, ite_eq_left (And.intro h hd), ite_eq_left hd]
      have h2 : (2 : ℝ) < p := by exact_mod_cast h
      have h20 : 0 < (p : ℝ) - 2 := by linarith
      have h10 : 0 < (p : ℝ) - 1 := by linarith
      field_simp
      ring
    · simp [hd, hnd]
  · rw [ite_eq_right he]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with P hP
    exact (prod_eq_zero (two_mem hP) (by norm_num [mt even_iff_two_dvd.mpr he])).symm

noncomputable def failures (X : ℝ) : Finset ℕ :=
  (Icc 4 ⌊X⌋₊).filter fun n => Even n ∧ ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + r = n

theorem failures_eq (X : ℝ) : failures X = exceptionSet ⌊X⌋₊ := by
  ext n
  simp only [failures, exceptionSet, exceptional, mem_filter, mem_Icc, Nat.even_iff,
    card_eq_zero, eq_empty_iff_forall_notMem, mem_range]
  constructor
  · rintro ⟨⟨hn, hX⟩, he, h⟩
    refine ⟨by omega, hn, he, ?_⟩
    rintro p ⟨hp, hp', hr⟩
    exact h ⟨p, n-p, hp', hr, by omega⟩
  · rintro ⟨hX, hn, he, h⟩
    refine ⟨⟨hn, by omega⟩, he, ?_⟩
    rintro ⟨p, r, hp, hr, heq⟩
    exact h p ⟨by omega, hp, by rwa [show n-p = r by omega]⟩

def PaperBounds (ε : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
      |(∑ k ∈ Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
        (n : ℝ) * S n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    ((failures X).card : ℝ) ≤ C * X ^ (3 / 8 + ε))

def Paper : Prop :=
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∀ {ε : ℝ}, 0 < ε → PaperBounds ε

theorem bounds_iff {ε : ℝ} (hε : 0 < ε) : Bounds ε ↔ PaperBounds ε := by
  unfold Bounds PaperBounds
  refine and_congr ?_ ?_
  · refine exists_congr fun C => and_congr_right fun _ => forall_congr' fun x => ?_
    have he : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * S n| ^ 2) =
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 := by
      exact sum_congr rfl fun n hn => by rw [series_eq (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)]
    rw [he]
  · refine exists_congr fun C => and_congr_right fun hC => ?_
    constructor
    · intro h X hX
      rw [failures_eq]
      apply (h ⌊X⌋₊ (Nat.le_floor (by simpa))).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.floor_le (by linarith : 0 ≤ X)) (by positivity)) hC.le
    · intro h X hX
      simpa only [failures_eq, Nat.floor_natCast] using h X (by exact_mod_cast hX)

theorem endpoint_iff : Endpoint ↔ Paper := by
  constructor
  · intro h hg ε hε
    exact (bounds_iff hε).mp (h hg hε)
  · intro h hg ε hε
    exact (bounds_iff hε).mpr (h hg hε)

/-- Check the proof at the exact function type, including both hypotheses. -/
theorem exact_type : Endpoint := by
  fail_if_success have _bad : ∀ {ε : ℝ}, 0 < ε → Bounds ε := @CombinedAudit.paper_bounds_of_grh
  fail_if_success have _bad : DirichletGRH → ∀ {ε : ℝ}, Bounds ε := @CombinedAudit.paper_bounds_of_grh
  exact @CombinedAudit.paper_bounds_of_grh

theorem verified : Paper := endpoint_iff.mp @CombinedAudit.paper_bounds_of_grh

theorem round_trip : Endpoint := endpoint_iff.mpr verified

/-- Each projection rejects the wrong exponent. These tests concern the
type of this proof, not the truth or falsity of a stronger estimate. -/
theorem exponent_control (hg : DirichletGRH) {ε : ℝ} (hε : 0 < ε) : Bounds ε := by
  obtain ⟨hm, he⟩ := CombinedAudit.paper_bounds_of_grh hg hε
  let M (a : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
      |(∑ k ∈ Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
        (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (a + ε)
  let E (b : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (b + ε)
  guard_hyp hm : M (19 / 8)
  guard_hyp he : E (3 / 8)
  fail_if_success guard_hyp hm : M (18 / 8)
  fail_if_success guard_hyp he : E (2 / 8)
  exact ⟨hm, he⟩

/-- Both estimates, with the positive-modulus series and the ordinary
prime-pair predicate written out. The constants may depend on ε. -/
theorem paper_bounds
    (hg : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * (∑' q : ℕ+,
            (((moebius (q : ℕ) : ℤ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) *
            ∑ a ∈ (range q).filter (fun a => a.Coprime q),
              Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / (q : ℕ))).re| ^ 2 ≤
        C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (((Icc 4 ⌊X⌋₊).filter fun n => Even n ∧
        ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + r = n).card : ℝ) ≤ C * X ^ (3 / 8 + ε)) :=
  verified hg hε

/-- Negative control: the old specialized result still expects a counting
argument. The same expression must pass at precisely that function type. -/
theorem five_control {ψ : ℝ → ℝ} (hg : DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) : Boxes.FiveCount ψ (ε/2) → Bounds ε := by
  have old := CombinedAudit.paper_bounds_of_grh_and_five hg hψ hm hreg hε
  fail_if_success have _bad : Bounds ε := old
  exact old

#print Bounds
#print Endpoint
#print term
#print S
#print failures
#print PaperBounds
#print Paper
#check positive_moduli
#check euler_limit
#check twin_limit
#check classical_series
#check endpoint_iff
#check CombinedAudit.paper_bounds_of_grh
#print verified
#print round_trip
#check paper_bounds
#check five_control
#print axioms positive_moduli
#print axioms euler_limit
#print axioms C₂_pos
#print axioms twin_limit
#print axioms classical_series
#print axioms failures_eq
#print axioms endpoint_iff
#print axioms CombinedAudit.paper_bounds_of_grh
#print axioms exact_type
#print axioms verified
#print axioms round_trip
#print axioms exponent_control
#print axioms paper_bounds
#print axioms five_control

end ExplicitEndpoint
