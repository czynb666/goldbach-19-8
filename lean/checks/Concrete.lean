import Goldbach19

/-!
An independent interface check using a fixed smooth weight, finite sums
and the ordinary definition of failure of a two-prime representation.
The counting premise is left explicit.
-/

namespace Concrete

open Goldbach19 Goldbach19.ExtendedModel Goldbach19.ArcChoice GoldbachDensityCircle
open ArithmeticFunction AddCircle Finset
open scoped Classical ContDiff

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def ψ (x : ℝ) : ℝ := Real.smoothTransition (2 - 2*x)

theorem flat : Cutoff ψ where
  one := fun _ _ h => Real.smoothTransition.one_of_one_le (by linarith)
  zero := fun _ h => Real.smoothTransition.zero_of_nonpos (by linarith)

theorem decreasing : Antitone ψ := by
  intro x y h
  apply Real.smoothTransition.monotone
  linarith

theorem smooth : ContDiff ℝ ∞ ψ := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

noncomputable def poly (f : ℕ → ℝ) (X : ℕ) (x : AddCircle (1:ℝ)) : ℂ :=
  ∑ n ∈ range (4*X), (f n : ℂ) * (ψ (n/(4*(X:ℝ))) : ℂ) * fourier (n:ℤ) x

noncomputable def S (X : ℕ) := poly (fun n => vonMangoldt n) X
noncomputable def T (X : ℕ) := poly (fun n => if n = 0 then 0 else 1) X

private theorem vanishes {X n : ℕ} (hx : 0 < X) (hn : n ∉ range (4*X)) :
    weights ψ X n = 0 := by
  have hh : (4:ℝ)*X ≤ n := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hn))
  simp [weights, flat.zero _ ((one_le_div (by positivity : 0 < (4:ℝ)*X)).mpr hh)]

theorem prime_sum {X : ℕ} (hx : 0 < X) (x : AddCircle (1:ℝ)) :
    signal ψ X x = S X x := by
  rw [signal, positiveFrequencySeries,tsum_eq_sum (s := range (4*X))
    (fun n hn => by simp [primeWeights,vanishes hx hn])]
  unfold S poly
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n = 0 <;> simp [primeWeights,weights,hn]

theorem main_term {X : ℕ} (hx : 0 < X) (q a : ℕ) (x : AddCircle (1:ℝ)) :
    localModel ψ X (fun _ => (q,a)) x =
      (((moebius q : ℤ) : ℂ) / (q.totient:ℂ)) *
        T X (x - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))) := by
  rw [localModel, positiveFrequencySeries,tsum_eq_sum (s := range (4*X))
    (fun n hn => by simp [vanishes hx hn])]
  unfold T poly
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n = 0 <;> simp [weights,hn,arcCenter]

noncomputable def constantTerm (n : ℕ) : ℝ :=
  (∑' q : ℕ, (((moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q)).re

theorem singular {n : ℕ} (hn : 0 < n) : constantTerm n = singularSeries n := by
  unfold constantTerm
  rw [(CombinedAudit.positive_phase hn).tsum_eq, Complex.ofReal_re]

noncomputable def exceptions (X : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun n => 4 ≤ n ∧ n % 2 = 0 ∧
    ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n

theorem two_primes (X : ℕ) : exceptions X = GoldbachDensityTransfer.exceptionSet X := by
  ext n
  simp only [exceptions,GoldbachDensityTransfer.exceptionSet,mem_filter,
    GoldbachDensityTransfer.exceptional,card_eq_zero,eq_empty_iff_forall_notMem,mem_range]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h p ⟨hp,hp',hr⟩
    exact h ⟨p,n-p,hp',hr,by omega⟩
  · rintro h ⟨p,r,hp,hr,he⟩
    exact h p ⟨by omega,hp,by rwa [show n-p=r by omega]⟩

/-- The only additional number-theoretic premise of the check below.
The points in all comparisons and all folded counts are the same. -/
def count (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → 0 < X →
    ∀ (t : AddCircle (1:ℝ)) (J : Finset ℕ) (V P : ℝ),
      J ⊆ range (4*X) → 0 < V → 1 ≤ P →
      (∀ j ∈ J, let x := t + (((j:ℝ)/(4*X) : ℝ) : AddCircle (1:ℝ))
        (X:ℝ)^(11/16 + δ/2) < ‖S X x‖ ∧
        (∀ (q a : ℕ), 0 < q → q ≤ 4*X → a < q → a.Coprime q →
          2 * ‖(((moebius q : ℤ) : ℂ) / (q.totient:ℂ)) *
            T X (x - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ)))‖ ≤ ‖S X x‖) ∧
        (V ≤ ‖S X x‖ ∧ ‖S X x‖ < 2*V) ∧
        P ≤ denominator X x ∧ denominator X x < 2*P) →
      Critical X δ t J V P →
        (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

theorem translate {δ : ℝ} (h : count δ) : CriticalCount ψ δ := by
  obtain ⟨K,hK,N,hN⟩ := h
  refine ⟨K,hK,max 1 N,?_⟩
  intro X hX t J V P hb hc
  have hx : 0 < X := by omega
  apply hN X (by omega) hx t J V P hb.1 hb.2.1 hb.2.2.1 _ hc
  intro j hj
  have he := hb.2.2.2 j hj
  dsimp only [sample] at he ⊢
  rw [prime_sum hx] at he
  refine ⟨he.1,?_,he.2.2⟩
  intro q a hq hq' ha hg
  rw [← main_term hx,← prime_sum hx]
  exact he.2.1 (q,a) (mem_majorArcIndices.mpr ⟨hq,hq',ha,hg⟩)

/-- The explicit finite count has exactly the original quantifiers. -/
theorem count_iff {δ : ℝ} : count δ ↔ CriticalCount ψ δ := by
  refine ⟨translate,?_⟩
  rintro ⟨K,hK,N,hN⟩
  refine ⟨K,hK,N,?_⟩
  intro X hX hx t J V P hJ hV hP h hc
  apply hN X hX t J V P _ hc
  refine ⟨hJ,hV,hP,?_⟩
  intro j hj
  have he := h j hj
  dsimp only [sample] at he ⊢
  rw [prime_sum hx]
  refine ⟨he.1,?_,he.2.2⟩
  rintro ⟨q,a⟩ hi
  obtain ⟨hq,hq',ha,hg⟩ := mem_majorArcIndices.mp hi
  rw [main_term hx,prime_sum hx]
  exact he.2.1 q a hq hq' ha hg

/-- The conjunction on real scales with a fixed smooth cutoff. -/
theorem check_bounds
    (hg : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    {ε : ℝ} (hε : 0 < ε) (hcount : count (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * constantTerm n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptions X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) := by
  obtain ⟨⟨A,hA,a⟩,⟨B,hB,b⟩⟩ := CombinedAudit.paper_bounds_of_grh_and_critical
    hg flat (decreasing.antitoneOn _) (smooth.of_le (by simp)).contDiffOn hε (translate hcount)
  refine ⟨⟨A,hA,?_⟩,⟨B,hB,?_⟩⟩
  · intro x hx
    refine le_trans (le_of_eq ?_) (a x hx)
    exact sum_congr rfl fun n hn => by
      rw [singular (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)]
  intro X hx
  rw [two_primes]
  exact b X hx

#print ψ
#print poly
#print S
#print T
#print constantTerm
#print exceptions
#print Goldbach19.ArcChoice.denominator
#print Goldbach19.ArcChoice.foldedSet
#print Goldbach19.ArcChoice.Critical
#print count
#check count_iff
#check check_bounds
#print axioms flat
#print axioms decreasing
#print axioms smooth
#print axioms prime_sum
#print axioms main_term
#print axioms singular
#print axioms two_primes
#print axioms translate
#print axioms count_iff
#print axioms check_bounds

end Concrete
