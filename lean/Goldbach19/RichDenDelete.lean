import Goldbach19.RichDenVertex

/-! # Deleting unreduced and small endpoint pairs -/

namespace Goldbach19.RichDen

open Finset
open scoped Classical

variable {V : Type*} {X T : Finset V} {α : V → ℝ} {S A Y G L : ℝ} {q h : ℤ}

/-- A capacity for any subfamily, also usable with a reduced denominator. -/
def RowCap (X : Finset V) (α : V → ℝ) (A Y G : ℝ) : Prop :=
  ∀ T ⊆ X, ∀ q : ℤ, 0 < q → ∀ L : ℝ, 0 ≤ L → 2 * L < Y →
    (∀ y ∈ T, ∃ h : ℤ, W A (α y) q h ≤ L) → (T.card : ℝ) ≤ G * L

theorem rowCap_of_folded {p r : ℕ} {J : Finset ℕ} {X : Finset (ℕ × ℕ)}
    {angle : ℕ → ℝ} {lift : ℕ × ℕ → ℝ}
    (hY : 0 < Y) (hG : 0 ≤ G) (hA : Y * r ≤ A) (hr : 0 < r) (hpr : (p : ℝ) ≤ 2 * r)
    (hfold : Folded J angle Y G)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 1 / Y ≤ |angle i - angle j - round (angle i - angle j)|)
    (hsub : X ⊆ J ×ˢ J)
    (hl : ∀ x ∈ X, |angle x.1 - r * lift x - round (angle x.1 - r * lift x)| ≤
      1 / (2 * 1024 * Y))
    (ht : ∀ x ∈ X, |angle x.2 - p * lift x - round (angle x.2 - p * lift x)| ≤
      1 / (2 * 1024 * Y)) : RowCap X lift A Y G := by
  intro T hT q hq L hL hLY hw
  exact (card_vertices hY hG hA hr hpr hL hLY hfold hsep (hT.trans hsub)
    (fun x hx => hl x (hT hx)) (fun x hx => ht x (hT hx)) hq hw).trans
      (half_le_self (mul_nonneg hG hL))

noncomputable def largePrimes (S : ℝ) (q : ℤ) : Finset ℕ :=
  q.natAbs.primeFactors.filter fun p : ℕ => S ≤ (p : ℝ)

theorem card_largePrimes (hS : 1 ≤ S) (hq : 0 < q) (hqS : (q : ℝ) < S ^ 4) :
    (largePrimes S q).card ≤ 3 := by
  let R := largePrimes S q
  have hp : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  have hd : (∏ p ∈ R, p) ∣ q.natAbs :=
    (prod_dvd_prod_of_subset R q.natAbs.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  by_contra! h
  have h4 : 4 ≤ R.card := h
  apply hqS.not_ge
  calc
    S ^ 4 ≤ S ^ R.card := pow_le_pow_right₀ hS h4
    _ = ∏ _p ∈ R, S := (prod_const _).symm
    _ ≤ ∏ p ∈ R, (p : ℝ) := prod_le_prod₀ (fun _ _ => zero_le_one.trans hS)
      (fun _ h => (mem_filter.mp h).2)
    _ ≤ (q.natAbs : ℝ) := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd hp hd)
    _ = (q : ℝ) := by rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hq]

/-- The endpoint in question is the first one in the signed equation. The
opposite product supplies a prime that is large enough for deletion. -/
theorem large_factor {a b : ℕ} {U z j : ℤ} (hq : 0 < q) (hn : ¬ IsCoprime h q)
    (hprim : ∃ l m n : ℤ, l * q + m * h + n * z = 1)
    (he : U * h - (a : ℤ) * b * z = q * j)
    (ha : a.Prime) (hb : b.Prime) (hsa : S ≤ a) (hsb : S ≤ b) :
    ∃ p ∈ largePrimes S q, (p : ℤ) ∣ h := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (mt Int.isCoprime_iff_gcd_eq_one.mpr hn)
  have hph := hd.trans (Int.gcd_dvd_natAbs_left _ _)
  have hpq := hd.trans (Int.gcd_dvd_natAbs_right _ _)
  have hpz := PathArithmetic.unreduced_dvd hprim (Int.natCast_dvd.mpr hpq)
    (Int.natCast_dvd.mpr hph) he
  have hab : p ∣ a * b := by exact_mod_cast hpz
  refine ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp, hpq, (Int.natAbs_pos.mpr hq.ne').ne'⟩, ?_⟩, Int.natCast_dvd.mpr hph⟩
  rcases hp.dvd_mul.mp hab with hpa | hpb
  · rwa [(Nat.prime_dvd_prime_iff_eq hp ha).mp hpa]
  · rwa [(Nat.prime_dvd_prime_iff_eq hp hb).mp hpb]

private theorem divide_weight {p : ℤ} (hp : 0 < p) (hpq : p ∣ q) (hph : p ∣ h)
    {a : ℝ} (hw : W A a q h ≤ L) : W A a (q / p) (h / p) ≤ L / p := by
  rw [le_div_iff₀ (show 0 < (p : ℝ) by exact_mod_cast hp), ← W_mul _ _ _ _ hp,
    Int.ediv_mul_cancel hpq, Int.ediv_mul_cancel hph]
  exact hw

/-- Union over at most three large prime divisors, counting with `q/p` and
budget `L/p`. No condition on the other prime divisors of `q` is needed. -/
theorem card_unreduced (cap : RowCap X α A Y G) (hS : 1 ≤ S) (hG : 0 ≤ G)
    (hq : 0 < q) (hqS : (q : ℝ) < S ^ 4) (hL : 0 ≤ L) (hLY : 2 * L < Y)
    (hT : T ⊆ X)
    (hw : ∀ y ∈ T, ∃ h : ℤ, W A (α y) q h ≤ L ∧ ∃ p ∈ largePrimes S q, (p : ℤ) ∣ h) :
    (T.card : ℝ) ≤ 3 * G * L / S := by
  have hs := zero_lt_one.trans_le hS
  let R := largePrimes S q
  let U (p : ℕ) := T.filter fun y => ∃ u : ℤ, W A (α y) (q / p) u ≤ L / S
  have hsub : T ⊆ R.biUnion U := by
    intro y hy
    obtain ⟨h, hh, p, hp, hph⟩ := hw y hy
    obtain ⟨hpr, hps⟩ := mem_filter.mp hp
    obtain ⟨hp', hpq, _⟩ := Nat.mem_primeFactors.mp hpr
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp'.pos
    have hh' := divide_weight hp0 (Int.natCast_dvd.mpr hpq) hph hh
    rw [Int.cast_natCast] at hh'
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hy, h / (p : ℤ),
      hh'.trans (div_le_div_of_nonneg_left hL hs hps)⟩⟩
  have hb (p : ℕ) (hp : p ∈ R) : ((U p).card : ℝ) ≤ G * (L / S) := by
    obtain ⟨hp', hpq, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp'.pos
    have hq' : 0 < q / (p : ℤ) := by
      apply (mul_lt_mul_iff_left₀ hp0).mp
      rw [zero_mul, Int.ediv_mul_cancel (Int.natCast_dvd.mpr hpq)]
      exact hq
    exact cap _ ((filter_subset _ _).trans hT) _ hq' _ (by positivity)
      ((mul_le_mul_of_nonneg_left (div_le_self hL hS) (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hLY)
      (fun _ hy => (mem_filter.mp hy).2)
  calc
    (T.card : ℝ) ≤ ∑ p ∈ R, ((U p).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ R, G * (L / S) := sum_le_sum hb
    _ = (R.card : ℝ) * (G * (L / S)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * (G * (L / S)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_largePrimes hS hq hqS) (by positivity)
    _ = _ := by ring

#print axioms rowCap_of_folded
#print axioms large_factor
#print axioms card_unreduced

end Goldbach19.RichDen
