import Goldbach19.Bundle
import Goldbach19.ExactRectangle

/-! # Rectangular sums for complementary groups of dyadic factors -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Only products below the cutoff with two nonzero factors need to lie
in the rectangle. -/
private theorem sum_group_rectangle (Y : ℕ) (S E : Finset ℕ)
    (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (hw : ∀ n, Y ≤ n → w n = 0)
    (hs : ∀ k ∈ S, 0 < k) (he : ∀ m ∈ E, 0 < m)
    (hsub : ∀ k m, k*m < Y → f k ≠ 0 → g m ≠ 0 → k ∈ S ∧ m ∈ E) :
    (∑ n ∈ range Y, (((f*g) n:ℝ):ℂ) * w n) =
      ∑ m ∈ E, (g m:ℂ) * ∑ k ∈ S, (f k:ℂ) * w (k*m) := by
  let R := S ×ˢ E
  let P : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let F : ℕ × ℕ → ℂ := fun p => ((f p.1 * g p.2 : ℝ) : ℂ) * w (P p)
  calc
    _ = ∑ n ∈ range Y, ∑ p ∈ R with P p = n, F p := by
      refine sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      trans ∑ p ∈ n.divisorsAntidiagonal, F p
      · refine sum_congr rfl fun p hp => ?_
        have hpn : P p = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        simp only [F, hpn]
      symm
      apply sum_subset
      · intro p hp
        obtain ⟨hpR, hpn⟩ := mem_filter.mp hp
        obtain ⟨hk, hm⟩ := mem_product.mp hpR
        have hpos : 0 < P p := Nat.mul_pos (hs _ hk) (he _ hm)
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨hpn, hpn ▸ hpos.ne'⟩
      · intro p hp hmiss
        by_cases hf : f p.1 = 0
        · simp [F, hf]
        by_cases hg : g p.2 = 0
        · simp [F, hg]
        have hpn := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hR := hsub _ _ (hpn.trans_lt (mem_range.mp hn)) hf hg
        exact (hmiss (mem_filter.mpr ⟨mem_product.mpr hR, hpn⟩)).elim
    _ = ∑ p ∈ R with P p ∈ range Y, F p := sum_fiberwise_eq_sum_filter R (range Y) P F
    _ = ∑ p ∈ R, F p := by
      refine sum_subset (filter_subset _ _) fun p hp hmiss => ?_
      have hy : Y ≤ P p := le_of_not_gt fun h => hmiss (mem_filter.mpr ⟨hp, mem_range.mpr h⟩)
      simp [F, hw _ hy]
    _ = _ := by
      rw [sum_product_right]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [F, P, Complex.ofReal_mul]
      ac_rfl

variable {ψ : ℝ → ℝ} {X j : ℕ}

def groupShort (X : ℕ) (s : Shape (4*X) j) (A : Finset (Part j)) : Finset ℕ :=
  Icc (mass s A) (min (4*X) (2^80 * mass s A))

def groupEnd (X : ℕ) (s : Shape (4*X) j) (A : Finset (Part j)) : ℕ :=
  min (4*X / mass s A) (2^80 * mass s Aᶜ)

theorem group_rectangle (hψ : Cutoff ψ) (hx : 0 < X) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (s : Shape (4*X) j) (A : Finset (Part j)) (hj : j ∈ Icc 1 40) :
    evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s) =
      weighted J (groupShort X s A) (Icc 1 (groupEnd X s A)) (fun k => t + sample X k)
        (phaseAt ψ X t) (fun k => (side s A k:ℂ)) (fun m => (side s Aᶜ m:ℂ)) (smooth ψ X) := by
  have hmass (B : Finset (Part j)) : 0 < mass s B := prod_pos fun _ _ => by positivity
  have hs (k : ℕ) (hk : k ∈ groupShort X s A) : 0 < k :=
    (hmass A).trans_le (mem_Icc.mp hk).1
  have hz (n : ℕ) (h : 4*X ≤ n) : testWeight ψ X t J n = 0 := by
    have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast h
    simp [testWeight, weights, hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]
  have hsub (k m : ℕ) (hkm : k*m < 4*X) (hf : side s A k ≠ 0) (hg : side s Aᶜ m ≠ 0) :
      k ∈ groupShort X s A ∧ m ∈ Icc 1 (groupEnd X s A) := by
    obtain ⟨hk, hk'⟩ := side_support s A hj hf
    obtain ⟨hm, hm'⟩ := side_support s Aᶜ hj hg
    have hm0 := (hmass Aᶜ).trans_le hm
    have hkx := (Nat.le_mul_of_pos_right k hm0).trans hkm.le
    have hmx : m ≤ 4*X / mass s A := by
      rw [Nat.le_div_iff_mul_le (hmass A), Nat.mul_comm m]
      exact (Nat.mul_le_mul_right m hk).trans hkm.le
    exact ⟨mem_Icc.mpr ⟨hk, le_min hkx hk'⟩, mem_Icc.mpr ⟨hm0, le_min hmx hm'⟩⟩
  rw [evaluate, side_split s A]
  apply (sum_group_rectangle _ _ _ _ _ _ hz hs (fun _ h => (mem_Icc.mp h).1) hsub).trans
  unfold weighted
  refine sum_congr rfl fun m hm => ?_
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkm := (Nat.mul_pos (hs k hk) (mem_Icc.mp hm).1).ne'
  unfold testWeight phase
  rw [weights, ite_eq_right hkm, Nat.cast_mul, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hphase : fourier ((k*m:ℕ):ℤ) (t + sample X a) =
      fourier (m:ℤ) (k • (t + sample X a)) := by
    rw [fourier_apply, fourier_apply, Nat.mul_comm k m, natCast_zsmul, natCast_zsmul, mul_smul]
  rw [hphase]
  unfold phaseAt smooth
  ring


end Goldbach19.Boxes
