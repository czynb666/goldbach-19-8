import Goldbach19.DyadicBoxes
import Goldbach19.GridGeometry

/-! # The same signed pairing for all dyadic pieces -/

namespace Goldbach19.Boxes

open ArithmeticFunction GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

/-- Phase chosen from the prime sum once, before expanding any product. -/
noncomputable def direction (z : ℂ) : ℂ := conj z / (‖z‖:ℂ)

theorem direction_mul (z : ℂ) : direction z * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  have hh : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [direction,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,div_eq_iff hh,sq]

theorem direction_unit {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

noncomputable def testWeight (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (n : ℕ) : ℂ :=
  weights ψ X n * ∑ j ∈ J, direction (signal ψ X (t + sample X j)) *
    fourier (n:ℤ) (t + sample X j)

noncomputable def evaluate (Y : ℕ) (w : ℕ → ℂ) (f : ℕ → ℝ) : ℂ :=
  ∑ n ∈ range Y, (f n:ℂ) * w n

theorem pairing (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (f : ℕ → ℝ) :
    evaluate (4*X) (testWeight ψ X t J) f =
      ∑ j ∈ J, direction (signal ψ X (t + sample X j)) *
        ∑ n ∈ range (4*X), (f n:ℂ) * weights ψ X n * fourier (n:ℤ) (t + sample X j) := by
  simp only [evaluate,testWeight,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem prime_poly (hψ : Cutoff ψ) (hx : 0 < X) (x : AddCircle (1:ℝ)) :
    signal ψ X x = ∑ n ∈ range (4*X), (vonMangoldt n:ℂ) * weights ψ X n * fourier (n:ℤ) x := by
  rw [signal,positiveFrequencySeries,tsum_eq_sum (s := range (4*X))]
  · rfl
  intro n hn
  have hh : (4:ℝ)*X ≤ n := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hn))
  simp [primeWeights,weights,hψ.zero _ ((one_le_div (by positivity : 0 < (4:ℝ)*X)).mpr hh)]

theorem prime_pairing (hψ : Cutoff ψ) (hx : 0 < X) (t : AddCircle (1:ℝ)) (J : Finset ℕ) :
    evaluate (4*X) (testWeight ψ X t J) (fun n => vonMangoldt n) =
      ((∑ j ∈ J, ‖signal ψ X (t + sample X j)‖ : ℝ) : ℂ) := by
  rw [pairing, Complex.ofReal_sum]
  exact sum_congr rfl fun j _ => by rw [← prime_poly hψ hx,direction_mul]

theorem block_lower (hψ : Cutoff ψ) (hx : 0 < X) (hb : Block ψ X δ t J V P) :
    (J.card:ℝ) * V ≤ ‖evaluate (4*X) (testWeight ψ X t J) (fun n => vonMangoldt n)‖ := by
  rw [prime_pairing hψ hx,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := J) (f := fun _ => V) fun j hj => (hb.2.2.2 j hj).2.2.1.1)

theorem signed_expansion (hy : 16 ≤ Y) (w : ℕ → ℂ) :
    evaluate Y w (fun n => vonMangoldt n) =
      ∑ j ∈ Icc 1 40, (scalar j:ℂ) * ∑ s : Shape Y j, evaluate Y w (piece Y j s) := by
  unfold evaluate
  calc
    _ = ∑ n ∈ range Y, ∑ j ∈ Icc 1 40,
        (scalar j:ℂ) * ∑ s : Shape Y j, (piece Y j s n:ℂ) * w n := by
      refine sum_congr rfl fun n hn => ?_
      dsimp only
      rw [expand hy (mem_range.mp hn).le, Complex.ofReal_sum,sum_mul]
      exact sum_congr rfl fun j _ => by rw [Complex.ofReal_mul, Complex.ofReal_sum,mul_assoc,sum_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← mul_sum,sum_comm]

end Goldbach19.Boxes
