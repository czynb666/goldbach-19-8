import Goldbach19.ActualFiber
import Goldbach19.ActualProject
import Goldbach19.RichDenVertex

/-! # Counting actual CRT lifts with a bounded denominator weight -/

namespace Goldbach19.Actual

open Finset RichLift LiftGraph
open scoped Classical

variable {S B Y G L : ℝ} {J A : Finset ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
  {p r : ℕ} {q : ℤ}

/-- Subtract the frequency from the available folded budget before choosing
the radius. The fibre size cancels the common factor removed from `q`. -/
theorem count (D : Grid S B Y J A I g) (hp : p ∈ A) (hr : r ∈ A) (h : p.Coprime r)
    (hG : 0 ≤ G) (hfold : RichDen.Folded J D.θ Y G) (hq : 0 < q)
    (hL : 0 ≤ L) (hl : 2 * L < B) :
    (((vertices J I g (p, r)).filter fun x =>
      ∃ b : ℤ, RichDen.W (B * p * r) (D.angle h x) q b ≤ L).card : ℝ) ≤ 3 * G * L / 8 := by
  let T := (vertices J I g (p, r)).filter fun x =>
    ∃ b : ℤ, RichDen.W (B * p * r) (D.angle h x) q b ≤ L
  change (T.card : ℝ) ≤ _
  rcases T.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, card_empty, Nat.cast_zero]; positivity
  obtain ⟨d, k, u, hd, hk, hku, he, hu⟩ := RichDen.reduce hq (r : ℤ)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have hd₀ := zero_lt_one.trans_le hd₁
  have hy := D.scales.ypos
  let R : ℝ := (3 / 2) * L / d
  have proj (x) (hx : x ∈ T) : (k : ℝ) + Y * err (k * D.θ x.1) ≤ R := by
    obtain ⟨hv, b, hb⟩ := mem_filter.mp hx
    exact (project_weight D.scales (D.labels p hp) (D.labels r hr)
      (D.projects h hv).left hk hd he hu b).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by norm_num)) hd₀.le)
  have hkR : (k : ℝ) ≤ R := (le_add_of_nonneg_right
    (mul_nonneg hy.le (err_nonneg _))).trans (proj x₀ hx₀)
  have hkY : (k : ℝ) ≤ Y := by
    have hb : B ≤ Y := by
      rw [D.scales.grid]
      exact le_mul_of_one_le_left D.scales.bpos.le D.scales.one_le
    exact hkR.trans ((div_le_self (by positivity) hd₁).trans (by linarith only [hL, hl, hb]))
  let b := (R - k) / Y
  let U := J.filter fun i => err (k * D.θ i) ≤ b
  have hm : Set.MapsTo Prod.fst (T : Set (ℕ × ℕ)) (U : Set ℕ) := by
    intro x hx
    refine mem_filter.mpr ⟨(mem_vertices.mp (mem_filter.mp hx).1).1.1, ?_⟩
    exact (le_div_iff₀ hy).mpr (by linarith only [proj x hx])
  have hc : T.card ≤ U.card * d.toNat := by
    calc
      T.card = ∑ i ∈ U, (T.filter fun x => x.1 = i).card :=
        card_eq_sum_card_fiberwise (f := Prod.fst) hm
      _ ≤ ∑ _i ∈ U, d.toNat := by
        refine sum_le_sum fun i _ => fiber_bound D hp hr h hq hd hku he hu hl _ i ?_
        intro x hx
        obtain ⟨hv, hi⟩ := mem_filter.mp hx
        exact ⟨(mem_filter.mp hv).1, hi, (mem_filter.mp hv).2⟩
      _ = _ := by simp
  have hc' : (T.card : ℝ) ≤ U.card * (d : ℝ) := by
    have hd' : (d.toNat : ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg hd.le
    simpa only [Nat.cast_mul, hd'] using (Nat.cast_le (α := ℝ)).mpr hc
  have hU : (U.card : ℝ) ≤ G * (k + Y * b) / 4 :=
    hfold k hk hkY b (div_nonneg (sub_nonneg.mpr hkR) hy.le)
  refine hc'.trans ((mul_le_mul_of_nonneg_right hU hd₀.le).trans_eq ?_)
  rw [show (k : ℝ) + Y * b = R by unfold b; rw [mul_div_cancel₀ _ hy.ne']; ring]
  unfold R
  field_simp
  ring

#print axioms count

end Goldbach19.Actual
