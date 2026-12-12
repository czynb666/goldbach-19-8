import Goldbach19.ScreenAtom
import Goldbach19.ScreenFibres

/-! # Short labels of a screened dyadic slice -/

namespace Goldbach19.Boxes.SliceScreen

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P T D : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

theorem short_estimates (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (a : ℕ → ℂ) (ha : ∀ x z : ℕ, 1 ≤ x → x ≤ 4*X → 1 ≤ z → z ≤ 4*X →
      ‖a x * (atom (4*X) j l z : ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ))) :
    let W := 2^c.2*width s l
    let U := Icc 1 (4*W)
    let S := shortLabels J (xs (2^k) (width s i) c) (width s l)
    (∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ 2^80*(W:ℝ)) ∧
    (∀ u ∈ S, pairKey u ∈ J ×ˢ U) ∧
    (∀ w ∈ J ×ˢ U, ((S.filter fun u => pairKey u = w).card:ℝ) ≤ D) ∧
    (∀ u ∈ S, ‖shortCoeff ψ X j t l a u‖ ≤ T) ∧
    (∀ u ∈ S, shortKey u < 2^depth (4*X)) := by
  intro W U S
  have hw : 0 < W := Nat.mul_pos (by positivity) (width_pos s l)
  have hsub : U ⊆ Icc 1 (4*X) :=
    Icc_subset_Icc le_rfl ((short_width hb).trans hb.five.narrow.flat.product.upper.le)
  have hp (u : ShortLabel) (hu : u ∈ S) : pairKey u ∈ J ×ˢ U := by
    obtain ⟨hr,hxz⟩ := mem_product.mp hu
    obtain ⟨hx,hz⟩ := mem_product.mp hxz
    have h := short_bounds hb hx hz
    exact mem_product.mpr ⟨hr,mem_Icc.mpr ⟨hw.trans_le h.1,h.2.1⟩⟩
  refine ⟨?_,hp,?_,?_,?_⟩
  · intro u hu
    obtain ⟨h1,h2⟩ := mem_Icc.mp hu
    refine ⟨h1,?_⟩
    exact_mod_cast h2.trans (Nat.mul_le_mul_right W (by decide : 4 ≤ (2:ℕ)^80))
  · intro w hw'
    have hn := hsub (mem_product.mp hw').2
    exact (Nat.cast_le.mpr (screen_short_fibre S w (mem_Icc.mp hn).1)).trans (hD _ hn)
  · intro u hu
    obtain ⟨hx,hz⟩ := mem_product.mp (mem_product.mp hu).2
    obtain ⟨hx1,hx2,_⟩ := xs_bounds hb hx
    have hz1 := (width_pos s l).trans_le (mem_Ico.mp hz).1
    have hz2 := (Nat.le_mul_of_pos_left _ hx1).trans (short_bounds hb hx hz).2.2
    rw [shortCoeff,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (phaseAt_bound _)).trans
      ((ha _ _ hx1 hx2 hz1 hz2).trans hT)
  · intro u hu
    have hn := hsub (mem_product.mp (hp u hu)).2
    exact lt_of_le_of_lt (mem_Icc.mp hn).2 (Nat.lt_pow_succ_log_self (by decide) _)

end Goldbach19.Boxes.SliceScreen
