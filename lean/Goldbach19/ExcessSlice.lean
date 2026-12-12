import Goldbach19.SliceHeight
import Goldbach19.ScreenSlice
import Goldbach19.FinitePowers

/-! # An excess on five factors forces a prime slice at finite scales -/

namespace Goldbach19.Boxes

open ExtendedModel ArcChoice AddCircle Finset EndpointPowers

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P T D : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

private theorem excess_constant {τ : ℝ} (ht : 2^640 ≤ τ) :
    2^629*4^4*(4*τ)^2 ≤ τ^4 := by
  have h : (2:ℝ)^641 ≤ τ^2 := by
    calc
      _ ≤ 2^(640*2) := pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ τ^2 := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) ht _
  apply le_trans _ (show (2:ℝ)^641*τ^2 ≤ τ^4 from
    (mul_le_mul_of_nonneg_right h (sq_nonneg τ)).trans_eq (by ring))
  rw [mul_pow,← mul_assoc]
  apply le_of_eq
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add]

noncomputable def normalized (X : ℕ) (δ V : ℝ) := V^2 / (4*(X:ℝ)^(δ/4))

theorem normalize_excess (hd : 0 < δ) (h : SliceBudget X δ T D)
    (he : (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4) :
    2^629*(Real.sqrt (4*(X:ℝ)))^(27/4:ℝ) < (J.card:ℝ)*(normalized X δ V)^2 := by
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr h.pos
  have hs : (Real.sqrt (4*(X:ℝ)))^(27/4:ℝ) ≤ 4^4*(X:ℝ)^(27/8:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
      show (1/2:ℝ)*(27/4) = 27/8 by norm_num,Real.mul_rpow (by norm_num) hx.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [normalized,div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity),← pow_mul]
  apply lt_of_le_of_lt _ he
  calc
    _ ≤ 2^629*(4^4*(X:ℝ)^(27/8:ℝ))*(4*(X:ℝ)^(δ/4))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
    _ = 2^629*4^4*(4*(X:ℝ)^(δ/4))^2*(X:ℝ)^(27/8:ℝ) := by ac_rfl
    _ ≤ ((X:ℝ)^(δ/4))^4*(X:ℝ)^(27/8:ℝ) :=
      mul_le_mul_of_nonneg_right (excess_constant (h.room hd).2.1) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,
        mul_comm (X:ℝ),← Real.rpow_add_one hx.ne']
      congr 1
      push_cast
      ring

theorem slice_scales (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hd : 0 < δ) (h : SliceBudget X δ T D) (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (he : (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4) :
    2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l ∧
    ∃ p : Params, FiniteScales p (Real.sqrt (4*(X:ℝ))) ((2^c.2:ℕ):ℝ) J.card
      (normalized X δ V) P ∧ p.σ = 0 := by
  obtain ⟨r⟩ := screen_slice hψ hm h.pos hb h.log h.divisors
  obtain ⟨hprime,hheight⟩ := slice_height hd h hb he r
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast h.pos
  have hx' := zero_lt_one.trans_le hx
  have hp := hb.five.narrow.flat.product
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hp.critical.2.1
  have hv := hp.block.2.1
  have hQ : 1 < Real.sqrt (4*(X:ℝ)) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hM : (length s:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hp.upper.le
  obtain ⟨hP,hN⟩ := hp.critical.height_count h.pos hp.block
  refine ⟨hprime,finite_scales (D := (width s l:ℝ)) hQ hn (by unfold normalized; positivity)
    (by positivity) (by exact_mod_cast hb.upper.trans hb.ordered) ?_ ?_ ?_ hP
    (normalize_excess hd h he)⟩
  · rw [Real.sq_sqrt (by positivity)]
    exact le_trans (by exact_mod_cast (Nat.mul_le_mul_right _ hb.upper).trans hb.product) hM
  · rw [normalized,Real.sq_sqrt (by positivity),Nat.cast_pow,Nat.cast_ofNat,
      div_lt_iff₀ (by positivity)]
    apply hheight.trans_le
    have hW : 0 ≤ (2:ℝ)^c.2 * width s l := by positivity
    have hl : (length s:ℝ) ≤ 4*(4*(X:ℝ)) := by linarith only [hM,hx]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ (X:ℝ)^(δ/4))) hW).trans_eq (by ring)
  · rw [normalized,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact hN.trans_eq (by ring)

end Goldbach19.Boxes
