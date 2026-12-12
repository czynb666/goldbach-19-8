import Goldbach19.ScreenData
import Goldbach19.SliceBudget
import Goldbach19.SliceDenominators

/-! # The two width obstructions on a slice exceeding the target -/

namespace Goldbach19.Boxes

open ExtendedModel ArcChoice AddCircle Finset Collision PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P T D : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

theorem SliceBudget.room (h : SliceBudget X δ T D) (hd : 0 < δ) :
    2^320 ≤ (X:ℝ)^(δ/8) ∧ 2^640 ≤ (X:ℝ)^(δ/4) ∧
    (X:ℝ)^(δ/16)*2^160 ≤ (X:ℝ)^(δ/4) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast h.pos
  have hp := zero_lt_one.trans_le hx
  have he : ((X:ℝ)^(δ/16))^2 = (X:ℝ)^(δ/8) := by
    rw [← Real.rpow_mul_natCast hp.le]; congr 1; push_cast; ring
  have he' : ((X:ℝ)^(δ/8))^2 = (X:ℝ)^(δ/4) := by
    rw [← Real.rpow_mul_natCast hp.le]; congr 1; push_cast; ring
  have h1 := h.slack
  rw [he,← he',sq] at h1
  have hl := le_of_mul_le_mul_right h1 (by positivity : 0 < (X:ℝ)^(δ/8))
  refine ⟨hl,?_,?_⟩
  · rw [← he',show (2:ℝ)^640 = (2^320)^2 by rw [← pow_mul]]
    exact pow_le_pow_left₀ (by positivity) hl 2
  rw [← he',sq]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 160 ≤ 320)).trans hl)
    (by positivity) (by positivity)

set_option maxRecDepth 4096 in
theorem slice_height (hd : 0 < δ) (h : SliceBudget X δ T D)
    (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (he : (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4)
    (r : ScreenData X t J V (2^c.2*width s l) (length s) T D) :
    2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l ∧
    V^2 < (X:ℝ)^(δ/4) * length s * ((2:ℝ)^c.2 * width s l) := by
  have hx := h.pos
  have hy : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hT := (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hy)).trans_le h.log
  have hD := h.one
  have hp := hb.five.narrow.flat.product
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hp.critical.2.1
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  have ht := hp.block.2.2.2 n hn
  have hV := (ht.1.trans ht.2.2.1.2).le
  have ha := labelled_test r.p r.f r.a r.b r.cuts r.q r.v hx hp.block.2.1 hp.critical hd hV
    r.hW r.hM r.hz r.h1 r.h2 r.h3 r.h4 r.hs r.hd r.hd r.hp r.hD r.hf r.hG
    r.ha r.hb r.hk r.hq r.hw r.he
  rw [r.hlen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ha
  have hc : 0 ≤ sliceCost X T D := by
    have hL := loss_pos (4*X)
    unfold sliceCost screenCost
    positivity
  have hs := (mul_le_mul_of_nonneg_right h.cost (by positivity : (0:ℝ) ≤ 2^160)).trans
    (h.room hd).2.2
  have hn' := mt (ha hc hs) he.not_ge
  obtain ⟨hl,hw⟩ := not_or.mp hn'
  refine ⟨lt_of_not_ge hl,(lt_of_not_ge hw).trans_le ?_⟩
  have hF : 2^20*(2^80)^3*(sliceCost X T D)^2 ≤ (X:ℝ)^(δ/4) := by
    apply le_trans _ h.slack
    refine mul_le_mul ?_ (pow_le_pow_left₀ hc h.cost 2) (sq_nonneg _) (by positivity)
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (by positivity)) (by positivity)

end Goldbach19.Boxes
