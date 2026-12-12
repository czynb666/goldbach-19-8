import Goldbach19.SliceBlock
import Goldbach19.LabelTest

/-! # A common cost bound for both tests of the selected slice -/

namespace Goldbach19.Boxes

open Finset Filter Collision

noncomputable def sliceCost (X : ℕ) (T D : ℝ) : ℝ :=
  4*(depth (4*X):ℝ)*loss (4*X)*screenCost T (T^2*D^80) D D (depth (4*X)) 3

structure SliceBudget (X : ℕ) (δ T D : ℝ) : Prop where
  pos : 0 < X
  large : 2^48 ≤ 4*(X:ℝ)
  log : 1 + Real.log (4*(X:ℝ)) ≤ T
  one : 1 ≤ D
  divisors : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D
  cost : sliceCost X T D ≤ (X:ℝ)^(δ/16)
  slack : 2^320*((X:ℝ)^(δ/16))^2 ≤ (X:ℝ)^(δ/4)

variable {δ T D : ℝ} {X : ℕ}

private theorem cost_bound {d L : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ L) (ht : 0 ≤ T)
    (h4 : 4 ≤ D) (hd' : d+1 ≤ D) (hl' : L ≤ D) (ht' : T ≤ D) :
    4*d*L*(T*D*(T^2*D^80*D)*(d+1)^4) ≤ D^92 := by
  have h : 0 ≤ D := by linarith
  have h' : d ≤ D := by linarith
  calc
    _ ≤ D*D*D*(D*D*(D^2*D^80*D)*D^4) := by gcongr
    _ = _ := by ring

private theorem slow_growth {e : ℝ} (he : 0 < e) (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, A * (4*(X:ℝ))^(e/2) ≤ (X:ℝ)^e := by
  have h := (tendsto_rpow_atTop (by positivity : 0 < e/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,h.eventually (eventually_ge_atTop (A*4^(e/2)))]
    with X hx hX
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  change A*4^(e/2) ≤ (X:ℝ)^(e/2) at hX
  rw [Real.mul_rpow (by norm_num) hp.le,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ (X:ℝ)^(e/2))).trans_eq ?_
  rw [← Real.rpow_add hp,add_halves]

set_option maxRecDepth 4096 in
theorem slice_budget (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ D, SliceBudget X δ (1 + Real.log (4*(X:ℝ))) D := by
  let e := δ / (16*92)
  have he : 0 < e := by unfold e; positivity
  have he' : 0 < e/2 := by positivity
  obtain ⟨A,_,ha⟩ := loss_bound he'
  obtain ⟨C,hC,hc⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow he'
  have h := (tendsto_rpow_atTop (by positivity : 0 < δ/8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (2^48), h.eventually (eventually_ge_atTop (2^320)),
    h'.eventually (eventually_ge_atTop 4), slow_growth he A, slow_growth he C,
    slow_growth he (1+1/(e/2)), slow_growth he (1 + 1/(e/2) / Real.log 2 + 1)]
    with X hx hpow h4 hA hC' hlog hd
  have hx' : 0 < X := by omega
  have hy : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hp : 0 < (X:ℝ) := by positivity
  have h1 := Real.one_le_rpow hy he'.le
  change 4 ≤ (X:ℝ)^e at h4
  refine ⟨(X:ℝ)^e,hx',by exact_mod_cast (show 2^48 ≤ 4*X by omega),le_rfl,
    by linarith only [h4],?_,?_,?_⟩
  · intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    exact (hc n hn1).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Nat.cast_nonneg _) (by exact_mod_cast hn2 : (n:ℝ) ≤ 4*X) he'.le) hC.le).trans hC')
  · have hL := ha (4*X) (by positivity)
    have hD := depth_bound he' (show 0 < 4*X by positivity)
    push_cast at hL hD
    have hT : 1 + Real.log (4*(X:ℝ)) ≤ (X:ℝ)^e := by
      refine le_trans ?_ hlog
      exact (add_le_add h1 (Real.log_le_rpow_div (by positivity) he')).trans_eq (by ring)
    have hdepth : (depth (4*X):ℝ)+1 ≤ (X:ℝ)^e := by
      refine le_trans ?_ hd
      exact (add_le_add hD h1).trans_eq (by ring)
    apply (cost_bound (Nat.cast_nonneg _) (loss_pos _).le
      (add_nonneg zero_le_one (Real.log_nonneg hy)) h4 hdepth (hL.trans hA) hT).trans_eq
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    unfold e
    push_cast
    ring
  · change 2^320 ≤ (X:ℝ)^(δ/8) at hpow
    apply (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans_eq
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    push_cast
    ring

end Goldbach19.Boxes
