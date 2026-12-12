import Goldbach19.GroupSizes
import Goldbach19.GroupRow
import Goldbach19.GroupAbsorb

/-! # Eliminating grouped product lengths on the same high block

The subset of factors can be chosen after the product. No changes to the
set of observations or the phases are required. The long-variable range
uses both the cutoff and the upper bound on the complementary factors. -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P B : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

set_option maxRecDepth 4096 in
theorem group_test (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hd : 0 < δ) (hb : ProductBlock ψ X δ t J V P j s)
    (hc : ∀ E : Finset (Part j), ∀ k ≤ 4*X, |side s E k| ≤ B)
    (hf : loss (4*X)*(B^2*((depth (4*X):ℝ)+1))*2^160 ≤ (X:ℝ)^(δ/4))
    (A : Finset (Part j)) (ha : (length s:ℝ) ≤ (mass s A:ℝ)^4)
    (hu : (mass s A:ℝ) ≤ 2*(X:ℝ)^(3/8:ℝ)) :
    (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hv := hb.block.2.1
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hb.critical.2.1
  obtain ⟨k,hk⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  have ht := hb.block.2.2.2 k hk
  have hv' : (X:ℝ)^(11/16+δ/2) ≤ 2*V := (ht.1.trans ht.2.2.1.2).le
  have hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V :=
    (Real.rpow_le_rpow_of_exponent_le hx' (by linarith : (11/16:ℝ) ≤ 11/16+δ/2)).trans hv'
  have hh := zero_lt_one.trans_le (height_ge s A)
  have hz : 1 ≤ (groupEnd X s A:ℝ) := by exact_mod_cast (group_limits A hb.upper).1
  have hz' := zero_lt_one.trans_le hz
  obtain ⟨h1,h2,h3⟩ := group_sizes hx A hb.upper ha hu
  obtain ⟨L,hl,hs,hr⟩ := group_scale hh hz hx' h2
  have hrow := group_row hx hv hh hz' hl hd h1 h2 hp hr
  have he := group_bound hψ hm hx hb A hc hl
  have hbig := hb.large
  unfold Large at hbig
  have hf' := loss_pos (4*X)
  exact group_absorb hx' hd hn hv hh hz' hbig (by positivity) he hrow hs h3 hv' hf

set_option maxRecDepth 4096 in
private theorem group_budget {d C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      loss (4*X)*((C*(↑(4*X:ℕ):ℝ)^(d/16))^2*((depth (4*X):ℝ)+1))*2^160 ≤
        (X:ℝ)^d := by
  obtain ⟨N,hN⟩ := flat_budget hd (pow_pos hC 2) (by positivity : (0:ℝ) < 2^161)
  refine ⟨max 1 N,?_⟩
  intro X hX
  have hy : 0 < 4*X := by omega
  have hy' : 0 < (↑(4*X:ℕ):ℝ) := by positivity
  have hh := depth_ge (4*X)
  have hl : 1 ≤ logCost (4*X) := by
    have h : 1 ≤ (↑(4*X:ℕ):ℝ) := by exact_mod_cast hy
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*↑(4*X:ℕ)))
  have h := loss_pos (4*X)
  have hh' : (depth (4*X):ℝ)+1 ≤ 2*logCost (4*X)*(depth (4*X):ℝ) := by
    linarith only [hh,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (depth (4*X):ℝ))]
  rw [mul_pow,← Real.rpow_mul_natCast hy'.le,
    show d/16*(↑(2:ℕ):ℝ)=d/8 by push_cast; ring]
  refine le_trans ?_ (hN X (by omega))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ C^2 * (↑(4*X:ℕ):ℝ)^(d/8))) h.le)
      (by positivity : (0:ℝ) ≤ 2^160)).trans_eq
  ring

/-- A subset in the forbidden interval gives the full fourth-power bound. -/
theorem group_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      ProductBlock ψ X δ t J V P j s → ∀ A : Finset (Part j),
        (length s:ℝ) ≤ (mass s A:ℝ)^4 → (mass s A:ℝ) ≤ 2*(X:ℝ)^(3/8:ℝ) →
        (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  have hd' : 0 < δ/4 := by positivity
  obtain ⟨C,hC,hc⟩ := side_bound (show 0 < δ/4/16 by positivity)
  obtain ⟨N,hN⟩ := group_budget hd' hC
  refine ⟨max 1 N,?_⟩
  intro X hX t J V P j s hb A ha hu
  have hc' (E : Finset (Part j)) := hc (4*X) j s E hb.order
  exact group_test hψ hm (by omega) hd hb hc' (hN X (by omega)) A ha hu

end Goldbach19.Boxes
