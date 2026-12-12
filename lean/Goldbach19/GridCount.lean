import Goldbach19.AllModels
import Goldbach19.Levels

/-! # A sufficient finite test on translates of the equally spaced grid -/

namespace Goldbach19.ArcChoice

open GoldbachDensity GoldbachDensityCircle ExtendedModel AddCircle Finset MeasureTheory
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def sample (X j : ℕ) : AddCircle (1:ℝ) := ((j:ℝ)/(4*X) : ℝ)

noncomputable def denominator (X : ℕ) (t : AddCircle (1:ℝ)) : ℝ :=
  ((pick (order X) t).1 : ℝ)

def peaks (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) : Set (AddCircle (1:ℝ)) :=
  highMinor ψ X ∩ {x | (X:ℝ) ^ (11/16 + δ/2) < ‖signal ψ X x‖}

/-- All comparisons refer to the same translated grid points. -/
def Block (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (V P : ℝ) : Prop :=
  J ⊆ range (4*X) ∧ 0 < V ∧ 1 ≤ P ∧ ∀ j ∈ J,
    let x := t + sample X j
    (X:ℝ) ^ (11/16 + δ/2) < ‖signal ψ X x‖ ∧ dominant ψ X x ∧
    (V ≤ ‖signal ψ X x‖ ∧ ‖signal ψ X x‖ < 2*V) ∧
    P ≤ denominator X x ∧ denominator X x < 2*P

/-- A remaining arithmetic estimate, stated entirely in terms of finite samples. -/
def GridCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P, Block ψ X δ t J V P →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

variable {ψ : ℝ → ℝ} {X : ℕ}

theorem integrate_samples (hx : 0 < X) {f : AddCircle (1:ℝ) → ℝ}
    (hf : Integrable f haarAddCircle) {B : ℝ}
    (h : ∀ t, ∑ j ∈ range (4*X), f (t + sample X j) ≤ B * (4*(X:ℝ))) :
    (∫ t, f t ∂haarAddCircle) ≤ B := by
  have hi (j : ℕ) (_ : j ∈ range (4*X)) :
      Integrable (fun t => f (t + sample X j)) haarAddCircle := hf.comp_add_right _
  have he := integral_mono (integrable_finsetSum _ hi) (integrable_const _) h
  rw [integral_finsetSum _ hi,integral_const,probReal_univ,one_smul] at he
  simp only [integral_add_right_eq_self,sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,
    Nat.cast_ofNat] at he
  rw [mul_comm B] at he
  exact le_of_mul_le_mul_left he (by positivity)

private theorem denom_bounds (hx : 0 < X) (t : AddCircle (1:ℝ)) :
    1 ≤ denominator X t ∧ denominator X t ≤ 4*(X:ℝ) := by
  have h := order_ge_two hx
  obtain ⟨hp,hq,_⟩ := mem_majorArcIndices.mp ((pick_spec (show 0 < order X by omega)).2 t).1
  unfold denominator
  constructor
  · exact_mod_cast hp
  · apply le_trans (Nat.cast_le.mpr hq)
    apply le_trans (Nat.floor_le (Real.sqrt_nonneg _))
    have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

theorem level_bound {δ : ℝ} (hx : 0 < X)
    (hd : ∀ t ∈ highMinor ψ X, dominant ψ X t)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ t J V P, Block ψ X δ t J V P → (J.card:ℝ) * V^4 ≤ B)
    (t : AddCircle (1:ℝ)) :
    (∑ j ∈ range (4*X), (peaks ψ X δ).indicator (fun x => ‖signal ψ X x‖^4) (t + sample X j))
      ≤ 2 * (B * (1 + Real.log (4*(X:ℝ)) / Real.log 2)) * (1 + Real.log (4*(X:ℝ))) := by
  let s := (range (4*X)).filter fun j => t + sample X j ∈ peaks ψ X δ
  let f (j : ℕ) := ‖signal ψ X (t + sample X j)‖
  let g (j : ℕ) := denominator X (t + sample X j)
  have h4 : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*X)
  have hs : s ⊆ range (4*X) := filter_subset _ _
  have he (j : ℕ) (hj : j ∈ s) : t + sample X j ∈ peaks ψ X δ := (mem_filter.mp hj).2
  have hp (j : ℕ) (hj : j ∈ s) : 0 < f j :=
    lt_trans (by positivity : 0 < (X:ℝ)^(65/96:ℝ)) (he j hj).1.1
  have hlog : 0 ≤ Real.log (4*(X:ℝ)) := Real.log_nonneg h4
  have hc : (harmonic s.card : ℝ) ≤ 1 + Real.log (4*(X:ℝ)) := by
    by_cases hz : s.card = 0
    · simp [hz,show 0 ≤ 1 + Real.log (4*(X:ℝ)) by linarith]
    have hn := card_le_card hs
    rw [card_range] at hn
    exact (harmonic_le_one_add_log _).trans (by
      exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast hn)))
  have hi : 0 ≤ B * (1 + Real.log (4*(X:ℝ)) / Real.log 2) :=
    by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  simp only [Set.indicator_apply]
  rw [← sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) hi))
  apply Levels.sum_fourth hi s hp
  intro J hJ V hV hval
  apply Levels.bands hb J (g := g) (fun j _ => denom_bounds hx _) h4
  intro L hL P hP hden
  apply h t L V P
  refine ⟨hL.trans (hJ.trans hs), hV, hP, ?_⟩
  intro j hj
  have ht := he j (hJ (hL hj))
  exact ⟨ht.2, hd _ ht.1, hval j (hL hj), hden j hj⟩


private theorem losses {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      2 * x ^ (19/8 + ε/2) * (1 + Real.log (4*x) / Real.log 2) * (1 + Real.log (4*x)) ≤
        C * x ^ (19/8 + ε) := by
  let A := 4 ^ (ε/4) / (ε/4)
  have hd : 0 < ε/4 := by positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨2 * (1 + A/Real.log 2) * (1 + A), by positivity, ?_⟩
  intro x hx
  have hx' : 0 < x := by linarith
  have hp := Real.one_le_rpow hx hd.le
  have hlog : Real.log (4*x) ≤ A * x^(ε/4) := by
    apply (Real.log_le_rpow_div (by positivity : 0 ≤ 4*x) hd).trans_eq
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx'.le]
    unfold A
    ring
  have h1 : 1 + Real.log (4*x) / Real.log 2 ≤ (1 + A/Real.log 2) * x^(ε/4) := by
    apply (add_le_add hp (div_le_div_of_nonneg_right hlog h2.le)).trans_eq
    ring
  have h3 : 1 + Real.log (4*x) ≤ (1 + A) * x^(ε/4) := (add_le_add hp hlog).trans_eq (by ring)
  have h4 : 0 ≤ Real.log (4*x) := Real.log_nonneg (by linarith)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ 2 * x ^ (19/8 + ε/2))) h3 (by positivity) (by positivity)).trans_eq
  rw [show (19/8:ℝ) + ε = 19/8 + ε/2 + ε/4 + ε/4 by ring,
    Real.rpow_add hx' _ (ε/4), Real.rpow_add hx' (19/8+ε/2) (ε/4)]
  ring

private theorem low_integral (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) {δ : ℝ} :
    (∫ t in highMinor ψ X, ‖signal ψ X t‖^4 ∂haarAddCircle) ≤
      (∫ t in peaks ψ X δ, ‖signal ψ X t‖^4 ∂haarAddCircle) +
      4 * (X:ℝ)^(19/8 + δ) * Real.log (4*(X:ℝ))^2 := by
  let H := (X:ℝ) ^ (11/16 + δ/2)
  have he := highMinor_measurable hψ hx
  have hc : Continuous (signal ψ X) := series_continuous (primeWeights_summable hψ hx)
  have hp : MeasurableSet (peaks ψ X δ) :=
    he.inter (measurableSet_lt measurable_const hc.norm.measurable)
  have hi : Integrable (fun t => ‖signal ψ X t‖^4) haarAddCircle :=
    (hc.norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun t => ‖signal ψ X t‖^2) haarAddCircle :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_indicator he, ← integral_indicator hp]
  apply (integral_mono (hi.indicator he) ((hi.indicator hp).add (hi2.const_mul (H^2))) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add (hi.indicator hp) (hi2.const_mul _), integral_const_mul]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_left (prime_energy_log hψ hm hx) (sq_nonneg H)).trans_eq
    have hx' : 0 < (X:ℝ) := by positivity
    have hs : H^2 * (X:ℝ) = (X:ℝ)^(19/8 + δ) := by
      unfold H
      rw [← Real.rpow_mul_natCast hx'.le, show (19/8:ℝ) + δ = (11/16 + δ/2) * ↑(2:ℕ) + 1 by
        push_cast; ring, Real.rpow_add hx', Real.rpow_one]
    rw [← hs]
    ring
  intro t
  simp only [Pi.add_apply]
  by_cases ht : t ∈ highMinor ψ X
  · rw [Set.indicator_of_mem ht]
    by_cases h : H < ‖signal ψ X t‖
    · rw [Set.indicator_of_mem (show t ∈ peaks ψ X δ from ⟨ht,h⟩)]
      exact le_add_of_nonneg_right (by positivity)
    rw [Set.indicator_of_notMem (show t ∉ peaks ψ X δ from fun z => h z.2),zero_add]
    exact (show ‖signal ψ X t‖^4 = ‖signal ψ X t‖^2 * ‖signal ψ X t‖^2 by ring).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2) (sq_nonneg _))
  rw [Set.indicator_of_notMem ht,
    Set.indicator_of_notMem (show t ∉ peaks ψ X δ from fun z => ht z.1)]
  exact le_add_of_nonneg_right (by positivity)

theorem high_of_grid (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) {ε : ℝ}
    (hε : 0 < ε) (hg : GridCount ψ (ε/2)) : HighFourth ψ ε := by
  obtain ⟨K,hK,N,h⟩ := hg
  obtain ⟨M,hd⟩ := high_dominant hψ hm
  obtain ⟨C,hC,hc⟩ := losses hε
  refine ⟨(K+2)*C, max 1 (max N M), ?_⟩
  intro X hX
  have hx : 0 < X := by omega
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hs : Continuous (signal ψ X) := series_continuous (primeWeights_summable hψ hx)
  have he : MeasurableSet (peaks ψ X (ε/2)) :=
    (highMinor_measurable hψ hx).inter (measurableSet_lt measurable_const hs.norm.measurable)
  have hi : Integrable (fun t => ‖signal ψ X t‖^4) haarAddCircle :=
    (hs.norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpeak : (∫ t in peaks ψ X (ε/2), ‖signal ψ X t‖^4 ∂haarAddCircle) ≤
      K*C*(X:ℝ)^(19/8 + ε) := by
    rw [← integral_indicator he]
    apply integrate_samples hx (hi.indicator he)
    intro t
    apply (level_bound hx (hd X (by omega)) (by positivity) (h X (by omega)) t).trans
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc X h1) hK.le) (show 0 ≤ 4*(X:ℝ) by positivity)).trans_eq ?_)
    · exact le_of_eq (by ring)
    · ring
  apply (low_integral hψ hm hx (δ := ε/2)).trans
  have hl : 0 ≤ Real.log (4*(X:ℝ)) := Real.log_nonneg (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (4*(X:ℝ)) ≤ 1 + Real.log (4*(X:ℝ)) / Real.log 2 := by
    have hh : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact (le_div_iff₀ h2).mpr (mul_le_of_le_one_right hl hh)
  have hl2 := mul_le_mul hlog (le_add_of_nonneg_left zero_le_one : Real.log (4*(X:ℝ)) ≤
    1 + Real.log (4*(X:ℝ))) hl (by positivity)
  have hb := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 4*(X:ℝ)^(19/8+ε/2))
  linarith only [hpeak,hb,hc X h1]

end Goldbach19.ArcChoice
