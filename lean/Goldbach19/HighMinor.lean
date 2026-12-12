import Goldbach19.ShortArcs
import Goldbach19.LocalEnergy

/-!
# A fourth-moment test directly on the high values of the prime sum

The test set is specified by distances to all reduced rational centres.
Its definition does not depend on a choice of cells or on a model.
-/

namespace Goldbach19.ArcChoice

open AddCircle MeasureTheory GoldbachDensityCircle Finset ExtendedModel
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {X : ℕ} {ψ : ℝ → ℝ}

private theorem threshold (hX : 4096 < X) :
    (X : ℝ) ^ (-2/3 : ℝ) < 1 / (2 * (order X : ℝ)) := by
  have hx : (4 : ℝ)^6 < X := by norm_num; exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := by positivity
  have hroot : 4 < (X : ℝ) ^ (1/6 : ℝ) := by
    have hh := Real.rpow_lt_rpow (by positivity) hx (by norm_num : (0 : ℝ) < 1/6)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
    norm_num at hh
    exact hh
  have hq : (order X : ℝ) ≤ 2 * (X : ℝ) ^ (1/2 : ℝ) := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x := (X : ℝ))]
    norm_num
  have h2 := order_ge_two (X := X) (by omega)
  have hp : 0 < order X := by omega
  rw [show (-2/3 : ℝ) = -(2/3 : ℝ) by norm_num, Real.rpow_neg hx'.le, ← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [show (2/3 : ℝ) = 1/6 + 1/2 by norm_num, Real.rpow_add hx']
  linarith only [hq, mul_lt_mul_of_pos_right hroot (by positivity : 0 < (X : ℝ) ^ (1/2 : ℝ))]

/-- The short-arc condition has at most one witness for X > 4096. -/
theorem short_selected (hX : 4096 < X) {t : AddCircle (1 : ℝ)} {i : ℕ × ℕ}
    (hi : i ∈ majorArcIndices (order X)) (hs : Short X i t) : i = pick (order X) t := by
  by_contra hne
  exact (threshold hX).not_ge (((widths (by omega : 0 < X) t).2 i hi hne).trans hs.2)

/-- The raw prime sum on the minor arcs above a fixed height. -/
def highMinor (ψ : ℝ → ℝ) (X : ℕ) : Set (AddCircle (1 : ℝ)) :=
  {t | (X : ℝ) ^ (65/96 : ℝ) < ‖positiveFrequencySeries (primeWeights ψ X) t‖ ∧
    ∀ i ∈ majorArcIndices (order X), ¬ Short X i t}

theorem highMinor_measurable (hψ : Cutoff ψ) (hx : 0 < X) :
    MeasurableSet (highMinor ψ X) := by
  have hc := series_continuous (primeWeights_summable hψ hx)
  simp only [highMinor, Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt measurable_const hc.norm.measurable).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  have hi : Measurable (cost i) := measurable_const.mul (measurable_arcCoordinate i).abs
  change MeasurableSet {t | Short X i t}ᶜ
  simp only [Short, Set.ofPred_and]
  exact ((MeasurableSet.const _).inter (measurableSet_le hi measurable_const)).compl

/-- A sufficient test on S itself. All numerators and denominators
are specified without the selector. -/
def HighFourth (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (∫ t in highMinor ψ X, ‖positiveFrequencySeries (primeWeights ψ X) t‖ ^ 4
      ∂haarAddCircle) ≤ A * (X : ℝ) ^ (19 / 8 + ε)

private theorem local_fourth {D S M : ℂ} {B : ℝ}
    (h : D = S - M) (E : Prop) [Decidable E]
    (hhigh : 2 * B < ‖D‖ → E ∧ ‖D‖ ≤ 2 * ‖S‖) :
    ‖D‖ ^ 4 ≤ 16 * (if E then ‖S‖ ^ 4 else 0) + 8 * B ^ 2 * (‖S‖ ^ 2 + ‖M‖ ^ 2) := by
  rcases lt_or_ge (2 * B) ‖D‖ with ht | ht
  · obtain ⟨he, hs⟩ := hhigh ht
    rw [ite_eq_left he]
    apply (pow_le_pow_left₀ (norm_nonneg _) hs 4).trans
    rw [mul_pow]
    norm_num
    positivity
  · have h2 : ‖D‖ ^ 2 ≤ 2 * (‖S‖ ^ 2 + ‖M‖ ^ 2) := by
      rw [h]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      linarith only [sq_nonneg (‖S‖ - ‖M‖)]
    apply le_add_of_nonneg_of_le (by split <;> positivity)
    have h4 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht 2) h2
      (sq_nonneg _) (sq_nonneg _)
    linarith only [h4]

private theorem integral_high {D M S : AddCircle (1 : ℝ) → ℂ}
    {E : Set (AddCircle (1 : ℝ))} (hE : MeasurableSet E) (B : ℝ) (he : ∀ t, D t = S t - M t)
    (hi : ∀ t, 2 * B < ‖D t‖ → t ∈ E ∧ ‖D t‖ ≤ 2 * ‖S t‖)
    (hc : Continuous S) (hm : MemLp M 2 haarAddCircle)
    (hd : MemLp (fun t => D t ^ 2) 2 haarAddCircle) :
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ 16 * (∫ t in E, ‖S t‖ ^ 4 ∂haarAddCircle) +
      8 * B ^ 2 * ((∫ t, ‖S t‖ ^ 2 ∂haarAddCircle) + ∫ t, ‖M t‖ ^ 2 ∂haarAddCircle) := by
  let F := fun t => ‖S t‖ ^ 4
  have hF : Integrable F haarAddCircle :=
    (hc.norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS : Integrable (fun t => ‖S t‖ ^ 2) haarAddCircle :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM : Integrable (fun t => ‖M t‖ ^ 2) haarAddCircle := hm.norm.integrable_sq
  have hD : Integrable (fun t => ‖D t‖ ^ 4) haarAddCircle := by
    have heq : (fun t => ‖D t‖ ^ 4) = (fun t => ‖D t ^ 2‖ ^ 2) := by
      funext t
      rw [norm_pow, ← pow_mul]
    rw [heq]
    exact hd.norm.integrable_sq
  have h1 := (hF.indicator hE).const_mul 16
  have h2 : Integrable (fun t => 8 * B ^ 2 * (‖S t‖ ^ 2 + ‖M t‖ ^ 2)) haarAddCircle :=
    (hS.add hM).const_mul _
  apply (integral_mono hD (h1.add h2) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_indicator hE, integral_add hS hM]
  · intro t
    exact local_fourth (he t) (t ∈ E) (hi t)

private theorem raw_large {D M S : ℂ} {B L : ℝ} (h : D = S - M)
    (hl : L ≤ B) (hm : ‖M‖ ≤ B) (ht : 2 * B < ‖D‖) : L < ‖S‖ ∧ ‖D‖ ≤ 2 * ‖S‖ := by
  have hh := (congrArg norm h).le.trans (norm_sub_le _ _)
  constructor <;> linarith only [hl, hm, ht, hh]

theorem high_reduction (hψ : Cutoff ψ) (hX : 4096 < X)
    {B : ℝ} (hb : (X : ℝ) ^ (65/96 : ℝ) ≤ B) :
    let D := discrepancy ψ X (pick (order X))
    let M := localModel ψ X (pick (order X))
    let S := positiveFrequencySeries (primeWeights ψ X)
    (∀ t, Short X (pick (order X) t) t → ‖D t‖ ≤ B) →
    (∀ t, ¬ Short X (pick (order X) t) t → ‖M t‖ ≤ B) →
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤
      16 * (∫ t in highMinor ψ X, ‖S t‖ ^ 4 ∂haarAddCircle) +
      8 * B ^ 2 * ((∫ t, ‖S t‖ ^ 2 ∂haarAddCircle) + ∫ t, ‖M t‖ ^ 2 ∂haarAddCircle) := by
  intro D M S hs hl
  have hx : 0 < X := by omega
  have hc : Continuous S := series_continuous (primeWeights_summable hψ hx)
  have hq := order_ge_two hx
  obtain ⟨hsel, hp⟩ := pick_spec (show 0 < order X by omega)
  have hf (i : ℕ × ℕ) : Continuous (localModel ψ X (fun _ => i)) :=
    continuous_const.mul ((series_continuous (weights_flat hψ hx).summable).comp
      (continuous_id.sub continuous_const))
  have hM := memLp_select (majorArcIndices (order X)) (pick (order X))
    (fun t => (hp t).1) (fun i _ => measurableSet_eq_fun hsel measurable_const)
    (fun i => localModel ψ X (fun _ => i)) hf
  have hD := (cell_integrability hψ hx (majorArcIndices (order X))
    (pick (order X)) (fun t => (hp t).1)
    (fun i _ => measurableSet_eq_fun hsel measurable_const)).1
  have he (t) : D t = S t - M t := rfl
  refine integral_high (D := D) (M := M) (S := S) (highMinor_measurable hψ hx) B he ?_ hc hM hD
  intro t ht
  have hb' : 0 ≤ B := (by positivity : 0 ≤ (X : ℝ) ^ (65/96 : ℝ)).trans hb
  have hout : ¬ Short X (pick (order X) t) t :=
    fun h => (not_le_of_gt ht) ((hs t h).trans (by linarith only [hb']))
  have hm' := raw_large (he t) hb (hl t hout) ht
  refine ⟨⟨hm'.1, ?_⟩, hm'.2⟩
  intro i hi h
  exact hout ((short_selected hX hi h) ▸ h)

private theorem absorb {V J x P : ℝ} (hx : 0 < x) (hJ : 0 ≤ J)
    (hp : x ^ (19/8 : ℝ) ≤ P) :
    8 * (V * x ^ (65/96 : ℝ)) ^ 2 * (J * x ^ (1 + 1/48 : ℝ)) ≤
      8 * V ^ 2 * J * P := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, show (19/8 : ℝ) =
    65/96 * (↑(2 : ℕ) : ℝ) + (1 + 1/48) by norm_num,
    Real.rpow_add hx (65/96 * (↑(2 : ℕ) : ℝ)) (1 + 1/48)]
  ring

/-- This implication makes the remaining fourth-moment task independent
of the cell selector. Both the short-arc input and the test are hypotheses. -/
theorem fourth_of_high (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {ε : ℝ} (hε : 0 < ε) (hs : ShortError ψ) (hh : HighFourth ψ ε) : Fourth ψ ε := by
  obtain ⟨A, N, ha⟩ := hh
  obtain ⟨B, U, hb⟩ := hs
  obtain ⟨C, _, hc⟩ := outside_short
  obtain ⟨L, hL, hl⟩ := local_energy
  let V := max 1 (max B C)
  refine ⟨16 * A + 8 * V ^ 2 * (40000 + L), max 4097 (max N U), ?_⟩
  intro X hX
  obtain ⟨hx0, hnu⟩ := max_le_iff.mp hX
  obtain ⟨hn, hu⟩ := max_le_iff.mp hnu
  have hx : 0 < X := by omega
  have hx4 : 4 ≤ X := by omega
  have hx' : 0 < (X : ℝ) := by positivity
  let T := (X : ℝ) ^ (65/96 : ℝ)
  have ht : 0 ≤ T := by unfold T; positivity
  have hT : (X : ℝ) ^ (65/96 : ℝ) ≤ V * T := le_mul_of_one_le_left ht (le_max_left ..)
  have hB : B ≤ V := (le_max_left B C).trans (le_max_right ..)
  have hC : C ≤ V := (le_max_right B C).trans (le_max_right ..)
  have hi := high_reduction hψ (by omega : 4096 < X) hT
    (fun t h => (hb X hu t h).trans (mul_le_mul_of_nonneg_right hB ht))
    (fun t h => (hc ψ hψ hm X hx4 t h).trans (mul_le_mul_of_nonneg_right hC ht))
  apply hi.trans
  rw [add_mul, mul_assoc 16]
  refine add_le_add (mul_le_mul_of_nonneg_left (ha X hn) (by norm_num)) ?_
  have hen := add_le_add (prime_energy hψ hm hx) (hl ψ hψ hm X hx4)
  rw [← add_mul] at hen
  exact (mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ 8 * (V * T) ^ 2)).trans
    (absorb hx' (by positivity) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
      (by linarith)))

end Goldbach19.ArcChoice
