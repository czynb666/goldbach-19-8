import Goldbach19.PrimeEnergy
import Goldbach19.TwoBounds

/-!
# A sufficient alternative to estimating the mixed integral directly

It suffices to control the discrepancy pointwise on short arcs and to
prove its fourth moment. The pointwise requirement is only imposed at
the selected centre when q ≤ X^(1/3) and q |β| ≤ X^(-2/3).
-/

namespace Goldbach19.ArcChoice

open AddCircle Finset MeasureTheory GoldbachDensity GoldbachDensityCircle ExtendedModel

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Pointwise multiplication costs a fourth power of D and the ordinary
second power of S, provided one of D and M is small. -/
theorem mixed_point {M D S : ℂ} {B : ℝ} (hb : 0 ≤ B) (he : S = D + M)
    (h : ‖M‖ ≤ B ∨ ‖D‖ ≤ B) :
    ‖M * D‖ ^ 2 ≤ 2 * (‖D‖ ^ 4 + B ^ 2 * ‖S‖ ^ 2) := by
  have hmul : ‖M * D‖ ≤ ‖D‖ ^ 2 + B * ‖S‖ := by
    rw [norm_mul]
    by_cases hle : ‖M‖ ≤ ‖D‖
    · rw [sq]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        (mul_nonneg hb (norm_nonneg _))
    have hd : ‖D‖ ≤ B := h.elim (fun hm => (le_of_not_ge hle).trans hm) id
    have hm : ‖M‖ ≤ ‖S‖ + ‖D‖ := by
      rw [show M = S - D by rw [he]; ring]
      exact norm_sub_le _ _
    nlinarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg D),
      mul_le_mul_of_nonneg_right hd (norm_nonneg S)]
  apply (pow_le_pow_left₀ (norm_nonneg _) hmul 2).trans
  linarith only [sq_nonneg (‖D‖ ^ 2 - B * ‖S‖)]

variable {ψ : ℝ → ℝ} {X : ℕ}

private theorem integral_step {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g h : α → ℝ) (B R : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hr : (∫ t, h t ∂μ) ≤ R)
    (hp : ∀ t, f t ≤ 2 * (g t + B ^ 2 * h t)) :
    (∫ t, f t ∂μ) ≤ 2 * ((∫ t, g t ∂μ) + B ^ 2 * R) := by
  have hb : Integrable (fun t => B ^ 2 * h t) μ := hh.const_mul _
  calc
    _ ≤ ∫ t, 2 * (g t + B ^ 2 * h t) ∂μ := integral_mono hf ((hg.add hb).const_mul 2) hp
    _ = 2 * ((∫ t, g t ∂μ) + B ^ 2 * (∫ t, h t ∂μ)) := by
      rw [integral_const_mul, integral_add hg hb, integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hr (sq_nonneg _))) (by norm_num)

private theorem mixed_integral {M D S : AddCircle (1 : ℝ) → ℂ} {B R : ℝ}
    (hB : 0 ≤ B) (he : ∀ t, S t = D t + M t)
    (h : ∀ t, ‖M t‖ ≤ B ∨ ‖D t‖ ≤ B)
    (hd : MemLp (fun t => D t ^ 2) 2 haarAddCircle)
    (hi : MemLp (fun t => M t * D t) 2 haarAddCircle)
    (hs' : MemLp S 2 haarAddCircle)
    (hr : (∫ t, ‖S t‖ ^ 2 ∂haarAddCircle) ≤ R) :
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤
      2 * ((∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) + B ^ 2 * R) := by
  have hD : Integrable (fun t => ‖D t‖ ^ 4) haarAddCircle := by
    have heq : (fun t => ‖D t‖ ^ 4) = (fun t => ‖D t ^ 2‖ ^ 2) := by
      funext t
      rw [norm_pow, ← pow_mul]
    rw [heq]
    exact hd.norm.integrable_sq
  have hI : Integrable (fun t => ‖M t * D t‖ ^ 2) haarAddCircle := hi.norm.integrable_sq
  have hs : Integrable (fun t => ‖S t‖ ^ 2) haarAddCircle := hs'.norm.integrable_sq
  exact integral_step _ _ _ B R hI hD hs hr fun t => mixed_point hB (he t) (h t)

theorem finite_mixed (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hx : 0 < X)
    {B : ℝ} (hB : 0 ≤ B) :
    let D := discrepancy ψ X (pick (order X))
    let M := localModel ψ X (pick (order X))
    (∀ t, ‖M t‖ ≤ B ∨ ‖D t‖ ≤ B) →
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤
      2 * ((∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) + B ^ 2 * (40000 * (X : ℝ) ^ (1 + 1/48 : ℝ))) := by
  intro D M h
  let S := positiveFrequencySeries (primeWeights ψ X)
  have hS : MemLp S 2 haarAddCircle :=
    (series_continuous (primeWeights_summable hψ hx)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq := order_ge_two hx
  obtain ⟨hsel, hp⟩ := pick_spec (show 0 < order X by omega)
  obtain ⟨hd, hi, _⟩ := cell_integrability hψ hx (majorArcIndices (order X))
    (pick (order X)) (fun t => (hp t).1)
    (fun i _ => measurableSet_eq_fun hsel measurable_const)
  have he (t) : S t = D t + M t := (sub_add_cancel (S t) (M t)).symm
  exact mixed_integral hB he h hd hi hS (prime_energy hψ hm hx)

/-- The new local condition on a label and its actual displacement. -/
def Short (X : ℕ) (j : ℕ × ℕ) (t : AddCircle (1 : ℝ)) : Prop :=
  (j.1 : ℝ) ≤ (X : ℝ) ^ (1/3 : ℝ) ∧ cost j t ≤ (X : ℝ) ^ (-2/3 : ℝ)

private theorem kernel_outside (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hx : 0 < X)
    {j : ℕ × ℕ} {t : AddCircle (1 : ℝ)} (hout : ¬ Short X j t) :
    ‖positiveFrequencySeries (weights ψ X) (t - (arcCenter j : AddCircle (1 : ℝ)))‖ ≤
      4 * (j.1 : ℝ) * (X : ℝ) ^ (2/3 : ℝ) := by
  have hx' : 0 < (X : ℝ) := by positivity
  by_cases hq : (j.1 : ℝ) ≤ (X : ℝ) ^ (1/3 : ℝ)
  · have hc : (X : ℝ) ^ (-2/3 : ℝ) < cost j t := lt_of_not_ge (fun h => hout ⟨hq, h⟩)
    have he : t - (arcCenter j : AddCircle (1 : ℝ)) =
        (arcCoordinate j t : AddCircle (1 : ℝ)) := by
      have h := lift_arcCoordinate j t
      rw [AddCircle.coe_add] at h
      exact sub_eq_of_eq_add h.symm
    rw [he]
    have ht := kernel_decay hψ hm hx (coordinate_half j t)
    have hc' : 1 < (j.1 : ℝ) * |arcCoordinate j t| * (X : ℝ) ^ (2/3 : ℝ) := by
      rw [show (-2/3 : ℝ) = -(2/3 : ℝ) by norm_num, Real.rpow_neg hx'.le, ← one_div] at hc
      exact (div_lt_iff₀ (by positivity : 0 < (X : ℝ) ^ (2/3 : ℝ))).mp hc
    have hd : 0 < |arcCoordinate j t| := pos_of_mul_pos_right
      (show 0 < cost j t from (by positivity : 0 < (X : ℝ) ^ (-2/3 : ℝ)).trans hc)
      (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_left _ hd
    linarith only [ht, hc']
  · apply (kernel_size hψ hm hx _).trans
    have he : (X : ℝ) ^ (1/3 : ℝ) * (X : ℝ) ^ (2/3 : ℝ) = X := by
      rw [← Real.rpow_add hx']
      norm_num
    linarith only [he, mul_le_mul_of_nonneg_right (le_of_not_ge hq)
      (by positivity : 0 ≤ (X : ℝ) ^ (2/3 : ℝ))]

/-- Away from the short arcs an upper bound for M is automatic. -/
theorem outside_short :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
      ∀ X : ℕ, 4 ≤ X → ∀ t, ¬ Short X (pick (order X) t) t →
        ‖localModel ψ X (pick (order X)) t‖ ≤ C * (X : ℝ) ^ (65/96 : ℝ) := by
  obtain ⟨C, hC, hφ⟩ := totient_ratio_bound (by norm_num : (0 : ℝ) < 1/96)
  refine ⟨4*C, by positivity, ?_⟩
  intro ψ hψ hm X hX t hout
  have hx : 0 < X := by omega
  have hx4 : 4 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := by positivity
  let j := pick (order X) t
  have hq := order_ge_two hx
  obtain ⟨hj, hjq, _⟩ := mem_majorArcIndices.mp ((pick_spec
    (show 0 < order X by omega)).2 t).1
  have hle : (j.1 : ℝ) ≤ X := by
    apply le_trans (Nat.cast_le.mpr hjq)
    apply le_trans (Nat.floor_le (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_iff.mpr ⟨hx'.le, by nlinarith⟩)
  have hratio : (j.1 : ℝ) / j.1.totient ≤ C * (X : ℝ) ^ (1/96 : ℝ) :=
    (hφ j.1 hj).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle (by norm_num)) hC.le)
  rw [localModel, norm_mul, norm_div, Complex.norm_natCast]
  apply (mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le j.1)
    (Nat.cast_nonneg _)) (kernel_outside hψ hm hx hout)
    (norm_nonneg _) (by positivity)).trans
  calc
    _ = 4 * ((j.1 : ℝ) / j.1.totient) * (X : ℝ) ^ (2/3 : ℝ) := by
      dsimp only [j]
      ring
    _ ≤ 4 * (C * (X : ℝ) ^ (1/96 : ℝ)) * (X : ℝ) ^ (2/3 : ℝ) := by gcongr
    _ = _ := by
      rw [show (65/96 : ℝ) = 1/96 + 2/3 by norm_num, Real.rpow_add hx']
      ring

/-- The central fourth-moment estimate still to be proved. -/
def Fourth (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let D := discrepancy ψ X (pick (order X))
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ A * (X : ℝ) ^ (19 / 8 + ε)

/-- A sufficient local input in place of the mixed integral. The statement
only asks for the bound on points where the selected label is short. -/
def ShortError (ψ : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t, Short X (pick (order X) t) t →
    ‖discrepancy ψ X (pick (order X)) t‖ ≤ B * (X : ℝ) ^ (65/96 : ℝ)

theorem two_of_short (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {ε : ℝ} (hε : 0 < ε) (hf : Fourth ψ ε) (hs : ShortError ψ) : TwoBounds ψ ε := by
  obtain ⟨A, N, ha⟩ := hf
  obtain ⟨B, U, hb⟩ := hs
  obtain ⟨C, hC, hc⟩ := outside_short
  let V := max B C
  let K := 2 * (A + V ^ 2 * 40000)
  refine ⟨max A K, max 4 (max N U), ?_⟩
  intro X hX
  obtain ⟨hx4, hnu⟩ := max_le_iff.mp hX
  obtain ⟨hn, hu⟩ := max_le_iff.mp hnu
  have hx : 0 < X := by omega
  have hx' : 0 < (X : ℝ) := by positivity
  have hv : 0 < V := hC.trans_le (le_max_right ..)
  let P := (X : ℝ) ^ (19 / 8 + ε)
  have hp : 0 ≤ P := by unfold P; positivity
  have h4 := ha X hn
  refine ⟨h4.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp), ?_⟩
  have hi := finite_mixed hψ hm hx (show 0 ≤ V * (X : ℝ) ^ (65/96 : ℝ) by positivity)
    (fun t => by
      by_cases h : Short X (pick (order X) t) t
      · exact Or.inr ((hb X hu t h).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
      · exact Or.inl ((hc ψ hψ hm X hx4 t h).trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))
  have hb' : (V * (X : ℝ) ^ (65/96 : ℝ)) ^ 2 *
      (40000 * (X : ℝ) ^ (1 + 1/48 : ℝ)) ≤ V ^ 2 * 40000 * P := by
    have hpow : (X : ℝ) ^ (19/8 : ℝ) ≤ P :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le, show (19/8 : ℝ) =
      65/96 * (↑(2 : ℕ) : ℝ) + (1 + 1/48) by norm_num, Real.rpow_add hx' (65/96 * (↑(2 : ℕ) : ℝ)) (1 + 1/48)]
    ring
  apply hi.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A K) hp)
  unfold K
  rw [mul_assoc 2, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h4 hb') (by norm_num)

end Goldbach19.ArcChoice
