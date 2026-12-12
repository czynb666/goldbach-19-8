import Goldbach19.OrbitPairs
import Goldbach19.Multipliers

/-! # Summing simultaneous returns on the original high samples

The two factors in the row bound come respectively from the determinant
estimate for one point and the folded estimate for the original samples.
The folded estimate applies even when the common denominator is not reduced. -/

namespace Goldbach19.Collision

open AddCircle Finset ArcChoice Multiplier

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem count_filter {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ((S.filter p).card:ℝ) = ∑ a ∈ S, if p a then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Change the order of the four indices without identifying equal points. -/
theorem relation_sum {ι : Type} (J : Finset ι) (S : Finset ℕ) (θ : ι → AddCircle (1:ℝ))
    (Z : ℝ) :
    (∑ p ∈ J ×ˢ S, (((J ×ˢ S).filter (fun q =>
        ‖p.2 • θ p.1 - q.2 • θ q.1‖ ≤ 1/(8*Z))).card : ℝ)) =
      ∑ i ∈ J, ∑ j ∈ J, ((relations S (θ i) (θ j) Z).card:ℝ) := by
  simp only [relations,count_filter,sum_product]
  exact sum_congr rfl fun i _ => sum_comm

variable {X : ℕ} {V P δ : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

/-- Number of possible partners of one point at a specified denominator,
including nonprimitive labels. -/
noncomputable def partnerBound (X : ℕ) (δ V U R : ℝ) : ℝ :=
  (U+4*(X:ℝ)*R) / (V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ))))

noncomputable def returnBound (X : ℕ) (δ V U R : ℝ) : ℝ :=
  (10*U*R + 4*partnerBound X δ V U R) * partnerBound X δ V U R

theorem return_swap (X : ℕ) (J : Finset ℕ) (t x : AddCircle (1:ℝ))
    {U R : ℝ} (hu : 0 < U) :
    (∑ j ∈ J, ((returns x (t + sample X j) U R).card:ℝ)) =
      ∑ z ∈ hits x U R, ((foldedSet X z t J R).card:ℝ) := by
  have h (j : ℕ) : returns x (t + sample X j) U R =
      (hits x U R).filter (fun z => ‖z • (t + sample X j)‖ ≤ R) := by
    ext z
    rw [mem_returns hu.le, mem_filter, mem_hits hu]
    tauto
  simp only [h,foldedSet,count_filter]
  exact sum_comm

theorem partner_bound (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    {U R : ℝ} (hr : 0 < R) (hl : U ≤ 4*(X:ℝ))
    {z : ℕ} (hz : 0 < z) (hz' : (z:ℝ) ≤ U) :
    ((foldedSet X z t J R).card:ℝ) ≤ partnerBound X δ V U R := by
  have hz'' : z ≤ 4*X := by exact_mod_cast hz'.trans hl
  have h := hc.2.2.2.2 z R hz hz'' hr.le
  dsimp only at h
  unfold partnerBound
  rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [mul_comm (U + _)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hz' _) (by positivity)

theorem return_row (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    {i : ℕ} (hi : i ∈ J) {U R : ℝ} (hu : 0 < U) (hr : 0 < R) (hl : U ≤ 4*(X:ℝ)) :
    (∑ j ∈ J, ((returns (t + sample X i) (t + sample X j) U R).card:ℝ)) ≤
      returnBound X δ V U R := by
  have he := critical_multipliers hx hv hc hi hu hr hl
  rw [show 4*(U + 4*(X:ℝ)*R) / (V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ)))) =
      4*partnerBound X δ V U R by unfold partnerBound; rw [mul_div_assoc]] at he
  rw [return_swap _ _ _ _ hu]
  let S := hits (t + sample X i) U R
  calc
    _ ≤ ∑ _z ∈ S, partnerBound X δ V U R := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hz,hz',_⟩ := (mem_hits hu z).mp hz
      exact partner_bound hx hv hc hr hl hz hz'
    _ = (S.card:ℝ) * partnerBound X δ V U R := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by unfold partnerBound; positivity)

end Goldbach19.Collision
