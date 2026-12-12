import Mathlib

/-! # Selecting a graph with a vertex-dependent degree gain

The index `i` fixes the graph, and `j` fixes a cell pair. The count `d i j`
already sums over labels, so the support charge `n j ^ 2` is paid only once.
`T` denotes the common scale of the two moment bounds on `C`.
-/

namespace Goldbach19.LiftGraph

open Finset

variable {ι κ : Type*}

noncomputable def graphWeight (S V x : ℝ) : ℝ := 1 + S * Real.sqrt (x / V)

lemma one_le_graphWeight {S : ℝ} (hS : 0 ≤ S) (V x : ℝ) : 1 ≤ graphWeight S V x :=
  le_add_of_nonneg_right (mul_nonneg hS (Real.sqrt_nonneg _))

theorem graphWeight_sum (I : Finset ι) (v C : ι → ℝ) {S T V : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hV : 0 < V)
    (hv : ∀ i ∈ I, 0 ≤ v i) (hsum : ∑ i ∈ I, v i ≤ V)
    (hC : ∑ i ∈ I, C i ≤ S * T) (hC2 : ∑ i ∈ I, C i ^ 2 ≤ T ^ 2) :
    ∑ i ∈ I, graphWeight S V (v i) * C i ≤ 2 * S * T := by
  have hnorm : (∑ i ∈ I, Real.sqrt (v i / V) ^ 2) ≤ 1 := by
    calc
      _ = (∑ i ∈ I, v i) / V := by
        rw [sum_div]
        exact sum_congr rfl fun i hi => Real.sq_sqrt (div_nonneg (hv i hi) hV.le)
      _ ≤ 1 := (div_le_one₀ hV).mpr hsum
  have hmix : (∑ i ∈ I, Real.sqrt (v i / V) * C i) ≤ T := by
    refine le_of_sq_le_sq ?_ hT
    calc
      _ ≤ (∑ i ∈ I, Real.sqrt (v i / V) ^ 2) * ∑ i ∈ I, C i ^ 2 :=
        sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (v i / V)) C
      _ ≤ 1 * T ^ 2 := mul_le_mul hnorm hC2 (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = T ^ 2 := one_mul _
  calc
    _ = (∑ i ∈ I, C i) + S * ∑ i ∈ I, Real.sqrt (v i / V) * C i := by
      simp only [graphWeight, add_mul, one_mul, mul_assoc, sum_add_distrib, mul_sum]
    _ ≤ S * T + S * T := add_le_add hC (mul_le_mul_of_nonneg_left hmix hS)
    _ = 2 * S * T := by ring

/-- Discount each graph's diagonal loss before using its total budget. -/
theorem weighted_square_error (I : Finset ι) (J : Finset κ) (w E err : ι → ℝ)
    (d : ι → κ → ℝ) {B : ℝ} (hw : ∀ i ∈ I, 1 ≤ w i)
    (herr : ∀ i ∈ I, 0 ≤ err i) (htotal : ∑ i ∈ I, err i ≤ B)
    (hsq : ∀ i ∈ I, ∑ j ∈ J, d i j ^ 2 ≤ E i + err i) :
    (∑ i ∈ I, (∑ j ∈ J, d i j ^ 2) / w i) ≤ (∑ i ∈ I, E i / w i) + B := by
  refine le_trans ?_ (add_le_add le_rfl htotal)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ (E i + err i) / w i := div_le_div_of_nonneg_right (hsq i hi) (zero_le_one.trans (hw i hi))
    _ ≤ E i / w i + err i := by
      rw [add_div]
      exact add_le_add le_rfl (div_le_self (herr i hi) (hw i hi))

/-- Cauchy on the occupied cell pairs, then on the graphs with reciprocal weights. -/
theorem weighted_edges (I : Finset ι) (J : Finset κ) (w C E : ι → ℝ)
    (n : κ → ℝ) (d : ι → κ → ℝ) {A B R : ℝ}
    (hA : 0 < A) (hR : 0 ≤ R) (hw : ∀ i ∈ I, 0 < w i)
    (hd : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ d i j)
    (hsupp : ∀ i ∈ I, ∑ j ∈ J with 0 < d i j, n j ^ 2 ≤ C i)
    (hcost : ∑ i ∈ I, w i * C i ≤ A)
    (hsq : (∑ i ∈ I, (∑ j ∈ J, d i j ^ 2) / w i) ≤ (∑ i ∈ I, E i / w i) + B)
    (hpair : R ≤ ∑ i ∈ I, ∑ j ∈ J, n j * d i j) :
    R ^ 2 / A - B ≤ ∑ i ∈ I, E i / w i := by
  have hC (i : ι) (hi : i ∈ I) : 0 ≤ C i :=
    le_trans (sum_nonneg fun j _ => sq_nonneg (n j)) (hsupp i hi)
  have hg (i : ι) (hi : i ∈ I) : 0 ≤ (∑ j ∈ J, d i j ^ 2) / w i :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hw i hi).le
  have hrow (i : ι) (hi : i ∈ I) :
      (∑ j ∈ J, n j * d i j) ^ 2 ≤ w i * C i * ((∑ j ∈ J, d i j ^ 2) / w i) := by
    let K := J.filter fun j => 0 < d i j
    have hsub : K ⊆ J := filter_subset _ _
    have heq : (∑ j ∈ K, n j * d i j) = ∑ j ∈ J, n j * d i j := by
      refine sum_subset hsub fun j hj hk => ?_
      have hz : d i j = 0 := le_antisymm
        (le_of_not_gt fun hp => hk (mem_filter.mpr ⟨hj, hp⟩)) (hd i hi j hj)
      rw [hz, mul_zero]
    have hK : (∑ j ∈ K, d i j ^ 2) ≤ ∑ j ∈ J, d i j ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    calc
      _ = (∑ j ∈ K, n j * d i j) ^ 2 := by rw [heq]
      _ ≤ (∑ j ∈ K, n j ^ 2) * ∑ j ∈ K, d i j ^ 2 := sum_mul_sq_le_sq_mul_sq K n (d i)
      _ ≤ C i * ∑ j ∈ J, d i j ^ 2 :=
        mul_le_mul (hsupp i hi) hK (sum_nonneg fun _ _ => sq_nonneg _) (hC i hi)
      _ = w i * C i * ((∑ j ∈ J, d i j ^ 2) / w i) := by
        rw [mul_comm (w i) (C i), mul_assoc (C i), mul_div_cancel₀ _ (hw i hi).ne']
  rw [sub_le_iff_le_add, div_le_iff₀' hA]
  calc
    R ^ 2 ≤ (∑ i ∈ I, ∑ j ∈ J, n j * d i j) ^ 2 := pow_le_pow_left₀ hR hpair 2
    _ ≤ (∑ i ∈ I, w i * C i) * ∑ i ∈ I, (∑ j ∈ J, d i j ^ 2) / w i :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul I
        (fun i hi => mul_nonneg (hw i hi).le (hC i hi)) hg hrow
    _ ≤ A * ((∑ i ∈ I, E i / w i) + B) := mul_le_mul hcost hsq (sum_nonneg hg) hA.le

/-- A single nonempty graph attains the degree threshold with its own weight. -/
theorem select_graph (I : Finset ι) (J : Finset κ) (v C E : ι → ℝ)
    (n : κ → ℝ) (d : ι → κ → ℝ) {S T V μ R : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hV : 0 < V) (hR : 0 < R)
    (hv : ∀ i ∈ I, 0 ≤ v i) (hsum : ∑ i ∈ I, v i ≤ V)
    (hzero : ∀ i ∈ I, v i = 0 → E i = 0)
    (hC : ∑ i ∈ I, C i ≤ S * T) (hC2 : ∑ i ∈ I, C i ^ 2 ≤ T ^ 2)
    (hd : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ d i j)
    (hsupp : ∀ i ∈ I, ∑ j ∈ J with 0 < d i j, n j ^ 2 ≤ C i)
    (hsq : (∑ i ∈ I, (∑ j ∈ J, d i j ^ 2) / graphWeight S V (v i)) ≤
      (∑ i ∈ I, E i / graphWeight S V (v i)) + 3 * μ * S * V)
    (hpair : R ≤ ∑ i ∈ I, ∑ j ∈ J, n j * d i j)
    (hlarge : 24 * μ * S ≤ R ^ 2 / (4 * S * T * V)) :
    ∃ i ∈ I, 0 < v i ∧
      R ^ 2 / (4 * S * T * V) * (1 + S * Real.sqrt (v i / V)) ≤ E i / v i := by
  let w := fun i => graphWeight S V (v i)
  let Dstar := R ^ 2 / (4 * S * T * V)
  have hw (i : ι) (_ : i ∈ I) : 0 < w i := zero_lt_one.trans_le (one_le_graphWeight hS.le V (v i))
  have hcost := graphWeight_sum I v C hS.le hT.le hV hv hsum hC hC2
  have hE := weighted_edges I J w C E n d (show 0 < 2 * S * T by positivity)
    hR.le hw hd hsupp hcost hsq hpair
  have hD : 0 < Dstar := by unfold Dstar; positivity
  have hscale : R ^ 2 / (2 * S * T) = 2 * Dstar * V := by
    apply (div_eq_iff (show 2 * S * T ≠ 0 by positivity)).mpr
    calc
      R ^ 2 = Dstar * (4 * S * T * V) :=
        (div_mul_cancel₀ (R ^ 2) (show 4 * S * T * V ≠ 0 by positivity)).symm
      _ = 2 * Dstar * V * (2 * S * T) := by ring
  have hsel : (∑ i ∈ I, Dstar * v i) < ∑ i ∈ I, E i / w i := by
    rw [← mul_sum]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum hD.le) (lt_of_lt_of_le ?_ hE)
    rw [hscale]
    change 24 * μ * S ≤ Dstar at hlarge
    linarith only [mul_le_mul_of_nonneg_right hlarge hV.le, mul_pos hD hV]
  obtain ⟨i, hi, hgt⟩ := exists_lt_of_sum_lt hsel
  have hvi : 0 < v i := by
    by_contra! hneg
    have hz := le_antisymm hneg (hv i hi)
    rw [hzero i hi hz, hz, mul_zero, zero_div] at hgt
    exact lt_irrefl _ hgt
  refine ⟨i, hi, hvi, ?_⟩
  change Dstar * w i ≤ E i / v i
  rw [le_div_iff₀ hvi, mul_right_comm Dstar]
  exact ((lt_div_iff₀ (hw i hi)).mp hgt).le

end Goldbach19.LiftGraph
