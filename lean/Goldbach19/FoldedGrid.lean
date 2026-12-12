import Goldbach19.SampleGrid

/-! # Folded counts on the actual set of high samples -/

namespace Goldbach19.ArcChoice

open ExtendedModel GoldbachDensityCircle Goldbach19.Additive AddCircle Finset MeasureTheory
open scoped Classical NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X q : ℕ} {δ V P T : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

theorem near_residue (hq : 0 < q) (x : AddCircle (1:ℝ)) :
    ∃ a < q, ‖x - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))‖ = ‖q • x‖ / (q:ℝ) := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  let w := offset (q • x)
  let v : AddCircle (1:ℝ) := ((w/(q:ℝ):ℝ) : AddCircle (1:ℝ))
  have hv : q • (x-v) = 0 := by
    rw [nsmul_sub, sub_eq_zero]
    unfold v
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    exact (offset_coe _).symm
  obtain ⟨a,ha,he⟩ := (AddCircle.nsmul_eq_zero_iff hq).mp hv
  rw [mul_one] at he
  refine ⟨a,ha,?_⟩
  rw [he,sub_sub_cancel]
  have hw : |w| ≤ 1/2 := coordinate_half _ _
  have hb : |w / (q:ℝ)| ≤ |(1:ℝ)|/2 := by
    rw [abs_div,abs_one,abs_of_pos (by positivity : 0 < (q:ℝ))]
    exact (div_le_self (abs_nonneg _) hq').trans hw
  unfold v
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hb, abs_div,
    abs_of_pos (show 0 < (q:ℝ) by positivity), show |w| = ‖q • x‖ from offset_norm _]

noncomputable def foldedSet (X q : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (T : ℝ) :=
  J.filter fun j => ‖q • (t + sample X j)‖ ≤ T

noncomputable def near (X q a : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (T : ℝ) :=
  J.filter fun j => ‖t + sample X j - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))‖ ≤ T/(q:ℝ)

theorem folded_card (hq : 0 < q) :
    (foldedSet X q t J T).card ≤ ∑ a ∈ range q, (near X q a t J T).card := by
  apply le_trans _ (card_biUnion_le (s := range q) (t := fun a => near X q a t J T))
  apply card_le_card
  intro j hj
  obtain ⟨hj,hw⟩ := mem_filter.mp hj
  obtain ⟨a,ha,he⟩ := near_residue hq (t + sample X j)
  exact mem_biUnion.mpr ⟨a,mem_range.mpr ha,
    mem_filter.mpr ⟨hj,he.le.trans (div_le_div_of_nonneg_right hw (by positivity))⟩⟩

/-- All shifts and all positive moduli up to the sample size are allowed.
The bound counts nearby residue classes with multiplicity. -/
theorem Block.all_residues (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
      (V P : ℝ), 0 < X → Block ψ X δ t J V P →
      ∀ (q : ℕ) (T : ℝ), 0 < q → q ≤ 4*X → 0 ≤ T →
      let Y := 4*(X:ℝ)
      (∑ a ∈ range q, ((near X q a t J T).card : ℝ)) * V^2 ≤
        C * Y * ((q:ℝ) + Y*T) * Real.log (3*Y)^4 := by
  obtain ⟨K,hK⟩ := hreg.exists_lipschitzOnWith (by simp) (convex_Icc 0 1) isCompact_Icc
  obtain ⟨A,hA,g⟩ := sample_grid hg
  let B := 16*(K:ℝ)^2 * Real.exp 4 ^2
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B*A + 1, by positivity, ?_⟩
  intro X δ t J V P hx h q T hq hqX ht
  let _ : NeZero q := ⟨hq.ne'⟩
  let Y := 4*(X:ℝ)
  have hy : 0 < Y := by unfold Y; positivity
  have hY : 4 ≤ Y := by unfold Y; linarith [show 1 ≤ (X:ℝ) by exact_mod_cast hx]
  have hqY : (q:ℝ) ≤ Y := by unfold Y; exact_mod_cast hqX
  let s (a : ℕ) := near X q a t J T
  let x (a j : ℕ) := t + sample X j - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))
  have hs (a : ℕ) (_ : a ∈ range q) (j : ℕ) (hj : j ∈ s a) :
      ‖x a j‖ ≤ T/(q:ℝ) := (mem_filter.mp hj).2
  have hd (a : ℕ) (_ : a ∈ range q) (i : ℕ) (hi : i ∈ s a)
      (j : ℕ) (hj : j ∈ s a) (hne : i ≠ j) : 1/Y ≤ dist (x a i) (x a j) := by
    unfold x
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
    exact h.separated (mem_filter.mp hi).1 (mem_filter.mp hj).1 hne
  have he := g q Y (T/(q:ℝ)) hY hqY (by positivity) s x hs hd
  calc
    _ = ∑ a ∈ range q, ∑ _j ∈ s a, V^2 := by
      simp only [s,sum_const,nsmul_eq_mul,sum_mul]
    _ ≤ B/Y * ∑ a ∈ range q, ∑ j ∈ s a,
        ∫ z, deviationEnergy Y q a (x a j) z ∂haarAddCircle := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [mul_sum]
      exact sum_le_sum fun j hj =>
        block_point hψ hK hx rfl h hqX (mem_range.mp ha) (mem_filter.mp hj).1
    _ ≤ B/Y * (A * q * Y^2 * (1 + Y*(T/(q:ℝ))) * Real.log (3*Y)^4) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = B*A * Y * ((q:ℝ) + Y*T) * Real.log (3*Y)^4 := by field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hy.le)
        (by positivity)) (by positivity)

/-- Folded count on a single common translate. No counting hypothesis is used. -/
theorem Block.folded (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
      (V P : ℝ), 0 < X → Block ψ X δ t J V P →
      ∀ (q : ℕ) (T : ℝ), 0 < q → q ≤ 4*X → 0 ≤ T →
      let Y := 4*(X:ℝ)
      ((foldedSet X q t J T).card : ℝ) * V^2 ≤
        C * Y * ((q:ℝ) + Y*T) * Real.log (3*Y)^4 := by
  obtain ⟨C,hC,h⟩ := Block.all_residues hg hψ hreg
  refine ⟨C,hC,?_⟩
  intro X δ t J V P hx hb q T hq hqX ht
  refine le_trans ?_ (h X δ t J V P hx hb q T hq hqX ht)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast folded_card (X := X) (t := t) (J := J) (T := T) hq

end Goldbach19.ArcChoice
