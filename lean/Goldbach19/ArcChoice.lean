import Goldbach19.FiniteCells

/-!
# A measurable choice of reduced fractions

Among all reduced a/q of order Q, minimize q times the absolute circular
displacement. Among minimizers take the least signed displacement.
The estimates below use only the minimum and rational separation.
-/

namespace Goldbach19.ArcChoice

open GoldbachDensityCircle AddCircle Finset MeasureTheory
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def cost (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) : ℝ :=
  (i.1 : ℝ) * |arcCoordinate i x|

/-- The signed displacement resolves a tie at a mediant in favour of
the centre on the right. -/
def Preferred (Q : ℕ) (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) : Prop :=
  i ∈ majorArcIndices Q ∧ ∀ j ∈ majorArcIndices Q, cost i x < cost j x ∨
    (cost i x = cost j x ∧ arcCoordinate i x ≤ arcCoordinate j x)

theorem preferred_exists {Q : ℕ} (hQ : 0 < Q) (x : AddCircle (1 : ℝ)) :
    ∃ i, Preferred Q i x := by
  have h1 : (1, 0) ∈ majorArcIndices Q := mem_majorArcIndices.mpr ⟨by decide, hQ,
    by decide, by decide⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image (majorArcIndices Q) (fun j => cost j x) ⟨_, h1⟩
  let candidates := (majorArcIndices Q).filter fun j => cost j x = cost a x
  have ha' : a ∈ candidates := mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨i, hi, htie⟩ := exists_min_image candidates (fun j => arcCoordinate j x) ⟨a, ha'⟩
  obtain ⟨hiQ, hic⟩ := mem_filter.mp hi
  refine ⟨i, hiQ, ?_⟩
  intro j hj
  rcases (hmin j hj).lt_or_eq with hlt | heq
  · exact Or.inl (hic.trans_lt hlt)
  · exact Or.inr ⟨hic.trans heq, htie j (mem_filter.mpr ⟨hj, heq.symm⟩)⟩

theorem measurable_preferred (Q : ℕ) (i : ℕ × ℕ) :
    MeasurableSet {x | Preferred Q i x} := by
  have hc (j : ℕ × ℕ) : Measurable (cost j) :=
    measurable_const.mul (measurable_arcCoordinate j).abs
  simp only [Preferred, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  apply (MeasurableSet.const _).inter
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_lt (hc i) (hc j)).union
    ((measurableSet_eq_fun (hc i) (hc j)).inter
      (measurableSet_le (measurable_arcCoordinate i) (measurable_arcCoordinate j)))

/-- Choose the first preferred label in a fixed enumeration of pairs. -/
theorem measurable_choice {Q : ℕ} (hQ : 0 < Q) :
    ∃ pick : AddCircle (1 : ℝ) → ℕ × ℕ,
      Measurable pick ∧ ∀ t, Preferred Q (pick t) t := by
  let p := fun k t => Preferred Q (Nat.unpair k) t
  have hp (t) : ∃ k, p k t := by
    obtain ⟨⟨q, a⟩, h⟩ := preferred_exists hQ t
    exact ⟨Nat.pair q a, by simpa only [p, Nat.unpair_pair]⟩
  refine ⟨fun t => Nat.unpair (Nat.find (hp t)), ?_, fun t => Nat.find_spec (hp t)⟩
  exact Measurable.find (f := fun k _ => Nat.unpair k) (p := p)
    (fun _ => measurable_const) (fun k => measurable_preferred Q (Nat.unpair k)) hp

variable {Q : ℕ} {i : ℕ × ℕ} {x : AddCircle (1 : ℝ)}

theorem Preferred.min (h : Preferred Q i x) (j) (hj : j ∈ majorArcIndices Q) :
    cost i x ≤ cost j x :=
  (h.2 j hj).elim (fun hlt => hlt.le) (fun he => he.1.le)

/-- Uniform upper bound for the chosen centre. -/
theorem Preferred.upper (h : Preferred Q i x) (hQ : 2 ≤ Q) :
    cost i x ≤ 1 / ((Q : ℝ) + 1) := by
  obtain ⟨j, hj, β, hβ, hb⟩ := exists_rational_arc_approximation x Q (by omega)
  have hj' : 1 ≤ (j.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hj).1
  have hQ' : 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hjp : 0 < (j.1 : ℝ) := by linarith
  have hhalf : |β| < 1 / 2 :=
    hb.trans_lt (one_div_lt_one_div_of_lt (by norm_num) (by nlinarith))
  apply (h.min j hj).trans
  rw [cost, arcCoordinate_of_lift hhalf hβ]
  apply (mul_le_mul_of_nonneg_left hb hjp.le).trans
  exact le_of_eq (by field_simp)

/-- Any distinct centre is outside the open inner arc of radius 1/(2qQ). -/
theorem Preferred.other (h : Preferred Q i x) (hQ : 0 < Q)
    (j : ℕ × ℕ) (hj : j ∈ majorArcIndices Q) (hne : j ≠ i) :
    1 / (2 * (Q : ℝ)) ≤ cost j x := by
  by_contra! hsmall
  have hsep : 2 * cost j x * (Q : ℝ) < 1 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * (Q : ℝ))).mp hsmall]
  have hb (k : ℕ × ℕ) (hk : k ∈ majorArcIndices Q) (hkj : cost k x ≤ cost j x) :
      |arcCoordinate k x| ≤ arcWidth 1 (cost j x) k.1 := by
    have hk' : 0 < (k.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hk).1
    rw [arcWidth, mul_one, le_div_iff₀ hk', mul_comm]
    exact hkj
  exact hne (unique_arc_of_equal_lifts zero_lt_one (by unfold cost; positivity)
    hsep hj h.1 (hb j hj le_rfl) (hb i h.1 (h.min j hj))
    ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))

open ExtendedModel

/-- A single function of Q, fixed independently of the cutoff and the prime sum.
The zero order branch is unused at positive integer scales. -/
noncomputable def pick (Q : ℕ) : AddCircle (1 : ℝ) → ℕ × ℕ :=
  if hQ : 0 < Q then (measurable_choice hQ).choose else fun _ => (1, 0)

theorem pick_spec (hQ : 0 < Q) :
    Measurable (pick Q) ∧ ∀ t, Preferred Q (pick Q t) t := by
  rw [pick, dite_eq_left hQ]
  exact (measurable_choice hQ).choose_spec

theorem order_ge_two {X : ℕ} (hX : 0 < X) : 2 ≤ order X := by
  apply Nat.le_floor
  apply Real.le_sqrt_of_sq_le
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  push_cast
  linarith

/-- Both geometric estimates at the scale Y = 4X. -/
theorem widths {X : ℕ} (hX : 0 < X) (t : AddCircle (1 : ℝ)) :
    let Q := order X
    cost (pick Q t) t ≤ 1 / Real.sqrt (4 * (X : ℝ)) ∧
    ∀ j ∈ majorArcIndices Q, j ≠ pick Q t → 1 / (2 * (Q : ℝ)) ≤ cost j t := by
  have hQ := order_ge_two hX
  have hp : 0 < order X := by omega
  have h := (pick_spec hp).2 t
  exact ⟨(h.upper hQ).trans (one_div_le_one_div_of_le (by positivity)
    (Nat.lt_floor_add_one _).le), h.other hp⟩

/-- The analytic problem on this fixed partition. All three integral
bounds are hypotheses and use the same scale, weights and assignment. -/
def Bounds (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let D := discrepancy ψ X (pick (order X))
    let M := localModel ψ X (pick (order X))
    let G := model (weights ψ X) (order X)
    let B := A * (X : ℝ) ^ (19 / 8 + ε)
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) ≤ B

/-- For the fixed choice we can discharge the integrability hypotheses. -/
theorem momentInput_of_bounds {ψ : ℝ → ℝ} (hψ : Cutoff ψ)
    {ε : ℝ} (h : Bounds ψ ε) : MomentInput ψ ε := by
  obtain ⟨A, N, hb⟩ := h
  refine ⟨A, max 1 N, ?_⟩
  intro X hX
  obtain ⟨hx, hn⟩ := max_le_iff.mp hX
  have h2 := order_ge_two hx
  obtain ⟨hm, hp⟩ := pick_spec (show 0 < order X by omega)
  obtain ⟨hD, hMix, hRest⟩ := cell_integrability hψ hx (majorArcIndices (order X))
    (pick (order X)) (fun t => (hp t).1) (fun i _ => measurableSet_eq_fun hm measurable_const)
  exact ⟨pick (order X), hD, hMix, hRest, hb X hn⟩

end Goldbach19.ArcChoice
