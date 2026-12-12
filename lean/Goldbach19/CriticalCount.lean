import Goldbach19.Denominators

/-! # What a block exceeding the target must satisfy -/

namespace Goldbach19.ArcChoice

open ExtendedModel Goldbach19.Additive AddCircle Finset Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Necessary conditions at a fixed positive loss. The last inequality
applies to every modulus and every radius on the very same set. -/
def Critical (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (V P : ℝ) : Prop :=
  (X:ℝ)^(3/8 + δ/2) < P ∧
  (X:ℝ)^(3/8 + δ/2) < (J.card:ℝ) ∧
  (X:ℝ)^(15/8 + 3*δ/4) < P * V^2 ∧
  V^2 ≤ (X:ℝ)^(3/2 + δ/4) ∧
  ∀ (q : ℕ) (T : ℝ), 0 < q → q ≤ 4*X → 0 ≤ T →
    let Y := 4*(X:ℝ)
    ((foldedSet X q t J T).card:ℝ) * V^2 ≤
      (X:ℝ)^(δ/4) * Y * ((q:ℝ) + Y*T)

/-- The remaining finite estimate restricted to critical blocks. -/
def CriticalCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P, Block ψ X δ t J V P → Critical X δ t J V P →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

variable {ψ : ℝ → ℝ} {δ : ℝ}

private theorem log_budget (hδ : 0 < δ) {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      C * Real.log (12*(X:ℝ))^4 ≤ (X:ℝ)^(δ/4) := by
  let d := δ/32
  have hd : 0 < d := by unfold d; positivity
  let A := 12^d / d
  have ha : 0 < A := by unfold A; positivity
  have hp := (tendsto_rpow_atTop (show 0 < δ/8 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.eventually (eventually_ge_atTop (C*A^4)))
  refine ⟨max 1 N,?_⟩
  intro X hX
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hy : 0 < (X:ℝ) := by linarith
  have hl : Real.log (12*(X:ℝ)) ≤ A*(X:ℝ)^d := by
    refine (Real.log_le_rpow_div (by positivity : 0 ≤ 12*(X:ℝ)) hd).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) hy.le]
    unfold A
    ring
  have h0 : 0 ≤ Real.log (12*(X:ℝ)) := Real.log_nonneg (by linarith)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hl 4) hC.le).trans
  rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast hy.le]
  have h1 : C*A^4 ≤ (X:ℝ)^(δ/8) := hN X (by omega)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (X:ℝ)^(d * ↑(4:ℕ)))).trans_eq ?_
  rw [← Real.rpow_add hy]
  congr 1
  unfold d
  push_cast
  ring

private theorem forced {x V P M : ℝ} (hx : 0 < x) (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hv : V^2 ≤ x^(3/2 + δ/4))
    (he : M * V^2 ≤ P * x^(3/2 + δ/4))
    (h : x * x^(19/8+δ) < M * V^4) :
    x^(3/8 + δ/2) < P ∧ x^(3/8 + δ/2) < M ∧ x^(15/8 + 3*δ/4) < P * V^2 := by
  let D := x^(3/2 + δ/4)
  have hd : 0 ≤ D := by unfold D; positivity
  have h1 : x^(3/8 + δ/2) * D = x^(15/8 + 3*δ/4) := by
    unfold D
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have h2 : x^(15/8 + 3*δ/4) * D = x * x^(19/8+δ) := by
    unfold D
    rw [← Real.rpow_add hx]
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hvp : x^(15/8 + 3*δ/4) < P * V^2 := by
    apply lt_of_mul_lt_mul_right _ hd
    rw [h2]
    apply h.trans_le
    apply le_trans _ (show P * D * V^2 = P * V^2 * D by ring).le
    exact (show M*V^4 = M*V^2*V^2 by ring).le.trans (mul_le_mul_of_nonneg_right he (sq_nonneg V))
  refine ⟨?_,?_,hvp⟩
  · apply lt_of_mul_lt_mul_right _ hd
    rw [h1]
    exact hvp.trans_le (mul_le_mul_of_nonneg_left hv hp)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg D)
  rw [sq, ← mul_assoc, h1, h2]
  apply h.trans_le
  rw [← sq D]
  exact mul_le_mul_of_nonneg_left ((show V^4 = (V^2)^2 by ring).le.trans
    (pow_le_pow_left₀ (sq_nonneg _) hv 2)) hm

/-- Every noncritical block satisfies the desired fourth-power estimate
for sufficiently large X. The threshold is uniform in the translate. -/
theorem critical_of_excess (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P, Block ψ X δ t J V P →
      (X:ℝ) * (X:ℝ)^(19/8+δ) < (J.card:ℝ) * V^4 → Critical X δ t J V P := by
  obtain ⟨A,hA,ha⟩ := Block.range_energy hg hψ hreg
  obtain ⟨B,hB,hb⟩ := Block.folded hg hψ hreg
  obtain ⟨M,hM⟩ := log_budget hδ hA
  obtain ⟨N,hN⟩ := log_budget hδ hB
  refine ⟨max 1 (max N M),?_⟩
  intro X hX t J V P h he
  have hx : 0 < X := by omega
  have hy : 0 < (X:ℝ) := by positivity
  have hn : J.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero,zero_mul] at he
    exact (not_lt_of_ge (by positivity)) he
  obtain ⟨hv,hm⟩ := ha X δ t J V P hx h hn
  have hd : A * (X:ℝ)^(3/2:ℝ) * Real.log (12*(X:ℝ))^4 ≤ (X:ℝ)^(3/2+δ/4) := by
    rw [Real.rpow_add hy,mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM X (by omega)) (by positivity)
  have hp : 0 ≤ P := zero_le_one.trans h.2.2.1
  obtain ⟨h1,h2,h3⟩ := forced hy hp (Nat.cast_nonneg _)
    (hv.trans hd) (hm.trans (mul_le_mul_of_nonneg_left hd hp)) he
  refine ⟨h1,h2,h3,hv.trans hd,?_⟩
  intro q T hq hqX ht
  apply (hb X δ t J V P hx h q T hq hqX ht).trans
  rw [show (3:ℝ) * (4*X) = 12*X by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hN X (by omega)) (by positivity : 0 ≤ 4*(X:ℝ))) (by positivity : 0 ≤ (q:ℝ)+4*(X:ℝ)*T))
  ring

theorem grid_of_critical (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) (hδ : 0 < δ)
    (hcrit : CriticalCount ψ δ) : GridCount ψ δ := by
  obtain ⟨N,hN⟩ := critical_of_excess hg hψ hreg hδ
  obtain ⟨K,hK,M,hM⟩ := hcrit
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),max N M,?_⟩
  intro X hx t J V P h
  rcases le_or_gt ((J.card:ℝ) * V^4) ((X:ℝ) * (X:ℝ)^(19/8+δ)) with hle|he
  · apply hle.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show (X:ℝ) ≤ 4*X by linarith [Nat.cast_nonneg (α := ℝ) X]).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  apply (hM X (by omega) t J V P h (hN X (by omega) t J V P h he)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

end Goldbach19.ArcChoice
