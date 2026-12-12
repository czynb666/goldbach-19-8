import Goldbach19.ExponentialGrid
import Goldbach19.ReducePhase
import Goldbach19.GridGeometry

/-! # Abel transfer at all residue classes of the same modulus -/

namespace Goldbach19.Additive

open GoldbachDensity GoldbachDensityCircle ExtendedModel ArcChoice Damped KcDeviation
open AddCircle Finset MeasureTheory
open scoped NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {K : ℝ≥0} {X : ℕ} {Y : ℝ}

noncomputable def deviationEnergy (Y : ℝ) (q a : ℕ) [NeZero q]
    (v z : AddCircle (1:ℝ)) : ℝ :=
  ‖residual Y q a z‖^2 * ‖geom Y (z-v)‖^2

theorem discrepancy_integral (hψ : Cutoff ψ) (hK : LipschitzOnWith K ψ (Set.Icc 0 1))
    (hx : 0 < X) (hY : Y = 4*(X:ℝ)) {q a : ℕ} [NeZero q] (hq : q ≤ 4*X) (ha : a < q) :
    ∃ i ∈ majorArcIndices (4*X), ∀ t : AddCircle (1:ℝ),
      ‖discrepancy ψ X (fun _ => i) t‖^2 ≤
        (4 * (K:ℝ)^2 * Real.exp 4 ^2 / Y) *
          ∫ z, deviationEnergy Y q a (t - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))) z ∂haarAddCircle := by
  obtain ⟨k,c,hk,hkq,hc,hck,he,hg⟩ := reduce_phase q a ha
  let i := (k,c)
  have hcen : arcCenter i = (a:ℝ)/q := he.symm
  have hamp : amplitude i.1 = ramanujanCoeff q a := hg.symm
  have h1 : 1 ≤ Y := by linarith [show 1 ≤ (X:ℝ) by exact_mod_cast hx]
  have hy : 0 < Y := by linarith
  have hN : ((4*X : ℕ):ℝ) ≤ 4*Y := by push_cast; linarith
  refine ⟨i,mem_majorArcIndices.mpr ⟨hk,hkq.trans hq,hc,hck⟩,?_⟩
  intro t
  let b := arcCoordinate i t
  let v := t - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))
  have hv : v = (b : AddCircle (1:ℝ)) := by
    have ht := lift_arcCoordinate i t
    rw [AddCircle.coe_add,hcen] at ht
    exact sub_eq_of_eq_add ht.symm
  let F := deviationEnergy Y q a v
  have hf (s : AddCircle (1:ℝ)) :
      ‖positiveFrequencySeries (damp Y (atom i b)) s * geom Y s‖^2 = F (s+v) := by
    rw [(atom_series h1 i b s).2,norm_mul,mul_pow]
    unfold F deviationEnergy
    rw [add_sub_cancel_right,hv,Damped.error,hamp,hcen,AddCircle.coe_add,← add_assoc]
    rfl
  rw [atom_sum hψ hx]
  refine (abel_energy hψ hK hx (atom i b)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (prefix_energy hy (atom_series h1 i b 0).1 _ hN) (by positivity : 0 ≤ (K:ℝ)^2 / X)).trans_eq ?_
  simp_rw [hf]
  rw [integral_add_right_eq_self]
  change _ = _ * ∫ z, F z ∂haarAddCircle
  rw [← mul_assoc]
  congr 1
  rw [hY]
  field_simp

theorem block_point {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
    (hψ : Cutoff ψ) (hK : LipschitzOnWith K ψ (Set.Icc 0 1)) (hx : 0 < X)
    (hY : Y = 4*(X:ℝ)) (h : Block ψ X δ t J V P)
    {q a : ℕ} [NeZero q] (hq : q ≤ 4*X) (ha : a < q) {j : ℕ} (hj : j ∈ J) :
    V^2 ≤ (16 * (K:ℝ)^2 * Real.exp 4 ^2 / Y) *
      ∫ z, deviationEnergy Y q a
        (t + sample X j - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))) z ∂haarAddCircle := by
  obtain ⟨i,hi,hb⟩ := discrepancy_integral hψ hK hx hY hq ha
  apply (pow_le_pow_left₀ h.2.1.le (h.comparison hj i hi).1 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)).trans_eq
  ring

end Goldbach19.Additive
