import Goldbach19.WeightedPair
import Goldbach19.FlatCount

/-! # Exact short/long splitting for a selected product

All angles use the phase of the original prime polynomial. Only the length
of the chosen atom determines the new rectangle. Outside the long side
the original cutoff vanishes, including at its endpoint. -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

noncomputable def longSide (X W : ℕ) : Finset ℕ := Icc 1 (4*X / W)

theorem long_mem {W m : ℕ} (hw : 0 < W) (hm : m ∈ longSide X W) :
    0 < m ∧ m ≤ 4*X ∧ (m:ℝ) ≤ 4*(X:ℝ)/W := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  refine ⟨h1,h2.trans (Nat.div_le_self _ _),?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hw).mp h2

noncomputable def phaseAt (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (i : ℕ) :=
  direction (signal ψ X (t + sample X i))

theorem phaseAt_bound (i : ℕ) : ‖phaseAt ψ X t i‖ ≤ 1 := by
  unfold phaseAt
  by_cases h : signal ψ X (t + sample X i) = 0
  · simp [h,direction]
  exact (direction_unit h).le

theorem exact_rectangle (hψ : Cutoff ψ) (hx : 0 < X) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (s : Shape (4*X) j) (i : Part j) :
    let W := width s i
    evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s) =
      weighted J (Ico W (2*W)) (longSide X W) (fun k => t + sample X k)
        (phaseAt ψ X t) (fun k => (atom (4*X) j i k:ℂ))
        (fun m => (rest s i m:ℂ)) (smooth ψ X) := by
  let W := width s i
  let F := band (atom (4*X) j i) (level s i)
  let G := rest s i
  let w := testWeight ψ X t J
  have hw := width_pos s i
  have hz (n : ℕ) (h : 4*X ≤ n) : w n = 0 := by
    have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast h
    unfold w testWeight weights
    rw [ite_eq_right (show n ≠ 0 by omega)]
    rw [hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]
    simp
  have hF (k : ℕ) (h : F k ≠ 0) : W ≤ k ∧ k < 2*W :=
    ⟨(band_mem h).1,(band_mem h).2.1⟩
  let A (m : ℕ) := (G m:ℂ) * ∑ k ∈ Ico W (2*W), (F k:ℂ) * w (k*m)
  dsimp only
  rw [evaluate,split_piece s i]
  apply (rectangle (4*X) W hw F G w hz hF).trans
  have hsub : longSide X W ⊆ Icc 1 (4*X) := Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
  have htr : ∑ m ∈ Icc 1 (4*X), A m = ∑ m ∈ longSide X W, A m := by
    symm
    refine sum_subset hsub fun m hmiss h => ?_
    have hmw : 4*X < m*W := lt_of_not_ge fun h' =>
      h (mem_Icc.mpr ⟨(mem_Icc.mp hmiss).1,(Nat.le_div_iff_mul_le hw).mpr h'⟩)
    unfold A
    rw [sum_eq_zero,mul_zero]
    intro k hk
    have hk' := Nat.mul_le_mul_left m (mem_Ico.mp hk).1
    rw [hz _ (by rw [Nat.mul_comm k m]; exact hmw.le.trans hk'),mul_zero]
  apply htr.trans
  unfold weighted
  refine sum_congr rfl fun m hm => ?_
  unfold A
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkm := (Nat.mul_pos (hw.trans_le (mem_Ico.mp hk).1) (mem_Icc.mp hm).1).ne'
  unfold F w testWeight phase
  rw [band_value _ hk,weights,ite_eq_right hkm,Nat.cast_mul,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hphase : fourier ((k*m:ℕ):ℤ) (t + sample X a) =
      fourier (m:ℤ) (k • (t + sample X a)) := by
    rw [fourier_apply,fourier_apply,Nat.mul_comm k m,natCast_zsmul,natCast_zsmul,mul_smul]
  rw [hphase]
  unfold phaseAt smooth
  ring

end Goldbach19.Boxes
