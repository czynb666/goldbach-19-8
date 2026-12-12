import Goldbach19.SampleTable

/-! # Close ordered pairs on the fine circle grid

An integer displacement accounts for the wrap at the end of the circle.
Each displacement contributes at most one copy of the bin energy. -/

namespace Goldbach19.Sample

open Collision Finset AddCircle

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {K : ℕ} {B : ℝ}

private def moveCell (K : ℕ) (d : ℤ) (i : ℕ) : ℕ :=
  (((i:ℤ) + d) % K).toNat

private theorem close_offset (hK : 0 < K) (hr : (K:ℝ) * (1/(8*B)) ≤ 129)
    {x y : AddCircle (1:ℝ)} (h : ‖x - y‖ ≤ 1/(8*B)) :
    ∃ d ∈ Icc (-129:ℤ) 129, cell K y = moveCell K d (cell K x) := by
  let a := (equivIco 1 0 x).val
  let b := (equivIco 1 0 y).val
  let z := round (a - b)
  have hu : |a - b - (z:ℝ)| ≤ 1/(8*B) := by
    have he := UnitAddCircle.norm_eq (x := a - b)
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco] at he
    exact he.ge.trans h
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 (Nat.cast_nonneg (α:=ℝ) K)
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (Nat.cast_nonneg (α:=ℝ) K)
  let d := (cell K y:ℤ) - cell K x + z * K
  have hd : -(130:ℝ) < (d:ℝ) ∧ (d:ℝ) < 130 := by
    dsimp only [d]
    push_cast
    dsimp only [a, b] at hl hh
    constructor <;> linarith only [hl, hh, hr, cell_bounds K x, cell_bounds K y]
  have hd' : -(130:ℤ) < d ∧ d < 130 := by exact_mod_cast hd
  refine ⟨d, mem_Icc.mpr (by omega), ?_⟩
  unfold moveCell
  rw [show (cell K x:ℤ) + d = cell K y + z * (K:ℤ) by unfold d; ring,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast cell_lt hK y), Int.toNat_natCast]

private theorem sum_moveCell (hK : 0 < K) (d : ℤ) (f : ℕ → ℝ) :
    (∑ i ∈ range K, f (moveCell K d i)) = ∑ i ∈ range K, f i := by
  have hp : (0:ℤ) < K := by exact_mod_cast hK
  have hm (a : ℤ) (i : ℕ) (_ : i ∈ range K) : moveCell K a i ∈ range K :=
    mem_range.mpr ((Int.toNat_lt' hK).mpr (Int.emod_lt_of_pos _ hp))
  have hi (a : ℤ) (i : ℕ) (h : i ∈ range K) : moveCell K (-a) (moveCell K a i) = i := by
    unfold moveCell
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'), Int.emod_add_emod,
      add_neg_cancel_right, Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (by exact_mod_cast mem_range.mp h), Int.toNat_natCast]
  exact sum_nbij' (moveCell K d) (moveCell K (-d)) (hm d) (hm (-d))
    (hi d) (by simpa only [neg_neg] using hi (-d)) (fun _ _ => rfl)

private theorem offset_count (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (hK : 0 < K)
    (hg : ∀ w ∈ I, g w ∈ range K) (d : ℤ) :
    (∑ w ∈ I, n I g (moveCell K d (g w))) ≤ energy I g K := by
  calc
    _ = ∑ i ∈ range K, n I g i * n I g (moveCell K d i) := by
      rw [sum_by_label I (range K) g hg]
      refine sum_congr rfl fun i _ => ?_
      unfold n
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
    _ ≤ ∑ i ∈ range K, ((n I g i)^2 + (n I g (moveCell K d i))^2) / 2 := by
      refine sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (n I g i - n I g (moveCell K d i))]
    _ = _ := by
      rw [← sum_div, sum_add_distrib, sum_moveCell hK d (fun i => (n I g i)^2), energy]
      ring

theorem close_pairs_bins (I : Finset (ℕ × ℕ)) (x : ℕ × ℕ → AddCircle (1:ℝ))
    (hB : 1 ≤ B) (hK : K = ⌈1024 * B⌉₊) :
    closePairs I x B ≤ 1024 * energy I (fun w => cell K (x w)) K := by
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hk : 0 < K := by rw [hK, Nat.ceil_pos]; positivity
  have hr : (K:ℝ) * (1/(8*B)) ≤ 129 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), hK]
    linarith only [hB, Nat.ceil_lt_add_one (show 0 ≤ 1024 * B by positivity)]
  let g (w : ℕ × ℕ) := cell K (x w)
  let D := Icc (-129:ℤ) 129
  have hg (w : ℕ × ℕ) (_ : w ∈ I) : g w ∈ range K := mem_range.mpr (cell_lt hk _)
  calc
    _ ≤ ∑ w ∈ I, ∑ d ∈ D, n I g (moveCell K d (g w)) := by
      unfold closePairs
      refine sum_le_sum fun w _ => ?_
      have hs : (I.filter fun v => ‖x w - x v‖ ≤ 1/(8*B)) ⊆
          D.biUnion (fun d => I.filter fun v => g v = moveCell K d (g w)) := by
        intro v hv
        obtain ⟨hv, hc⟩ := mem_filter.mp hv
        obtain ⟨d, hd, he⟩ := close_offset hk hr hc
        exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hv, he⟩⟩
      unfold n
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ = ∑ d ∈ D, ∑ w ∈ I, n I g (moveCell K d (g w)) := sum_comm
    _ ≤ ∑ _d ∈ D, energy I g K := sum_le_sum fun d _ => offset_count I g hk hg d
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      norm_num [D, Int.card_Icc]

end Goldbach19.Sample
