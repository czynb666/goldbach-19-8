import Goldbach19.GridMass
import Goldbach19.PieceCoefficients

/-! # Bounding the mass of a product by its dyadic length -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {s : Shape (4*X) j}

private theorem support_sum (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hj : j ∈ Icc 1 40) {B : ℝ}
    (hf : ∀ n ≤ 4*X, |piece (4*X) j s n| ≤ B) :
    (∑ k ∈ range (4*X), ‖(piece (4*X) j s k:ℂ)*weights ψ X k‖^2) ≤
      (2:ℝ)^80 * (length s:ℝ) * B^2 := by
  let L := 2^80 * length s
  let S := (range (4*X)).filter (fun k => k < L)
  have hs : S ⊆ range L := fun _ hk => mem_range.mpr (mem_filter.mp hk).2
  have hc : (S.card:ℝ) ≤ (2:ℝ)^80 * (length s:ℝ) := by
    have hi := card_le_card hs
    rw [card_range] at hi
    unfold L at hi
    exact_mod_cast hi
  have hz (k : ℕ) (hk : k ∈ range (4*X)) (he : k ∉ S) :
      ‖(piece (4*X) j s k:ℂ)*weights ψ X k‖^2 = 0 := by
    have hh : piece (4*X) j s k = 0 := by
      by_contra hn
      have h := mem_Icc.mp hj
      apply he
      apply mem_filter.mpr
      refine ⟨hk, (piece_support h.1 hn).2.trans_le ?_⟩
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hh]
  rw [← sum_subset (show S ⊆ range (4*X) from filter_subset _ _) hz]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg B))
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro k hk
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (weight_norm hψ hm X k)).trans
    (hf k (mem_range.mp (mem_filter.mp hk).1).le)

theorem length_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : Block ψ X δ t J V P) (hn : J.Nonempty)
    (hj : j ∈ Icc 1 40) (hs : Large ψ X t J V j s) {B : ℝ}
    (hf : ∀ n ≤ 4*X, |piece (4*X) j s n| ≤ B) :
    (J.card:ℝ) * V^2 ≤ loss (4*X)^2 * (4*(X:ℝ)) * ((2:ℝ)^80 * (length s:ℝ) * B^2) := by
  have hc : 0 < (J.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc, ← sq, ← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg hc.le hb.2.1.le) hs 2).trans
  rw [mul_pow]
  have hp := (pairing_energy hx hb (piece (4*X) j s)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (support_sum hψ hm hj hf)
      (by positivity)) hc.le)
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg (loss (4*X)))).trans_eq
  ring

private theorem depth_bound {d : ℝ} (hd : 0 < d) {Y : ℕ} (hy : 0 < Y) :
    (depth Y:ℝ) ≤ (1 + 1/d / Real.log 2) * (Y:ℝ)^d := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : (2:ℝ)^(Nat.log 2 Y) ≤ (Y:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hy.ne'
  have hh := (Real.log_le_log (by positivity) hr).trans (Real.log_le_rpow_div (by positivity) hd)
  rw [Real.log_pow] at hh
  have h1 : (1:ℝ) ≤ (Y:ℝ)^d :=
    Real.one_le_rpow (by exact_mod_cast hy) hd.le
  unfold depth
  push_cast
  apply le_trans (add_le_add ((le_div_iff₀ h2).mpr hh) h1)
  exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
theorem loss_bound {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ Y : ℕ, 0 < Y → loss Y ≤ A * (Y:ℝ)^η := by
  let d := η/80
  have hd : 0 < d := by unfold d; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨total*(1+1/d / Real.log 2)^80,mul_pos total_pos (by positivity),?_⟩
  intro Y hy
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (depth_bound hd hy) 80) total_pos.le).trans_eq
  rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [show d * ↑(80:ℕ) = η by unfold d; push_cast; ring]

set_option maxRecDepth 4096 in
private theorem coefficient_budget (hδ : 0 < δ) (C : ℝ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      loss (4*X)^2 * 4 * (2:ℝ)^80 * (C * (↑(4*X:ℕ):ℝ)^(δ/16))^2 ≤ (X:ℝ)^(δ/2) := by
  let d := δ/16
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨A,hA,ha⟩ := loss_bound hd
  let D := (A * 4^d)^2 * 4 * (2:ℝ)^80 * (C * 4^d)^2
  have hp := (tendsto_rpow_atTop (show 0 < δ/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.eventually (eventually_ge_atTop D))
  refine ⟨max 1 N,?_⟩
  intro X hX
  have hx : 0 < X := by omega
  have hy : 0 < (X:ℝ) := by positivity
  have ht : D ≤ (X:ℝ)^(δ/4) := hN X (by omega)
  have hl := pow_le_pow_left₀ (loss_pos (4*X)).le (ha (4*X) (by omega)) 2
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : (0:ℝ) ≤ 2^80)) (sq_nonneg _)).trans
  calc
    _ = D * ((X:ℝ)^d)^4 := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hy.le]
      unfold D d
      ring
    _ ≤ (X:ℝ)^(δ/4) * ((X:ℝ)^d)^4 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hy.le,← Real.rpow_add hy]
      congr 1
      unfold d
      push_cast
      ring

/-- For any positive loss η/2, the same threshold works for every block and product. -/
theorem energy_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∀ δ t J V P, Block ψ X δ t J V P → J.Nonempty →
      ∀ j ∈ Icc 1 40, ∀ s : Shape (4*X) j, Large ψ X t J V j s →
        (J.card:ℝ) * V^2 ≤ (X:ℝ) * (length s:ℝ) * (X:ℝ)^(η/2) := by
  obtain ⟨C,_,hc⟩ := coefficient_bound (show 0 < η/16 by positivity)
  obtain ⟨N,hN⟩ := coefficient_budget hη C
  refine ⟨max 1 N,?_⟩
  intro X hx δ t J V P hb hn j hj s hs
  apply (length_energy hψ hm (by omega) hb hn hj hs (hc _ _ s hj)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hN X (by omega)) (by positivity))
  exact le_of_eq (by ring)

end Goldbach19.Boxes
