import Goldbach19.FiveBlock
import Goldbach19.PrimeThreshold
import Goldbach19.SliceWidths

/-! # A dyadic prefix threshold from the two shortest of the five large factors -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

theorem shortest_pair (hb : FiveBlock ψ X δ t J V P j s) :
    ∃ i ∈ bigAtoms s, ∃ l ∈ bigAtoms s, i ≠ l ∧ width s i ≤ width s l ∧
      width s i * (width s l)^4 ≤ length s := by
  have hne : (bigAtoms s).Nonempty := card_pos.mp (by rw [hb.number]; decide)
  obtain ⟨i,hi,hmin⟩ := exists_min_image (bigAtoms s) (width s) hne
  have hc : ((bigAtoms s).erase i).card = 4 := by
    rw [card_erase_of_mem hi,hb.number]
  have he : ((bigAtoms s).erase i).Nonempty := card_pos.mp (by rw [hc]; decide)
  obtain ⟨l,hl,hlmin⟩ := exists_min_image _ (width s) he
  obtain ⟨hne',hl'⟩ := mem_erase.mp hl
  refine ⟨i,hi,l,hl',hne'.symm,hmin l hl',?_⟩
  have h4 := pow_card_le_prod ((bigAtoms s).erase i) (width s) (width s l) hlmin
  rw [hc] at h4
  calc
    _ ≤ width s i * ∏ a ∈ (bigAtoms s).erase i, width s a := Nat.mul_le_mul_left _ h4
    _ = ∏ a ∈ bigAtoms s, width s a := mul_prod_erase _ _ hi
    _ ≤ ∏ a, width s a :=
      prod_le_prod_of_subset_of_one_le (subset_univ _) (fun a _ _ => width_pos s a)
    _ = length s := rfl

theorem choose_prefix (hx : 0 < X) (hy : 2^48 ≤ 4*(X:ℝ)) (hb : FiveBlock ψ X δ t J V P j s) :
    ∃ i ∈ bigAtoms s, ∃ l ∈ bigAtoms s, i ≠ l ∧ width s i ≤ width s l ∧
      width s i * (width s l)^4 ≤ length s ∧ 2*width s i ≤ 4*X ∧
      ∃ k : ℕ, 1 < (2:ℕ)^k ∧ ((2:ℕ)^k)^2 < width s i ∧
        length s ≤ (2^k*width s l)^4 ∧
        2*(width s i:ℝ)*2^k*(width s l:ℝ)^2 < (4*(X:ℝ))^(3/4:ℝ) := by
  obtain ⟨i,hi,l,hl,hne,had,hsize⟩ := shortest_pair hb
  have hu := hb.narrow.flat.product.upper
  have hm : (length s:ℝ) < 4*(X:ℝ) := by exact_mod_cast hu
  have hd : 1 < width s l := by
    have h := (threshold_bounds hx).1.trans_lt (mem_filter.mp hl).2
    exact_mod_cast h
  have h2 : 2 * width s i ≤ 4*X := by
    have hd4 : 2 ≤ (width s l)^4 :=
      hd.trans_le (le_self_pow₀ (show 1 ≤ width s l from width_pos s l) (by decide : (4:ℕ) ≠ 0))
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hd4).trans (hsize.trans hu.le)
  have hpair := hb.pair i hi l hl hne
  rw [threshold, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4*(X:ℝ)),
    show (1/8:ℝ)*(↑(3:ℕ):ℝ)=3/8 by norm_num] at hpair
  have hw : mass s {l} = width s l := by simp [mass,width]
  have hsmall : (width s l:ℝ)^4 < (length s:ℝ) := by
    rw [← hw]
    apply hb.gap
    rw [hw]
    exact (atom_widths hx hb.narrow).1 l
  exact ⟨i,hi,l,hl,hne,had,hsize,h2,integer_scales hy (width_pos s i) had hm hsize
    hpair (by exact_mod_cast hsmall)⟩

end Goldbach19.Boxes
