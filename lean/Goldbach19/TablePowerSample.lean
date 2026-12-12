import Goldbach19.SampleTrim
import Goldbach19.TablePowerTrim

/-! # From the initial fine-grid bounds to a table ready for the graph -/

namespace Goldbach19.TablePower

open EndpointPowers Finset Sample

variable {J : Finset ℕ} {S K : ℕ} {g : ℕ × ℕ → ℕ} {T W L Q : ℝ}
  {I : Finset (ℕ × ℕ)}

/-- `W` is a lower bound for the original energy and `T` is the packing scale.
There is no density or graph choice in the hypotheses for this table. -/
structure Retained (J : Finset ℕ) (S K : ℕ) (g : ℕ × ℕ → ℕ) (T W : ℝ)
    (I : Finset (ℕ × ℕ)) : Prop where
  sub : I ⊆ table J S
  valid : ∀ w ∈ I, g w < K
  cells : ∀ y, n I g y ≤ 128*T
  tags : ∀ y s, np I g y s ≤ 2^20*(S:ℝ)^2*J.card/W
  tagSq : tagEnergy I g K S ≤ 2^10*(S:ℝ)*J.card
  keep : W/2 ≤ energy I g K
  pos : 0 < energy I g K
  cap : energy I g K ≤ 128*((J.card:ℝ)*S^2)
  cut : 2*(128*T)*J.card ≤ energy I g K
  big : 2^27*(S:ℝ)^5*J.card^3 ≤ (energy I g K)^3

theorem Retained.one_le_mu (h : Retained J S K g T W I) :
    1 ≤ 2^20*(S:ℝ)^2*J.card/W := by
  obtain ⟨w, hw⟩ : I.Nonempty := by
    by_contra he
    have hz : energy I g K = 0 := by simp [not_nonempty_iff_eq_empty.mp he, energy, n]
    exact h.pos.ne' hz
  refine le_trans ?_ (h.tags (g w) w.2)
  unfold np
  have hc : 1 ≤ (I.filter fun u => g u = g w ∧ u.2 = w.2).card :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, rfl, rfl⟩⟩
  exact_mod_cast hc

theorem retained_cap (hI : I ⊆ table J S) (hg : ∀ w ∈ I, g w < K)
    (hc : ∀ y, n I g y ≤ 128*T) (hTS : T ≤ S) :
    energy I g K ≤ 128*((J.card:ℝ)*S^2) := by
  have hsum : (∑ y ∈ range K, n I g y) = (I.card:ℝ) := by
    rw [card_eq_sum_card_fiberwise (s := I) (t := range K) (f := g)
      (fun w hw => mem_range.mpr (hg w hw)), Nat.cast_sum]
    rfl
  have hcard : (I.card:ℝ) ≤ J.card*(S:ℝ) := by
    have h := card_le_card hI
    rw [table, card_product] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (card_band_le S))
  calc
    energy I g K ≤ ∑ y ∈ range K, (128*(S:ℝ))*n I g y := by
      refine sum_le_sum fun y _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((hc y).trans
        (mul_le_mul_of_nonneg_left hTS (by norm_num))) (Nat.cast_nonneg _)
    _ = 128*(S:ℝ)*I.card := by rw [← mul_sum, hsum]
    _ ≤ 128*(S:ℝ)*(J.card*(S:ℝ)) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring

/-- Combine the two uniform packing estimates with (14). The retained table
still has the required tagged second moment and both lower moment thresholds. -/
theorem exists_retained (p : Params) (hQ : 1 ≤ Q) (hS : (S:ℝ) = Q^p.a)
    (hN : (J.card:ℝ) = Q^(p.ν-p.u)) (hL : L ≤ Q^(2*p.v))
    (hT : 0 ≤ T) (hTS : T ≤ S) (hg : ∀ w ∈ table J S, g w < K)
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W) (h11 : W ≤ energy (table J S) g K)
    (h15 : ∀ D ⊆ table J S, energy D g K ≤ 42*T*D.card + 46*(S:ℝ)*J.card*L)
    (h16 : tagEnergy (table J S) g K S ≤ 1024*(S:ℝ)*J.card) :
    ∃ I, Retained J S K g T W I := by
  have hn : 0 < (J.card:ℝ) := hN.symm ▸ Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) _
  obtain ⟨hw, hbudget⟩ := trim_budget p hQ hS hn hL hW
  obtain ⟨I, hi, hc, ht, he⟩ := Sample.trim (Subset.refl _) hg hw h11 hT hTS
    h15 h16 hbudget rfl
  have hgi : ∀ w ∈ I, g w < K := fun w hw => hg w (hi hw)
  obtain ⟨hv, hcut, hbig⟩ := retained_moments p hQ hS hn hW he
    (mul_le_mul_of_nonneg_left hTS (by norm_num : (0:ℝ) ≤ 128))
  refine ⟨I, hi, hgi, hc, ht, ?_, he, hv, retained_cap hi hgi hc hTS, hcut, hbig⟩
  rw [show (2:ℝ)^10 = 1024 by norm_num]
  refine le_trans ?_ h16
  refine sum_le_sum fun y _ => sum_le_sum fun s _ => ?_
  unfold np
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi))) 2

end Goldbach19.TablePower
