import Goldbach19.LiftGraphMoment
import Goldbach19.LiftGraphTable
import Goldbach19.TablePowerSample

/-! # Weighted load mass of a retained table -/

namespace Goldbach19.LiftGraph

open Finset

/-- The four-record moment counts the graph loads with their contact-cell weights. -/
theorem retained_mass {J : Finset ℕ} {S K : ℕ} {g : ℕ × ℕ → ℕ} {T W : ℝ}
    {I : Finset (ℕ × ℕ)} (h : TablePower.Retained J S K g T W I)
    (hT : 0 ≤ T) (hTS : T ≤ S) (hS : 0 < S) (hJ : 0 < (J.card : ℝ)) :
    (Sample.energy I g K) ^ 3 / (8 * (J.card : ℝ) ^ 2 * S) ≤
      ∑ st ∈ Sample.band S ×ˢ Sample.band S, ∑ b ∈ range K ×ˢ range K,
        pairWeight I g b * loads J I g (Sample.band S) st b := by
  have hc : ∀ w ∈ I, g w ∈ range K := fun w hw => mem_range.mpr (h.valid w hw)
  have hA : ((Sample.band S).card : ℝ) ≤ S := Nat.cast_le.mpr (Sample.card_band_le S)
  have hm := table_moment (V := Sample.energy I g K) (R := 128 * T)
    J (Sample.band S) (range K) I g (occupancy I g) h.sub hc (fun _ _ => rfl)
    le_rfl hA hJ (Nat.cast_pos.mpr hS) rfl h.pos (fun y _ => h.cells y)
    (by positivity) (mul_le_mul_of_nonneg_left hTS (by norm_num)) h.tagSq h.cut h.big
  rw [momentWeight_table] at hm
  refine hm.trans_eq ?_
  exact sum_congr rfl fun st _ => (loads_sum J (Sample.band S) hc st).symm

#print axioms retained_mass

end Goldbach19.LiftGraph
