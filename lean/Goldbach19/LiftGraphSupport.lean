import Goldbach19.LiftGraphCross
import Goldbach19.LiftGraphFixed

/-! # Spectral control of the occupied contact pairs -/

namespace Goldbach19.LiftGraph

open Collision Finset Sample

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {X S K : ℕ} {J : Finset ℕ} {t : AddCircle (1 : ℝ)} {I : Finset (ℕ × ℕ)}
  {st : ℕ × ℕ}

private theorem band_dist {q : ℕ} {u v : AddCircle (1 : ℝ)} {r : ℝ}
    (hq : q ∈ band S) (h : ‖u - v‖ ≤ r) : dist (q • u) (q • v) ≤ 2 * (S : ℝ) * r := by
  rw [dist_eq_norm, ← smul_sub]
  apply norm_nsmul_le.trans
  have hq' := (mem_Ico.mp (mem_filter.mp hq).1).2.le
  exact mul_le_mul (by exact_mod_cast hq') h (norm_nonneg _) (by positivity)

/-- A single witness to a positive load supplies the common cell and both contacts. -/
private theorem support_close {b : ℕ × ℕ} (hK : 0 < K) (hst : st ∈ band S ×ˢ band S)
    (hb : 0 < loads J I (bin X K t) (band S) st b) :
    ‖st.1 • center K b.1 - st.2 • center K b.2‖ ≤ 4 * (S : ℝ) / K := by
  unfold loads at hb
  obtain ⟨p, hp, hn⟩ := exists_ne_zero_of_sum_ne_zero hb.ne'
  obtain ⟨x, hx⟩ := card_ne_zero.mp (Nat.cast_ne_zero.mp hn)
  obtain ⟨hv, _, _, _, _, rfl⟩ := mem_entries.mp hx
  obtain ⟨_, _, _, _, he⟩ := mem_vertices.mp hv
  have hcell : ‖orbitLabel X t (x.1, st.1) - orbitLabel X t (x.2, st.2)‖ < 1 / (K : ℝ) :=
    cell_close hK he
  -- Commute the two labels before measuring each half-cell error.
  have side (i : ℕ) {q : ℕ} (hq : q ∈ band S) :
      dist (p • orbitLabel X t (i, q)) (q • center K (bin X K t (i, p))) ≤
        2 * (S : ℝ) * (1 / (2 * (K : ℝ))) := by
    have hc : p • orbitLabel X t (i, q) = q • orbitLabel X t (i, p) :=
      smul_comm p q (t + ArcChoice.sample X i)
    rw [hc]
    exact band_dist hq (center_close hK (orbitLabel X t (i, p)))
  obtain ⟨hs, ht⟩ := mem_product.mp hst
  rw [← dist_eq_norm]
  refine (dist_triangle4_left (p • orbitLabel X t (x.1, st.1))
    (p • orbitLabel X t (x.2, st.2)) _ _).trans ?_
  exact (add_le_add (band_dist hp hcell.le) (add_le_add (side x.1 hs) (side x.2 ht))).trans_eq
    (by ring)

/-- The spectral product hypothesis for `select_fixed`, on the actual load support. -/
theorem support_pair (hK : 0 < K) (hS : 0 < S) (hst : st ∈ band S ×ˢ band S) :
    supportCost J (band S) (range K) I (bin X K t) st ^ 2 ≤
      specCost K (spanLen K S) (fun y => (Sample.n I (bin X K t) y)^2) st.1 *
      specCost K (spanLen K S) (fun y => (Sample.n I (bin X K t) y)^2) st.2 := by
  simp only [supportCost, pairWeight, mul_pow]
  refine specCost_pair (w := fun y => (Sample.n I (bin X K t) y)^2) hK hS
    (fun _ _ => sq_nonneg _) (filter_subset _ _) ?_
  exact fun _ hb => support_close hK hst (mem_filter.mp hb).2

end Goldbach19.LiftGraph
