import Goldbach19.LabelSieve
import Goldbach19.BilinearCount

/-! # Repeated observations on the original sample set

The multiplicity of each integer product is bounded before estimating
the common return count. No cancellation between distinct labels is used. -/

namespace Goldbach19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {α β γ : Type} {Z A D : ℝ} {S : Finset α} {E : Finset β}

private theorem closePairs_eq (S : Finset α) (x : α → AddCircle (1:ℝ)) (Z : ℝ) :
    closePairs S x Z = ∑ s ∈ S, ∑ t ∈ S, if ‖x s - x t‖ ≤ 1/(8*Z) then (1:ℝ) else 0 := by
  unfold closePairs
  exact sum_congr rfl fun s _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem closePairs_repeated [DecidableEq γ] (T : Finset γ)
    (x : γ → AddCircle (1:ℝ)) (Z : ℝ) (p : α → γ) (hd : 0 ≤ D)
    (hp : ∀ s ∈ S, p s ∈ T)
    (hD : ∀ t ∈ T, ((S.filter fun s => p s = t).card:ℝ) ≤ D) :
    closePairs S (fun s => x (p s)) Z ≤ D^2 * closePairs T x Z := by
  rw [closePairs_eq,closePairs_eq]
  exact pair_repeated (fun a b => if ‖x a - x b‖ ≤ 1/(8*Z) then (1:ℝ) else 0)
    hd hp hD (by intros; split <;> simp)

theorem labelled_mass (b : β → ℂ) (f : β → ℕ) (hd : 0 ≤ D) (hz' : 0 ≤ Z)
    (hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z)
    (hD : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D)
    (hb : ∀ m ∈ E, ‖b m‖ ≤ A) :
    (∑ m ∈ E, ‖b m‖^2) ≤ D * Z * A^2 := by
  have hz : E.image f ⊆ Icc 1 ⌊Z⌋₊ := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨(hf _ hm).1,Nat.le_floor (hf _ hm).2⟩
  have hp := sum_repeated (fun _ : ℕ => A^2) (fun _ hm => mem_image_of_mem f hm)
    hD (fun _ _ => sq_nonneg _)
  have hc := card_le_card hz
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hc' : ((E.image f).card:ℝ) ≤ Z :=
      (Nat.cast_le.mpr hc).trans (Nat.floor_le hz')
  apply (sum_le_sum (s:=E) (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hb m hm) 2)).trans
  apply hp.trans
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)) hd

variable {X L : ℕ} {V P δ H : ℝ} {J U : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def orbitLabel (X : ℕ) (t : AddCircle (1:ℝ)) (w : ℕ × ℕ) :
    AddCircle (1:ℝ) := w.2 • (t + sample X w.1)

theorem labelled_relations (p : α → ℕ × ℕ)
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ H) (hd : 0 ≤ D)
    (hp : ∀ s ∈ S, p s ∈ J ×ˢ U)
    (hD : ∀ w ∈ J ×ˢ U, ((S.filter fun s => p s = w).card:ℝ) ≤ D) :
    closePairs S (fun s => orbitLabel X t (p s)) Z * Z ≤
      D^2 * ((J.card:ℝ) * (16384 * (H*L)^2 *
        ((J.card:ℝ)*diagonal (H*L) Z + 2*rowCost X δ V H Z L))) := by
  have h := closePairs_repeated (J ×ˢ U) (orbitLabel X t) Z p hd hp hD
  apply (mul_le_mul_of_nonneg_right h (zero_le_one.trans hz)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold closePairs orbitLabel
  rw [relation_sum J U (fun i => t + sample X i) Z]
  exact all_relations hx hv hc hh hz hl hu hs

end Goldbach19.Collision
