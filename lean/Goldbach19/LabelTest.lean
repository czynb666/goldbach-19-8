import Goldbach19.LabelGroup
import Goldbach19.SplitBudget
import Goldbach19.GroupAbsorb
import Goldbach19.GroupRow

/-! # Fourth moment from a single screened sum

The observation set, the return counts and the reference height are fixed.
The lower bound is only imposed on the whole signed sum. -/

namespace Goldbach19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {α β : Type} {S : Finset α} {E : Finset β}
  {X d : ℕ} {V P δ W M F Z A B D G : ℝ} {J U : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def screenCost (A B D G : ℝ) (d k : ℕ) : ℝ :=
  A*D*(B*G)*((d:ℝ)+1)^(k+1)

set_option maxRecDepth 4096 in
theorem labelled_test (p : α → ℕ × ℕ) (f : β → ℕ) (a : α → ℂ) (b : β → ℂ)
    (cuts : List ((α → ℕ) × (β → ℕ))) (q : α → ℕ) (v : β → ℕ → ℝ)
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hδ : 0 < δ) (hV : (X:ℝ)^(11/16+δ/2) ≤ 2*V)
    (hW : 1 ≤ W) (hM : 0 < M) (hz : 1 ≤ Z) (h1 : M ≤ W^4)
    (h2 : M ≤ 4*(X:ℝ)) (h3 : Z*W ≤ 2^80*M) (h4 : Z*W ≤ 4*(X:ℝ))
    (hs : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ 2^80*W) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (hp' : ∀ s ∈ S, p s ∈ J ×ˢ U)
    (hD : ∀ w ∈ J ×ˢ U, ((S.filter fun s => p s = w).card:ℝ) ≤ D)
    (hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z)
    (hG : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ G)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ A) (hb : ∀ m ∈ E, ‖b m‖ ≤ B)
    (hk : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^d) (hq : ∀ s ∈ S, q s < 2^d)
    (hw : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1))
    (he : (J.card:ℝ)*V ≤ F*‖screenedSum S E X t p f a b cuts q v‖)
    (hnn : 0 ≤ F*screenCost A B D G d cuts.length)
    (hsmall : F*screenCost A B D G d cuts.length*2^160 ≤ (X:ℝ)^(δ/4))
    (hwidth : W ≤ 2*(X:ℝ)^(3/8:ℝ) ∨
      2^20*(2^80)^3*(F*screenCost A B D G d cuts.length)^2*M*W ≤ V^2) :
    (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hc.2.1
  have hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V :=
    (Real.rpow_le_rpow_of_exponent_le hx' (by linarith : (11/16:ℝ) ≤ 11/16+δ/2)).trans hV
  obtain ⟨hh,hu,hz',ha'⟩ := split_budget hx' hW hM hz h1 h2 h3 h4 hV hwidth
  have hh0 := zero_lt_one.trans_le hh
  have hz0 := zero_lt_one.trans_le hz
  obtain ⟨L,hl,hl',hr⟩ := group_scale hh0 hz hx' hz'
  have hl1 : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hL : Z/(2*L) ≤ 4*(X:ℝ) :=
    (div_le_self hz0.le (by linarith)).trans ((le_mul_of_one_le_right hz0.le hW).trans h4)
  have hrow := group_row hx hv hh0 hz0 hl hδ hu hz' hp hr
  have hsum := labelled_group p f a b cuts q v hx hv hc hh hz hl hL hs hd hg
    hp' hD hf hG ha hb hk hq hw
  exact group_absorb_at_height hx' hδ hn hv hh0 hz0 he hnn hsum hrow hl' ha' hsmall

end Goldbach19.Collision
