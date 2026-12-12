import Goldbach19.LabelPairs

/-! # Bilinear estimate for a split atom with repeated product labels

The observation index stays with the short variable. The two multiplicities
and the bounds for the two coefficient functions may all be different. -/

namespace Goldbach19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {α β : Type} {S : Finset α} {E : Finset β}
  {X L d : ℕ} {V P δ H Z A B D G : ℝ} {J U : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def screenedSum (S : Finset α) (E : Finset β) (X : ℕ) (t : AddCircle (1:ℝ))
    (p : α → ℕ × ℕ) (f : β → ℕ) (a : α → ℂ) (b : β → ℂ)
    (cuts : List ((α → ℕ) × (β → ℕ))) (q : α → ℕ) (v : β → ℕ → ℝ) : ℂ :=
  ∑ m ∈ E, b m * ∑ s ∈ S, (v m (q s):ℂ) *
    screened (labelledPhase (fun s => orbitLabel X t (p s)) a f) cuts m s

set_option maxRecDepth 4096 in
theorem labelled_group (p : α → ℕ × ℕ) (f : β → ℕ) (a : α → ℂ) (b : β → ℂ)
    (cuts : List ((α → ℕ) × (β → ℕ))) (q : α → ℕ) (v : β → ℕ → ℝ)
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ H) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (hp : ∀ s ∈ S, p s ∈ J ×ˢ U)
    (hD : ∀ w ∈ J ×ˢ U, ((S.filter fun s => p s = w).card:ℝ) ≤ D)
    (hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z)
    (hG : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ G)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ A) (hb : ∀ m ∈ E, ‖b m‖ ≤ B)
    (hk : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^d) (hq : ∀ s ∈ S, q s < 2^d)
    (hw : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1)) :
    ‖screenedSum S E X t p f a b cuts q v‖^2 ≤
      524288*Z*(A*D*(B*G)*((d:ℝ)+1)^(cuts.length+1))^2 * J.card * (H*L)^2 *
        (J.card*diagonal (H*L) Z + 2*rowCost X δ V H Z L) := by
  have hz' := zero_lt_one.trans_le hz
  have hm := labelled_mass b f hg hz'.le hf hG hb
  have hr := labelled_relations p hx hv hc hh hz hl hu hs hd hp hD
  have he := label_sieve (fun s => orbitLabel X t (p s)) a f b cuts q v
    hz hg (fun m h => (hf _ h).2) hG ha hk hq hw
  have hc' : 0 ≤ closePairs S (fun s => orbitLabel X t (p s)) Z :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  apply he.trans
  rw [show 2 * (cuts.length+1) = (cuts.length+1)*2 by omega, pow_mul]
  refine le_trans (mul_le_mul hm (le_refl _) (by positivity) (by positivity)) ?_
  let T := G*Z*B^2 * (((d:ℝ)+1)^(cuts.length+1))^2 * G * (32*A^2)
  have hop := mul_le_mul_of_nonneg_left hr (show 0 ≤ T by unfold T; positivity)
  refine le_trans ?_ (hop.trans_eq ?_) <;> unfold T
  · exact le_of_eq (by ring)
  · ring

end Goldbach19.Collision
