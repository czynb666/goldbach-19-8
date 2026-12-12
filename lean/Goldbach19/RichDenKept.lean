import Goldbach19.RichUnreduced

/-! # Retaining whole ordered endpoint pairs after the two deletions -/

namespace Goldbach19.RichDen

open Finset Rich
open scoped Classical

variable {V : Type*} {g : Rich.System V} {R : Finset (V × V)}
  {m : V × V → ℝ} {n : V × V → Plane} {P : Finset (Route V)}

private theorem small_at (l : g.Ledger R m n) {x : V} {T : Finset (V × V)}
    (ht : ∀ e ∈ T, e ∈ R ∧ e.1 = x ∧ IsCoprime (n e).x (n e).q ∧ g.wx n e ≤ g.S ^ 3) :
    (∑ e ∈ T, m e) ≤ 49 * 2 ^ 22 * g.G * g.S ^ 4 := by
  have hg := g.gpos
  rcases T.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [sum_empty]; positivity
  obtain ⟨hbR, hbx, hbc, hbw⟩ := ht b hb
  let w := g.wx n b
  have hw : 0 < w := W_pos _ _ _ (l.qpos b hbR)
  have same (e) (he : e ∈ T) : (n e).q = (n b).q ∧ g.wx n e = w := by
    obtain ⟨heR, hex, hec, hew⟩ := ht e he
    have hfirst := hex.trans hbx.symm
    unfold Rich.System.wx at hew
    rw [hfirst] at hew
    obtain ⟨hq, hh⟩ := small_unique (cubic_threshold g.spos.le g.fine g.shift)
      (l.qpos e heR) (l.qpos b hbR) hec hbc hew hbw
    refine ⟨hq, ?_⟩
    unfold w Rich.System.wx
    rw [hfirst, hq, hh]
  have hi : Set.InjOn Prod.snd (T : Set (V × V)) := by
    intro e he f hf hef
    exact Prod.ext ((ht e he).2.1.trans (ht f hf).2.1.symm) hef
  have hc : (T.card : ℝ) ≤ g.G * (49 * w) := by
    rw [← card_image_of_injOn hi]
    refine le_trans ?_ (g.count _ (l.qpos b hbR) _ (by positivity)
      (mul_le_mul_of_nonneg_left (l.xbudget b hbR).1 (by norm_num)))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    have heR := (ht e he).1
    refine mem_filter.mpr ⟨(l.mem e heR).2, (n e).y, ?_⟩
    rw [← (same e he).1, ← (same e he).2]
    exact (l.compare e heR).2
  apply (mul_le_mul_iff_left₀ hw).mp
  calc
    _ = ∑ e ∈ T, m e * w := sum_mul ..
    _ ≤ ∑ _e ∈ T, 2 ^ 22 * g.S ^ 4 := by
      refine sum_le_sum fun e he => ?_
      rw [← (same e he).2]
      exact (l.xbudget e (ht e he).1).2
    _ = (T.card : ℝ) * (2 ^ 22 * g.S ^ 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ g.G * (49 * w) * (2 ^ 22 * g.S ^ 4) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- One direction of the small-weight loss. The opposite numerator need
not be reduced, since overlaps with the first deletion are harmless. -/
theorem small_loss (l : g.Ledger R m n) :
    (∑ e ∈ R with IsCoprime (n e).x (n e).q ∧ g.wx n e ≤ g.S ^ 3, m e) ≤
      (g.X.card : ℝ) * (49 * 2 ^ 22 * g.G * g.S ^ 4) := by
  let T := R.filter fun e => IsCoprime (n e).x (n e).q ∧ g.wx n e ≤ g.S ^ 3
  have hm : ∀ e ∈ T, e.1 ∈ g.X := fun e he => (l.mem e (mem_filter.mp he).1).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hm m, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => small_at (x := x) l ?_
  intro e he
  obtain ⟨heT, hex⟩ := mem_filter.mp he
  exact ⟨(mem_filter.mp heT).1, hex, (mem_filter.mp heT).2⟩

private def rev (n : V × V → Plane) (e : V × V) : Plane :=
  ⟨(n e.swap).q, (n e.swap).y, (n e.swap).x⟩

private theorem reverse_ledger (l : g.Ledger R m n) :
    g.Ledger (R.image Prod.swap) (m ∘ Prod.swap) (rev n) := by
  have hs (e) (he : e ∈ R.image Prod.swap) : e.swap ∈ R := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    simpa using ha
  exact ⟨fun e he => (l.mem _ (hs e he)).symm, fun e he => l.qpos _ (hs e he),
    fun e he => l.mpos _ (hs e he), fun e he => l.ybudget _ (hs e he),
    fun e he => l.xbudget _ (hs e he), fun e he => (l.compare _ (hs e he)).symm,
    fun e he => l.ybad _ (hs e he), fun e he => l.xbad _ (hs e he)⟩

private theorem other_losses (l : g.Ledger R m n) :
    (∑ e ∈ R with ¬ IsCoprime (n e).x (n e).q, m e) ≤
      (g.X.card : ℝ) * (147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge) ∧
    (∑ e ∈ R with IsCoprime (n e).y (n e).q ∧ g.wy n e ≤ g.S ^ 3, m e) ≤
      (g.X.card : ℝ) * (49 * 2 ^ 22 * g.G * g.S ^ 4) := by
  have hs := reverse_ledger l
  have hi : Set.InjOn Prod.swap (R : Set (V × V)) := Prod.swap_injective.injOn
  have hu := hs.unreduced
  have hw := small_loss hs
  rw [sum_filter, sum_image hi] at hu hw
  constructor
  · rw [sum_filter]
    simpa only [rev, Function.comp_apply, Prod.swap_swap] using hu
  · rw [sum_filter]
    refine le_trans (le_of_eq ?_) hw
    refine sum_congr rfl fun e _ => ?_
    simp only [rev, Function.comp_apply, Prod.swap_swap, Rich.System.wx, Rich.System.wy,
      Prod.fst_swap]
    split_ifs with h
    · exact ite_eq_left h
    · exact ite_eq_right h

/-- Charge failures to the offending endpoint, allowing more than one
charge on a pair but never deleting only a part of its path fiber. -/
theorem deletion_loss (l : g.Ledger R m n) :
    (∑ e ∈ R, m e) ≤ (∑ e ∈ R with g.good n e, m e) + (g.X.card : ℝ) *
      (2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge + 2 * 49 * 2 ^ 22 * g.G * g.S ^ 4) := by
  obtain ⟨h₁, h₂⟩ := other_losses l
  have hu := l.unreduced
  have hs := small_loss l
  have hsum := add_le_add (add_le_add h₁ hu) (add_le_add hs h₂)
  apply le_trans _ ((add_le_add (le_refl (∑ e ∈ R with g.good n e, m e)) hsum).trans_eq
    (by ring))
  rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have hm := l.mpos e he
  unfold Rich.System.good
  by_cases hx : IsCoprime (n e).x (n e).q <;> by_cases hy : IsCoprime (n e).y (n e).q <;>
    by_cases hu : g.wx n e ≤ g.S ^ 3 <;> by_cases hv : g.wy n e ≤ g.S ^ 3 <;>
    simp [hx, hy, ← not_le, hu, hv] <;> linarith only [hm]

/-- Summing over good ordered pairs counts exactly the paths with good ends. -/
theorem kept_mass (g : Rich.System V) (P : Finset (Route V)) (n : V × V → Plane) :
    (∑ e ∈ pairs P with g.good n e, mass P e) = ((g.kept P n).card : ℝ) := by
  have hm : ∀ p ∈ P, ends p ∈ pairs P := fun _ hp => mem_image_of_mem ends hp
  let f (e : V × V) : ℝ := if g.good n e then 1 else 0
  calc
    _ = ∑ e ∈ pairs P, ∑ _p ∈ P with ends _p = e, f e := by
      rw [sum_filter]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_const, nsmul_eq_mul]
      unfold f mass fiber
      split <;> simp
    _ = ∑ p ∈ P, f (ends p) := sum_fiberwise_of_maps_to' hm f
    _ = _ := by
      unfold f Rich.System.kept
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem pairs_mass (P : Finset (Route V)) : (∑ e ∈ pairs P, mass P e) = (P.card : ℝ) := by
  have hm : Set.MapsTo ends (P : Set (Route V)) (pairs P : Set (V × V)) :=
    fun _ hp => mem_image_of_mem ends hp
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  rfl

/-- Two losses of at most `E*D/16` leave at least `E*D/8` paths. -/
theorem kept_lower (h : g.Selected P) (l : g.Ledger (pairs P) (mass P) n)
    (hu : 2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge ≤ g.D ^ 2 / 16)
    (hs : 2 * 49 * 2 ^ 22 * g.G * g.S ^ 4 ≤ g.D ^ 2 / 16) :
    g.E * g.D / 8 ≤ ((g.kept P n).card : ℝ) := by
  have ht := deletion_loss l
  rw [pairs_mass, kept_mass] at ht
  have hid : (g.X.card : ℝ) * g.D ^ 2 = g.E * g.D := by
    unfold Rich.System.D
    by_cases hX : (g.X.card : ℝ) = 0
    · simp [hX]
    field_simp
  have hb := mul_le_mul_of_nonneg_left (add_le_add hu hs) (Nat.cast_nonneg (α := ℝ) g.X.card)
  linarith only [ht, hid, hb, h.total]

#print axioms small_loss
#print axioms deletion_loss
#print axioms kept_lower

end Goldbach19.RichDen
