import Goldbach19.RichModel
import Goldbach19.RichDenDelete

/-! # Mass of ordered pairs with unreduced second numerator -/

namespace Goldbach19.Rich.System

open Finset
open scoped Classical

variable {V : Type*} {g : System V} {R : Finset (V × V)}
  {m : V × V → ℝ} {n : V × V → Plane}

private theorem foldedCap (g : System V) :
    RichDen.RowCap g.X g.α g.A (2 * (49 * g.F)) g.G := by
  intro T hT q hq L hL hwidth hw
  rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [card_empty, Nat.cast_zero]
    exact mul_nonneg g.gpos hL
  obtain ⟨u, hu⟩ := hw y hy
  refine le_trans ?_ (g.count q hq L ((RichDen.W_pos _ _ _ hq).trans_le hu)
    (by linarith only [hwidth]))
  exact Nat.cast_le.mpr (card_le_card fun z hz => mem_filter.mpr ⟨hT hz, hw z hz⟩)

/-- At fixed `x,q` all pairs have the same first numerator. The folded
count costs one power of its weight, canceled by the mass budget. -/
private theorem Ledger.unreduced_row (h : g.Ledger R m n) {T : Finset (V × V)}
    {x : V} {q u : ℤ} (hq : 0 < q) (hu : g.w x q u ≤ g.F)
    (ht : ∀ e ∈ T, e ∈ R ∧ e.1 = x ∧ (n e).q = q ∧ ¬ IsCoprime (n e).y (n e).q) :
    (∑ e ∈ T, m e) ≤ 147 * 2 ^ 22 * g.G * g.S ^ 3 := by
  let w := g.w x q u
  have hw : 0 < w := RichDen.W_pos _ _ _ hq
  have uniq (e) (he : e ∈ T) : g.wx n e = w := by
    obtain ⟨heR, hex, heq, -⟩ := ht e he
    have hb := (h.xbudget e heR).1
    unfold wx at hb ⊢
    rw [hex, heq] at hb ⊢
    have hn := RichDen.numerator_unique g.apos (by linarith only [g.width, g.fpos]) hq hb hu
    rw [hn]
  have hi : Set.InjOn Prod.snd (T : Set (V × V)) := by
    intro e he f hf hef
    exact Prod.ext ((ht e he).2.1.trans (ht f hf).2.1.symm) hef
  have hqS : (q : ℝ) < g.S ^ 4 :=
    ((RichDen.le_W ..).trans hu).trans_lt (by linarith only [g.small, g.fpos])
  -- The second budget keeps the row strictly inside the range of foldedCap.
  let L := min (49 * w) g.F
  have hL : 0 ≤ L := le_min (by positivity) g.fpos.le
  have hcard : (T.card : ℝ) ≤ 3 * g.G * L / g.S := by
    rw [← card_image_of_injOn hi]
    apply RichDen.card_unreduced (foldedCap g) g.scales.one_le g.gpos hq hqS hL
      (by linarith only [show L ≤ g.F from min_le_right _ _, g.fpos])
    · intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      exact (h.mem e (ht e he).1).2
    · intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      obtain ⟨heR, _, heq, hbad⟩ := ht e he
      obtain ⟨p, hp, hSp, hpq, hpy⟩ := h.ybad e heR hbad
      have hwy := (h.compare e heR).2
      rw [uniq e he] at hwy
      have hb : g.wy n e ≤ L := le_min hwy (h.ybudget e heR).1
      rw [← heq]
      exact ⟨(n e).y, hb, p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, Int.natCast_dvd.mp hpq, (Int.natAbs_pos.mpr (h.qpos e heR).ne').ne'⟩, hSp⟩, hpy⟩
  have hs := g.spos
  have hg := g.gpos
  have hc : (T.card : ℝ) ≤ 3 * g.G * (49 * w) / g.S :=
    hcard.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hs.le)
  apply (mul_le_mul_iff_left₀ hw).mp
  calc
    _ = ∑ e ∈ T, m e * w := sum_mul ..
    _ ≤ ∑ _e ∈ T, 2 ^ 22 * g.S ^ 4 := by
      refine sum_le_sum fun e he => ?_
      rw [← uniq e he]
      exact (h.xbudget e (ht e he).1).2
    _ = (T.card : ℝ) * (2 ^ 22 * g.S ^ 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * g.G * (49 * w) / g.S * (2 ^ 22 * g.S ^ 4) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp; ring

private theorem Ledger.unreduced_at (h : g.Ledger R m n) {x : V} (hx : x ∈ g.X)
    {T : Finset (V × V)} (ht : ∀ e ∈ T, e ∈ R ∧ e.1 = x ∧ ¬ IsCoprime (n e).y (n e).q) :
    (∑ e ∈ T, m e) ≤ 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge := by
  let d (e : V × V) := (n e).q
  let Q := T.image d
  have den (q) (hq : q ∈ Q) : 0 < q ∧ ∃ u : ℤ, RichDen.W g.A (g.α x) q u ≤ g.F := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    obtain ⟨heR, hex, -⟩ := ht e he
    refine ⟨h.qpos e heR, (n e).x, ?_⟩
    rw [← hex]
    exact (h.xbudget e heR).1
  have hc : (Q.card : ℝ) ≤ g.charge :=
    RichDen.card_denominators Q g.apos g.hpos g.fpos.le (g.height x hx) den
  have hmap : ∀ e ∈ T, d e ∈ Q := fun _ he => mem_image_of_mem d he
  rw [← sum_fiberwise_of_maps_to hmap m]
  let C := 147 * 2 ^ 22 * g.G * g.S ^ 3
  calc
    _ ≤ ∑ _q ∈ Q, C := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq0, u, hu⟩ := den q hq
      apply h.unreduced_row (x := x) hq0 hu
      intro e he
      obtain ⟨heT, heq⟩ := mem_filter.mp he
      obtain ⟨heR, hex, hbad⟩ := ht e heT
      exact ⟨heR, hex, heq, hbad⟩
    _ = C * (Q.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by have := g.spos; have := g.gpos; positivity)

/-- One direction of the unreduced-pair loss, before any small-weight deletion. -/
theorem Ledger.unreduced (h : g.Ledger R m n) :
    (∑ e ∈ R.filter (fun e => ¬ IsCoprime (n e).y (n e).q), m e) ≤
      (g.X.card : ℝ) * (147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge) := by
  let T := R.filter fun e => ¬ IsCoprime (n e).y (n e).q
  have hm : ∀ e ∈ T, e.1 ∈ g.X := fun e he => (h.mem e (mem_filter.mp he).1).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hm m, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => h.unreduced_at hx ?_
  intro e he
  obtain ⟨heT, hex⟩ := mem_filter.mp he
  exact ⟨(mem_filter.mp heT).1, hex, (mem_filter.mp heT).2⟩

#print axioms Ledger.unreduced

end Goldbach19.Rich.System
