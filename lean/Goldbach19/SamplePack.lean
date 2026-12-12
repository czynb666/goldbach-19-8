import Goldbach19.SampleTable

/-! # Packing prime-labelled observations in a subtable

On the nondividing part, a second partition by rational image reduces the
energy to the number of ordered collisions. On the dividing part we bound
the number of rows per cell and the number of rows in total separately. -/

namespace Goldbach19.Sample

open Collision Finset AddCircle
open scoped Classical

private theorem card_by_fibres {α β : Type} [DecidableEq β] {A : Finset α}
    {B : Finset β} {M : ℝ} (f : α → β) (hf : ∀ a ∈ A, f a ∈ B)
    (hm : ∀ b ∈ B, ((A.filter fun a => f a = b).card : ℝ) ≤ M) :
    (A.card : ℝ) ≤ B.card * M := by
  rw [card_eq_sum_card_fiberwise (s := A) (t := B) (f := f) (fun a ha => hf a ha),
    Nat.cast_sum]
  apply (sum_le_sum hm).trans_eq
  rw [sum_const, nsmul_eq_mul]

private def eqPairs {α β : Type} [DecidableEq β] (A : Finset α) (f : α → β) :=
  (A ×ˢ A).filter fun z => f z.1 = f z.2

private theorem mem_eqPairs {α β : Type} [DecidableEq β] {A : Finset α}
    {f : α → β} {z : α × α} :
    z ∈ eqPairs A f ↔ z.1 ∈ A ∧ z.2 ∈ A ∧ f z.1 = f z.2 := by
  rw [eqPairs, mem_filter, mem_product, and_assoc]

private theorem card_sq_le_pairs {α β : Type} [DecidableEq β] (A : Finset α) (f : α → β) :
    (A.card : ℝ)^2 ≤ (A.image f).card * ((eqPairs A f).card : ℝ) := by
  have hp : ((eqPairs A f).card : ℝ) =
      ∑ x ∈ A.image f, ((A.filter fun a => f a = x).card : ℝ)^2 := by
    rw [card_eq_sum_card_fiberwise (s := eqPairs A f) (t := A.image f)
      (f := fun z => f z.1) (fun z hz => mem_image_of_mem f (mem_eqPairs.mp hz).1),
      Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    have he : ((eqPairs A f).filter fun z => f z.1 = x) =
        (A.filter fun a => f a = x) ×ˢ (A.filter fun a => f a = x) := by
      ext z
      simp only [mem_filter, mem_eqPairs, mem_product]
      grind
    rw [he, card_product, Nat.cast_mul, sq]
  rw [hp, card_eq_sum_card_fiberwise (s := A) (t := A.image f) (f := f)
    (fun a ha => mem_image_of_mem f ha), Nat.cast_sum]
  exact sq_sum_le_card_mul_sum_sq

variable {J : Finset ℕ} {K S : ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
  {q : ℕ → ℕ} {r : ℕ × ℕ → AddCircle (1:ℝ)} {T L : ℝ}

private theorem energy_le_pairs {M : ℝ} (hg : ∀ w ∈ I, g w < K)
    (hm : ∀ y ∈ range K, (((I.filter fun w => g w = y).image r).card : ℝ) ≤ M) :
    energy I g K ≤ M * ((eqPairs I (fun w => (g w, r w))).card : ℝ) := by
  rw [energy, card_eq_sum_card_fiberwise (s := eqPairs I (fun w => (g w, r w)))
    (t := range K) (f := fun z => g z.1)
    (fun z hz => mem_range.mpr (hg _ (mem_eqPairs.mp hz).1)), Nat.cast_sum, mul_sum]
  refine sum_le_sum fun y hy => ?_
  have he : ((eqPairs I (fun w => (g w, r w))).filter fun z => g z.1 = y) =
      eqPairs (I.filter fun w => g w = y) r := by
    ext z
    simp only [mem_filter, mem_eqPairs, Prod.mk.injEq]
    grind
  rw [he]
  exact (card_sq_le_pairs _ r).trans (mul_le_mul_of_nonneg_right (hm y hy) (Nat.cast_nonneg _))

/-- Rows with a label not dividing the original denominator. -/
def nondivRows (I : Finset (ℕ × ℕ)) (q : ℕ → ℕ) := I.filter fun w => ¬ w.2 ∣ q w.1

/-- Rows with a label dividing the original denominator. -/
def divRows (I : Finset (ℕ × ℕ)) (q : ℕ → ℕ) := I.filter fun w => w.2 ∣ q w.1

/-- An ordered off-diagonal collision in both the cell and the rational image. -/
def PackCollision (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (q : ℕ → ℕ)
    (r : ℕ × ℕ → AddCircle (1:ℝ)) (a b : ℕ × ℕ) : Prop :=
  a ∈ nondivRows I q ∧ b ∈ nondivRows I q ∧ a ≠ b ∧ g a = g b ∧ r a = r b

private theorem nondiv_pairs_le (hI : I ⊆ table J S)
    (hL : ∀ i ∈ J, ((J.filter fun j => q j = q i).card : ℝ) ≤ L)
    (heq : ∀ a b, PackCollision I g q r a b → q a.1 = q b.1)
    (hu : ∀ a b c d, PackCollision I g q r a b → PackCollision I g q r c d →
      a.1 = c.1 → b.1 = d.1 → a.2 = c.2 ∧ b.2 = d.2) :
    ((eqPairs (nondivRows I q) (fun w => (g w, r w))).card : ℝ) ≤
      I.card + J.card * L := by
  let P := eqPairs (nondivRows I q) (fun w => (g w, r w))
  let D := P.filter fun z => z.1 = z.2
  let O := P.filter fun z => z.1 ≠ z.2
  have hsplit : D.card + O.card = P.card :=
    card_filter_add_card_filter_not (s := P) (fun z => z.1 = z.2)
  have hd : D.card ≤ I.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (mem_filter.mp (mem_eqPairs.mp (mem_filter.mp hz).1).1).1
    · intro z hz u hu h
      exact Prod.ext h (((mem_filter.mp hz).2.symm.trans h).trans (mem_filter.mp hu).2)
  have hit (z : (ℕ × ℕ) × (ℕ × ℕ)) (hz : z ∈ O) : PackCollision I g q r z.1 z.2 := by
    obtain ⟨hp, hne⟩ := mem_filter.mp hz
    obtain ⟨ha, hb, h⟩ := mem_eqPairs.mp hp
    exact ⟨ha, hb, hne, congrArg Prod.fst h, congrArg Prod.snd h⟩
  have index (a : ℕ × ℕ) (ha : a ∈ nondivRows I q) : a.1 ∈ J :=
    (mem_product.mp (hI (mem_filter.mp ha).1)).1
  -- For a fixed first observation the second observation determines both labels.
  have ho : (O.card : ℝ) ≤ J.card * L := by
    apply card_by_fibres (fun z => z.1.1) (fun z hz => index _ (hit z hz).1)
    intro i hi
    refine le_trans (Nat.cast_le.mpr ?_) (hL i hi)
    apply card_le_card_of_injOn (fun z => z.2.1)
    · intro z hz
      obtain ⟨hz, hi'⟩ := mem_filter.mp hz
      have hc := hit z hz
      exact mem_filter.mpr ⟨index _ hc.2.1, (heq _ _ hc).symm.trans (congrArg q hi')⟩
    · intro z hz u hu' h
      obtain ⟨hz, hi'⟩ := mem_filter.mp hz
      obtain ⟨hu', hi''⟩ := mem_filter.mp hu'
      have hfst := hi'.trans hi''.symm
      obtain ⟨ha, hb⟩ := hu _ _ _ _ (hit z hz) (hit u hu') hfst h
      exact Prod.ext (Prod.ext hfst ha) (Prod.ext h hb)
  change (P.card : ℝ) ≤ _
  rw [← hsplit, Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr hd) ho

private theorem div_cell_le (hI : I ⊆ table J S) (hl : 0 ≤ L)
    (hL : ∀ i ∈ J, ((J.filter fun j => q j = q i).card : ℝ) ≤ L)
    (hd : ∀ a ∈ divRows I q, ∀ b ∈ divRows I q, r a = r b → a.2 = b.2 → q a.1 = q b.1)
    (y : ℕ) (hone : (((divRows I q).filter fun w => g w = y).image r).card ≤ 1) :
    n (divRows I q) g y ≤ (S:ℝ) * L := by
  let A := (divRows I q).filter fun w => g w = y
  have hA : A ⊆ table J S := (filter_subset _ _).trans ((filter_subset _ _).trans hI)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_band_le S)) hl)
  apply card_by_fibres (A := A) Prod.snd (fun w hw => (mem_product.mp (hA hw)).2)
  intro p _
  rcases (A.filter fun w => w.2 = p).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · rw [h, card_empty, Nat.cast_zero]
    exact hl
  obtain ⟨hb, hbp⟩ := mem_filter.mp hb
  refine le_trans (Nat.cast_le.mpr ?_) (hL b.1 (mem_product.mp (hA hb)).1)
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    obtain ⟨ha, hap⟩ := mem_filter.mp ha
    have hr := card_le_one.mp hone _ (mem_image_of_mem r ha) _ (mem_image_of_mem r hb)
    exact mem_filter.mpr ⟨(mem_product.mp (hA ha)).1,
      hd a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hr (hap.trans hbp.symm)⟩
  · intro a ha c hc he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)

private theorem div_total_le (hI : I ⊆ table J S)
    (htwo : ∀ i ∈ J, ((band S).filter fun p => p ∣ q i).card ≤ 2) :
    ((divRows I q).card : ℝ) ≤ (J.card:ℝ) * 2 := by
  apply card_by_fibres Prod.fst (fun w hw => (mem_product.mp (hI (mem_filter.mp hw).1)).1)
  intro i hi
  refine le_trans (Nat.cast_le.mpr ?_) (show (((band S).filter fun p => p ∣ q i).card : ℝ) ≤ 2
    by exact_mod_cast htwo i hi)
  apply card_le_card_of_injOn Prod.snd
  · intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨ha, hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_product.mp (hI ha)).2, he ▸ hd⟩
  · intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

private theorem energy_le_cap {M : ℝ} (hg : ∀ w ∈ I, g w < K)
    (hm : ∀ y ∈ range K, n I g y ≤ M) : energy I g K ≤ M * I.card := by
  have hc : (I.card : ℝ) = ∑ y ∈ range K, n I g y := by
    rw [card_eq_sum_card_fiberwise (s := I) (t := range K) (f := g)
      (fun w hw => mem_range.mpr (hg _ hw)), Nat.cast_sum]
    rfl
  rw [hc, mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hm y hy) (Nat.cast_nonneg _)

private theorem energy_split (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (K : ℕ) (q : ℕ → ℕ) :
    energy I g K ≤ 2 * (energy (nondivRows I q) g K + energy (divRows I q) g K) := by
  unfold energy
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hs : n (divRows I q) g y + n (nondivRows I q) g y = n I g y := by
    unfold n divRows nondivRows
    rw [filter_comm (fun w : ℕ × ℕ => w.2 ∣ q w.1),
      filter_comm (fun w : ℕ × ℕ => ¬ w.2 ∣ q w.1), ← Nat.cast_add,
      card_filter_add_card_filter_not]
  rw [← hs]
  nlinarith only [sq_nonneg (n (nondivRows I q) g y - n (divRows I q) g y)]

/-- The packing estimate (15), uniform over every subtable of `I`. The two
collisions in `hu` may take place in different cells and at different images. -/
theorem energy_pack (q : ℕ → ℕ) (r : ℕ × ℕ → AddCircle (1:ℝ))
    (hI : I ⊆ table J S) (hg : ∀ w ∈ I, g w < K)
    (hT : 0 ≤ T) (hTS : T ≤ S) (hl : 0 ≤ L)
    (hL : ∀ i ∈ J, ((J.filter fun j => q j = q i).card : ℝ) ≤ L)
    (himages : ∀ y ∈ range K,
      ((((nondivRows I q).filter fun w => g w = y).image r).card : ℝ) ≤ 21*T)
    (hone : ∀ y ∈ range K, (((divRows I q).filter fun w => g w = y).image r).card ≤ 1)
    (hd : ∀ a ∈ divRows I q, ∀ b ∈ divRows I q, r a = r b → a.2 = b.2 → q a.1 = q b.1)
    (htwo : ∀ i ∈ J, ((band S).filter fun p => p ∣ q i).card ≤ 2)
    (heq : ∀ a b, PackCollision I g q r a b → q a.1 = q b.1)
    (hu : ∀ a b c d, PackCollision I g q r a b → PackCollision I g q r c d →
      a.1 = c.1 → b.1 = d.1 → a.2 = c.2 ∧ b.2 = d.2) :
    ∀ D ⊆ I, energy D g K ≤ 42*T*D.card + 46*(S:ℝ)*J.card*L := by
  intro D hD
  have hsub := hD.trans hI
  have hN : nondivRows D q ⊆ nondivRows I q := filter_subset_filter _ hD
  have hV : divRows D q ⊆ divRows I q := filter_subset_filter _ hD
  have liftHit (a b) (h : PackCollision D g q r a b) : PackCollision I g q r a b :=
    ⟨hN h.1, hN h.2.1, h.2.2⟩
  have hn : energy (nondivRows D q) g K ≤ 21*T*(D.card + J.card*L) := by
    refine (energy_le_pairs (r := r) (fun w hw => hg w (hD (mem_filter.mp hw).1))
      (fun y hy => le_trans ?_ (himages y hy))).trans ?_
    · exact Nat.cast_le.mpr (card_le_card (image_mono r (filter_subset_filter _ hN)))
    · exact mul_le_mul_of_nonneg_left (nondiv_pairs_le hsub hL
        (fun a b h => heq a b (liftHit a b h))
        (fun a b c d h k => hu a b c d (liftHit a b h) (liftHit c d k))) (by positivity)
  have hv : energy (divRows D q) g K ≤ (S:ℝ)*L*(J.card*2) := by
    refine le_trans (energy_le_cap (fun w hw => hg w (hD (mem_filter.mp hw).1)) ?_)
      (mul_le_mul_of_nonneg_left (div_total_le hsub htwo) (by positivity))
    intro y hy
    exact div_cell_le hsub hl hL (r := r) (fun a ha b hb => hd a (hV ha) b (hV hb)) y
      ((card_le_card (image_mono r (filter_subset_filter _ hV))).trans (hone y hy))
  apply (energy_split D g K q).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hn hv) (by norm_num : (0:ℝ) ≤ 2)).trans
  linarith only [mul_le_mul_of_nonneg_right hTS (show 0 ≤ (J.card:ℝ)*L by positivity)]

end Goldbach19.Sample
