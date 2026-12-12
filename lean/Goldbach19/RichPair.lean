import Goldbach19.RichPairHeight
import Goldbach19.GraphBounds

/-!
# Compatible partners at fixed endpoints of a denominator row

The multiplicity hypothesis belongs to the original graph, not to the
integer equations alone. The capacity is for the entire row, while exclusions
are counted only among the selected paths with the same ordered endpoints.
-/

namespace Goldbach19.RichPair

open GraphBounds Finset
open scoped Classical

variable {V : Type*} {out : Row V ℕ} {P : Finset (GraphBounds.Path V ℕ)}
  {S A E K : ℝ} {α : V → ℝ} {q : ℤ} {h : V → ℤ} {p : GraphBounds.Path V ℕ}

def products (p : GraphBounds.Path V ℕ) : ℤ × ℤ :=
  ((p.s : ℤ) * p.l, (p.t : ℤ) * p.f)

/-- Required on every fixed-endpoint subfamily, in particular those
sharing one specified label. This property passes to subrows. -/
def Four (out : Row V ℕ) : Prop :=
  ∀ ⦃T : Finset (GraphBounds.Path V ℕ)⦄, (∀ p ∈ T, InRow out p) →
    (∀ p ∈ T, Separated p) → (∀ p ∈ T, ∀ r ∈ T, p.x = r.x) →
    (∀ p ∈ T, ∀ r ∈ T, p.y = r.y) → T.card ≤ 4 * (T.image products).card

theorem Four.subrow {out' : Row V ℕ} (hf : Four out) (hs : ∀ v, out' v ⊆ out v) :
    Four out' := by
  intro T ht
  exact hf fun p hp => ⟨hs _ (ht p hp).1, hs _ (ht p hp).2.1,
    hs _ (ht p hp).2.2.1, hs _ (ht p hp).2.2.2⟩

structure RowData (out : Row V ℕ) (S A E : ℝ) (α : V → ℝ) (q : ℤ) (h : V → ℤ) : Prop where
  spos : 0 < S
  qpos : 0 < q
  error : E ≤ 48
  four : Four out
  lower : ∀ ⦃u v s t⦄, (v, s, t) ∈ out u → S ≤ (s : ℝ) ∧ S ≤ (t : ℝ)
  reduced : ∀ ⦃u v s t⦄, (v, s, t) ∈ out u → IsCoprime (h u) q
  datum : ∀ p : GraphBounds.Path V ℕ, InRow out p → Separated p →
    Datum S A (α p.x) (α p.y) E q (h p.x) (h p.y) (products p).1 (products p).2

theorem between_spec {u v : V} (hp : p ∈ between out u v) :
    InRow out p ∧ Separated p ∧ p.x = u ∧ p.y = v := by
  obtain ⟨hp', hr, hs⟩ := mem_filter.mp hp
  obtain ⟨e, _, rfl⟩ := mem_image.mp hp'
  exact ⟨hr, hs, rfl, rfl⟩

namespace RowData

variable (d : RowData out S A E α q h)
include d

private theorem image_data {u v : V} (ht : ∀ r ∈ P, InRow out r ∧ Separated r ∧
    r.x = u ∧ r.y = v) (w : ℤ × ℤ) (hw : w ∈ P.image products) :
    Datum S A (α u) (α v) E q (h u) (h v) w.1 w.2 := by
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hw
  obtain ⟨hr', hs, rfl, rfl⟩ := ht r hr
  exact d.datum r hr' hs

private theorem four_paths {u v : V} (ht : ∀ r ∈ P, InRow out r ∧ Separated r ∧
    r.x = u ∧ r.y = v) : P.card ≤ 4 * (P.image products).card :=
  d.four (fun r hr => (ht r hr).1) (fun r hr => (ht r hr).2.1)
    (fun r hr t ht' => (ht r hr).2.2.1.trans (ht t ht').2.2.1.symm)
    (fun r hr t ht' => (ht r hr).2.2.2.trans (ht t ht').2.2.2.symm)

/-- Count the enlarged row, including the rotated paths. An empty family
does not require an incident edge or a reduced numerator. -/
theorem between_card (u v : V) : (between out u v).card ≤
    12 * (2 * ⌊400 * S ^ 4 / W A (α u) q (h u)⌋₊ + 1) := by
  rcases (between out u v).eq_empty_or_nonempty with he | ⟨r, hr⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  obtain ⟨hr', _, hu, _⟩ := between_spec hr
  have hx := d.reduced hr'.1
  rw [hu] at hx
  have ht := fun r (hr : r ∈ between out u v) => between_spec hr
  have hcount := card_row_products d.spos d.qpos hx d.error _ (d.image_data ht)
  refine (d.four_paths ht).trans ((Nat.mul_le_mul_left 4 hcount).trans ?_)
  rw [← mul_assoc]
  exact le_rfl

theorem capacity (u v : V) (hw : W A (α u) q (h u) ≤ S ^ 4) :
    ((between out u v).card : ℝ) ≤ 2 ^ 24 * S ^ 4 / W A (α u) q (h u) := by
  have hpos : 0 < W A (α u) q (h u) := W_pos d.qpos
  have hone : 1 ≤ S ^ 4 / W A (α u) q (h u) := (one_le_div hpos).mpr hw
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 400 * S ^ 4 / W A (α u) q (h u))
  calc
    _ ≤ 12 * (2 * (⌊400 * S ^ 4 / W A (α u) q (h u)⌋₊ : ℝ) + 1) := by
      exact_mod_cast d.between_card u v
    _ ≤ 2 ^ 24 * S ^ 4 / W A (α u) q (h u) := by
      simp only [mul_div_assoc] at hfloor ⊢
      linarith only [hone, hfloor]

private theorem shared_card {a : ℕ} (ha : S ≤ (a : ℝ)) (hr : InRow out p)
    (hs : Separated p) (hw : S ^ 3 ≤ W A (α p.x) q (h p.x))
    (ht : ∀ r ∈ P, InRow out r ∧ Separated r ∧ r.x = p.x ∧ r.y = p.y)
    (hshared : ∀ r ∈ P, ((a : ℤ) ∣ (products p).1 ∧ (a : ℤ) ∣ (products r).1) ∨
      ((a : ℤ) ∣ (products p).2 ∧ (a : ℤ) ∣ (products r).2)) : P.card ≤ 9612 := by
  have hlabel : S ≤ ((a : ℤ) : ℝ) := by simpa using ha
  have hcount := card_shared_products d.spos d.qpos (d.reduced hr.1) (d.reduced hr.2.2.2)
    d.error hw hlabel (d.datum p hr hs) _ (d.image_data ht) (by
      intro w hw'
      obtain ⟨r, hr', rfl⟩ := mem_image.mp hw'
      exact hshared r hr')
  exact (d.four_paths ht).trans (Nat.mul_le_mul_left 4 hcount)

/-- A union bound over the four positions. Repeated labels on one side
are allowed, and no exclusion is imposed on opposite positions. -/
theorem incompatible_card (hr : ∀ r ∈ P, InRow out r) (hs : ∀ r ∈ P, Separated r)
    (hp : p ∈ P) (hw : S ^ 3 ≤ W A (α p.x) q (h p.x)) :
    ((sameEnds P p).filter fun r => ¬ Compatible p r).card ≤ 38448 := by
  let B := fun a : ℕ => (sameEnds P p).filter fun r =>
    ((a : ℤ) ∣ (products p).1 ∧ (a : ℤ) ∣ (products r).1) ∨
    ((a : ℤ) ∣ (products p).2 ∧ (a : ℤ) ∣ (products r).2)
  have hb (a : ℕ) (ha : S ≤ (a : ℝ)) : (B a).card ≤ 9612 := by
    refine d.shared_card ha (hr p hp) (hs p hp) hw ?_ (fun r h => (mem_filter.mp h).2)
    intro r hh
    obtain ⟨hr', hx, hy⟩ := mem_filter.mp (mem_filter.mp hh).1
    exact ⟨hr r hr', hs r hr', hx.symm, hy.symm⟩
  have hsub : ((sameEnds P p).filter fun r => ¬ Compatible p r) ⊆
      (B p.s ∪ B p.t) ∪ (B p.l ∪ B p.f) := by
    intro r hh
    obtain ⟨hr', hbad⟩ := mem_filter.mp hh
    simp only [mem_union]
    by_cases h₁ : p.s = r.s
    · refine Or.inl (Or.inl (mem_filter.mpr ⟨hr', Or.inl ⟨dvd_mul_right _ _, ?_⟩⟩))
      rw [h₁]; exact dvd_mul_right _ _
    by_cases h₂ : p.t = r.t
    · refine Or.inl (Or.inr (mem_filter.mpr ⟨hr', Or.inr ⟨dvd_mul_right _ _, ?_⟩⟩))
      rw [h₂]; exact dvd_mul_right _ _
    by_cases h₃ : p.l = r.l
    · refine Or.inr (Or.inl (mem_filter.mpr ⟨hr', Or.inl ⟨dvd_mul_left _ _, ?_⟩⟩))
      rw [h₃]; exact dvd_mul_left _ _
    have h₄ : p.f = r.f := by_contra fun hne => hbad ⟨h₁, h₂, h₃, hne⟩
    refine Or.inr (Or.inr (mem_filter.mpr ⟨hr', Or.inr ⟨dvd_mul_left _ _, ?_⟩⟩))
    rw [h₄]; exact dvd_mul_left _ _
  obtain ⟨a, b⟩ := d.lower (hr p hp).1
  obtain ⟨c, e⟩ := d.lower (hr p hp).2.2.1
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hb _ a) (hb _ b)))
      ((card_union_le _ _).trans (Nat.add_le_add (hb _ c) (hb _ e)))))

/-- The real lower bound can be passed to rotation without a floor loss. -/
theorem partners (hr : ∀ r ∈ P, InRow out r) (hs : ∀ r ∈ P, Separated r)
    (hK : 76896 ≤ K) (hp : p ∈ P) (hw : S ^ 3 ≤ W A (α p.x) q (h p.x))
    (hrich : K ≤ ((sameEnds P p).card : ℝ)) :
    K / 2 ≤ (((sameEnds P p).filter (Compatible p)).card : ℝ) := by
  have hb : (((sameEnds P p).filter fun r => ¬ Compatible p r).card : ℝ) ≤ 38448 := by
    exact_mod_cast d.incompatible_card hr hs hp hw
  have he := card_filter_add_card_filter_not (s := sameEnds P p) (Compatible p)
  rw [← he, Nat.cast_add] at hrich
  linarith only [hK, hb, hrich]

end RowData

#print axioms RowData.between_card
#print axioms RowData.capacity
#print axioms RowData.incompatible_card
#print axioms RowData.partners

end Goldbach19.RichPair
