import Goldbach19.LiftGraphTable
import Goldbach19.GraphBounds
import Goldbach19.PathArithmetic

/-! # The contact row retains multiplicity at most four at fixed products -/

namespace Goldbach19.LiftGraph

open Finset GraphBounds
open scoped Classical

abbrev ContactPath := GraphBounds.Path (ℕ × ℕ) ℕ

def products (r : ContactPath) : ℤ × ℤ :=
  ((r.s : ℤ) * r.l, (r.t : ℤ) * r.f)

def Supports (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (A : Finset ℕ)
    (out : Row (ℕ × ℕ) ℕ) : Prop :=
  ∀ ⦃x y p q⦄, (y, p, q) ∈ out x → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧
    (x.1, p) ∈ I ∧ (x.2, p) ∈ I ∧ (y.1, q) ∈ I ∧ (y.2, q) ∈ I ∧
      contact g p x = contact g q y

variable {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {A : Finset ℕ}
  {out : Row (ℕ × ℕ) ℕ} {r r' : ContactPath} {P : Finset ContactPath}

theorem Supports.labels (h : Supports I g A out) (hr : InRow out r) :
    r.s ∈ A ∧ r.t ∈ A ∧ r.l ∈ A ∧ r.f ∈ A :=
  ⟨(h hr.1).1, (h hr.1).2.1, (h hr.2.2.1).1, (h hr.2.2.1).2.1⟩

theorem Supports.primitive (h : Supports I g A out) (ha : ∀ p ∈ A, Nat.Prime p)
    (hr : InRow out r) (hs : Separated r) : IsCoprime (products r).1 (products r).2 := by
  obtain ⟨a, b, c, d⟩ := h.labels hr
  exact PathArithmetic.primitive_of_primes (ha _ a) (ha _ c) (ha _ b) (ha _ d)
    hs.1 hs.2.2.1 hs.2.2.2 hs.2.1

/-- Both coordinates of the middle vertex see the same two different primes. -/
theorem Supports.unique_path (h : Supports I g A out) (ht : TwoCells I g)
    (hr : InRow out r) (hr' : InRow out r') (hsep : Separated r)
    (hx : r.x = r'.x) (hy : r.y = r'.y)
    (hs : r.s = r'.s) (ht' : r.t = r'.t) (hl : r.l = r'.l) (hf : r.f = r'.f) : r = r' := by
  rcases r with ⟨x, z, y, s, t, l, f⟩
  rcases r' with ⟨x', z', y', s', t', l', f'⟩
  dsimp only at hx hy hs ht' hl hf
  subst x' y' s' t' l' f'
  obtain ⟨_, _, _, _, _, hz₁, hz₂, h₁⟩ := h hr.1
  obtain ⟨_, _, _, hw₁, hw₂, _, _, h₂⟩ := h hr.2.2.1
  obtain ⟨_, _, _, _, _, hz₁', hz₂', h₁'⟩ := h hr'.1
  obtain ⟨_, _, _, hw₁', hw₂', _, _, h₂'⟩ := h hr'.2.2.1
  have he := h₁.symm.trans h₁'
  have he' := h₂.trans h₂'.symm
  have hne : t ≠ l := hsep.2.2.2.symm
  have hz : z = z' := Prod.ext
    (ht hne hz₁ hz₁' hw₁ hw₁' (congrArg Prod.fst he) (congrArg Prod.fst he'))
    (ht hne hz₂ hz₂' hw₂ hw₂' (congrArg Prod.snd he) (congrArg Prod.snd he'))
  rw [hz]

private theorem product_label {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (h : (a : ℤ) * b = (c : ℤ) * d) : a ∈ ({c, d} : Finset ℕ) := by
  have he : a * b = c * d := by exact_mod_cast h
  have hv : a ∣ c * d := ⟨b, he.symm⟩
  simpa only [mem_insert, mem_singleton, Nat.prime_dvd_prime_iff_eq ha hc,
    Nat.prime_dvd_prime_iff_eq ha hd] using ha.dvd_mul.mp hv

private theorem product_cancel {a b c d : ℕ} (ha : a.Prime) (he : a = c)
    (h : (a : ℤ) * b = (c : ℤ) * d) : b = d := by
  subst c
  exact Nat.eq_of_mul_eq_mul_left ha.pos (by exact_mod_cast h)

theorem Supports.multiplicity (h : Supports I g A out) (ht : TwoCells I g)
    (ha : ∀ p ∈ A, Nat.Prime p) (hr : ∀ r ∈ P, InRow out r)
    (hs : ∀ r ∈ P, Separated r)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, r.x = r'.x) (hy : ∀ r ∈ P, ∀ r' ∈ P, r.y = r'.y)
    (u : ℤ × ℤ) (hu : u ∈ P.image products) :
    (P.filter fun r => products r = u).card ≤ 4 := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
  obtain ⟨a, b, c, d⟩ := h.labels (hr q hq)
  let T := ({q.s, q.l} : Finset ℕ) ×ˢ ({q.t, q.f} : Finset ℕ)
  have hT : T.card ≤ 4 := by
    rw [show T = _ from rfl, card_product]
    exact Nat.mul_le_mul card_le_two card_le_two
  refine le_trans ?_ hT
  apply card_le_card_of_injOn (fun r : ContactPath => (r.s, r.t))
  · intro r hmem
    obtain ⟨hp, he⟩ := mem_filter.mp hmem
    obtain ⟨a', b', _, _⟩ := h.labels (hr r hp)
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact mem_product.mpr ⟨product_label (ha _ a') (ha _ a) (ha _ c) h₁,
      product_label (ha _ b') (ha _ b) (ha _ d) h₂⟩
  · intro r hmem r' hmem' he
    obtain ⟨hp, he₁⟩ := mem_filter.mp hmem
    obtain ⟨hp', he₂⟩ := mem_filter.mp hmem'
    obtain ⟨a', b', _, _⟩ := h.labels (hr r hp)
    have h₁ := congrArg Prod.fst (he₁.trans he₂.symm)
    have h₂ := congrArg Prod.snd (he₁.trans he₂.symm)
    have h₃ := congrArg Prod.fst he
    have h₄ := congrArg Prod.snd he
    exact h.unique_path ht (hr r hp) (hr r' hp') (hs r hp) (hx r hp r' hp')
      (hy r hp r' hp') h₃ h₄ (product_cancel (ha _ a') h₃ h₁) (product_cancel (ha _ b') h₄ h₂)

/-- The same statement applies to all separated paths in a rotated row. -/
theorem Supports.card_products (h : Supports I g A out) (ht : TwoCells I g)
    (ha : ∀ p ∈ A, Nat.Prime p) (hr : ∀ r ∈ P, InRow out r)
    (hs : ∀ r ∈ P, Separated r)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, r.x = r'.x) (hy : ∀ r ∈ P, ∀ r' ∈ P, r.y = r'.y) :
    P.card ≤ 4 * (P.image products).card := by
  calc
    _ = ∑ u ∈ P.image products, (P.filter fun r => products r = u).card :=
      card_eq_sum_card_fiberwise fun _ => mem_image_of_mem products
    _ ≤ ∑ _u ∈ P.image products, 4 := sum_le_sum (h.multiplicity ht ha hr hs hx hy)
    _ = _ := by simp [mul_comm]

end Goldbach19.LiftGraph
