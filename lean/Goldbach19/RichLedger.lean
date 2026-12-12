import Goldbach19.RichModel
import Goldbach19.RichDenDelete

/-! # Assigning a primitive plane to each ordered pair of rich endpoints -/

namespace Goldbach19.Rich.System

open Finset GraphBounds RichPair
open scoped Classical

variable {V : Type*} {g : System V} {P : Finset (Route V)} {e : V × V}

private theorem large_prime {x y q u j : ℤ} {a b : ℕ} (hq : 0 < q)
    (hp : RichPlane.Primitive q x y) (ha : RichLift.Label g.S a) (hb : RichLift.Label g.S b)
    (he : u * x - (a : ℤ) * b * y = q * j) (hn : ¬ IsCoprime x q) : g.badPrime q x := by
  obtain ⟨p, hmem, hd⟩ := RichDen.large_factor hq hn hp he ha.prime hb.prime ha.lower hb.lower
  obtain ⟨hr, hs⟩ := mem_filter.mp hmem
  obtain ⟨hp', hq', _⟩ := Nat.mem_primeFactors.mp hr
  exact ⟨p, hp', hs, Int.natCast_dvd.mpr hq', hd⟩

private theorem endpoint_budget {m w : ℝ} (hm : g.K ≤ m) (hw : 0 < w)
    (hb : m * w ≤ 512 * g.S ^ 4) : w ≤ g.F ∧ m * w ≤ 2 ^ 22 * g.S ^ 4 := by
  have hh : m * w ≤ 2 ^ 22 * g.S ^ 4 :=
    hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  refine ⟨?_, hh⟩
  rw [g.budget, ← mul_div_assoc]
  apply (le_div_iff₀ g.kpos).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hm hw.le).trans hh

theorem fiber_ends (P : Finset (Route V)) (p : Route V) :
    fiber P (ends p) = sameEnds P p := by
  ext r
  simp only [fiber, sameEnds, ends, mem_filter, Prod.mk.injEq, eq_comm (a := r.x),
    eq_comm (a := r.y)]

private structure Certified (g : System V) (P : Finset (Route V)) (e : V × V) (d : Plane) : Prop where
  qpos : 0 < d.q
  plane : ∀ p ∈ fiber P e, (products p).1 * d.x - (products p).2 * d.y = d.q * g.J p
  left : g.w e.1 d.q d.x ≤ g.F ∧ mass P e * g.w e.1 d.q d.x ≤ 2 ^ 22 * g.S ^ 4
  right : g.w e.2 d.q d.y ≤ g.F ∧ mass P e * g.w e.2 d.q d.y ≤ 2 ^ 22 * g.S ^ 4
  compare : g.w e.1 d.q d.x ≤ 49 * g.w e.2 d.q d.y ∧ g.w e.2 d.q d.y ≤ 49 * g.w e.1 d.q d.x
  xbad : ¬ IsCoprime d.x d.q → g.badPrime d.q d.x
  ybad : ¬ IsCoprime d.y d.q → g.badPrime d.q d.y

private theorem certify (h : g.Selected P) (he : e ∈ pairs P) :
    ∃ d : Plane, Certified g P e d := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  let T := fiber P (ends p)
  have hr (r) (hr : r ∈ T) := h.row r (mem_filter.mp hr).1
  have hs (r) (hr : r ∈ T) := h.sep r (mem_filter.mp hr).1
  have hxy (r) (hr : r ∈ T) : r.x = p.x ∧ r.y = p.y := Prod.mk.inj (mem_filter.mp hr).2
  have hmul : T.card ≤ 4 * (T.image products).card := g.four hr hs
    (fun r h₁ s h₂ => (hxy r h₁).1.trans (hxy s h₂).1.symm)
    (fun r h₁ s h₂ => (hxy r h₁).2.trans (hxy s h₂).2.symm)
  have hm : g.K ≤ (T.card : ℝ) := by rw [show T = _ from fiber_ends P p]; exact h.many p hp
  have h8 : 8 ≤ T.card := by exact_mod_cast (show (8 : ℝ) ≤ T.card by linarith [g.rich])
  let U (r : Route V) := (products r).1
  let W (r : Route V) := (products r).2
  have hu : ∀ r ∈ T, g.S ^ 2 ≤ (U r : ℝ) ∧ (U r : ℝ) < 4 * g.S ^ 2 := by
    intro r ht
    have a := (g.edge (hr r ht).1).1
    have b := (g.edge (hr r ht).2.2.1).1
    simpa only [U, products, Int.cast_mul, Int.cast_natCast] using RichLift.label_product g.spos a b
  have hv : ∀ r ∈ T, g.S ^ 2 ≤ (W r : ℝ) ∧ (W r : ℝ) < 4 * g.S ^ 2 := by
    intro r ht
    have a := (g.edge (hr r ht).1).2.1
    have b := (g.edge (hr r ht).2.2.1).2.1
    simpa only [W, products, Int.cast_mul, Int.cast_natCast] using RichLift.label_product g.spos a b
  have hprim : ∀ r ∈ T, IsCoprime (U r) (W r) := by
    intro r ht
    obtain ⟨s, t, _⟩ := g.edge (hr r ht).1
    obtain ⟨l, f, _⟩ := g.edge (hr r ht).2.2.1
    obtain ⟨a, b, c, d⟩ := hs r ht
    exact PathArithmetic.primitive_of_primes s.prime l.prime t.prime f.prime a c d b
  have herr : ∀ r ∈ T, |(U r : ℝ) * g.α p.x - W r * g.α p.y - g.J r| ≤ 12 / (1024 * g.B) := by
    intro r ht
    obtain ⟨_, t, _, _, h₁⟩ := g.edge (hr r ht).1
    obtain ⟨l, _, _, _, h₂⟩ := g.edge (hr r ht).2.2.1
    rw [← (hxy r ht).1, ← (hxy r ht).2]
    exact RichLift.path_error g.scales t l h₁ h₂
  obtain ⟨q, x, y, hq, hpr, hpl, wx, wy, hxy', hyx'⟩ := RichPlane.rich_plane g.spos
    g.scales.bpos (g.scales.fourth g.fine) g.apos.le g.upper hu hv hprim herr h8 hmul
  have hx : 0 < RichPair.W g.A (g.α p.x) q x := W_pos hq
  have hy : 0 < RichPair.W g.A (g.α p.y) q y := W_pos hq
  obtain ⟨s, t, _⟩ := g.edge (h.row p hp).1
  obtain ⟨l, f, _⟩ := g.edge (h.row p hp).2.2.1
  have he := hpl p (mem_filter.mpr ⟨hp, rfl⟩)
  refine ⟨⟨q, x, y⟩, hq, hpl, endpoint_budget hm hx wx, endpoint_budget hm hy wy,
    ⟨hxy'.trans (mul_le_mul_of_nonneg_right (by norm_num) hy.le),
      hyx'.trans (mul_le_mul_of_nonneg_right (by norm_num) hx.le)⟩,
    large_prime hq hpr t f he, ?_⟩
  have hpr' : RichPlane.Primitive q y x := by
    obtain ⟨a, b, c, h⟩ := hpr
    exact ⟨a, c, b, by linear_combination h⟩
  have he' : W p * y - U p * x = q * (-g.J p) := by linear_combination -he
  exact large_prime hq hpr' s l he'

/-- The denominator and both numerators depend only on the ordered endpoints,
not on the path chosen between them. -/
theorem Selected.ledger (h : g.Selected P) :
    ∃ n : V × V → Plane, g.Ledger (pairs P) (mass P) n ∧ g.realizes P n := by
  choose! n hn using fun e he => certify h (e := e) he
  refine ⟨n, ⟨?_, fun e he => (hn e he).qpos, fun _ _ => Nat.cast_nonneg _,
    fun e he => (hn e he).left, fun e he => (hn e he).right, fun e he => (hn e he).compare,
    fun e he => (hn e he).xbad, fun e he => (hn e he).ybad⟩, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact ⟨(h.mem p hp).1, (h.mem p hp).2.2⟩
  · intro p hp
    exact (hn (ends p) (mem_image_of_mem ends hp)).plane p (mem_filter.mpr ⟨hp, rfl⟩)

#print axioms Selected.ledger

end Goldbach19.Rich.System
