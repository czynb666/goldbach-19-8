import Goldbach19.RichLift
import Goldbach19.RichPlane
import Goldbach19.RichPair
import Goldbach19.RichDen

/-!
# Finite rich-path data, ordered endpoint pairs and denominator rows

The rounding integer is stored on the original directed edge, independently
of any subsequently chosen denominator. Entire ordered pairs are assigned to
rows, so all of their original partners remain after selection.
-/

namespace Goldbach19.Rich

open Finset GraphBounds
open scoped Classical

noncomputable section

abbrev Route (V : Type*) := GraphBounds.Path V ℕ

structure System (V : Type*) where
  X : Finset V
  out : Row V ℕ
  α : V → ℝ
  j : V → V → ℕ → ℕ → ℤ
  S : ℝ
  B : ℝ
  Y : ℝ
  A : ℝ
  G : ℝ
  F : ℝ
  K : ℝ
  H : ℝ
  scales : RichLift.Scales S B Y
  fine : S ^ 5 ≤ Y
  shift : Y * S < A
  upper : A ≤ 4 * B * S ^ 2
  gpos : 0 ≤ G
  hpos : 0 < H
  rich : 76896 ≤ K
  budget : F = 2 ^ 22 * (S ^ 4 / K)
  small : 256 * F < S ^ 4
  narrow : 256 * F < B
  four : RichPair.Four out
  edge : ∀ ⦃u v s t⦄, (v, s, t) ∈ out u →
    RichLift.Label S s ∧ RichLift.Label S t ∧ s ≠ t ∧ j v u t s = -j u v s t ∧
    |(s : ℝ) * α u - t * α v - j u v s t| ≤ 3 / (1024 * Y)
  height : ∀ x ∈ X, ∀ q h : ℤ, 0 < q → H / 3 ≤ RichDen.W A (α x) q h
  count : ∀ q : ℤ, 0 < q → ∀ L : ℝ, 0 < L → L ≤ 49 * F →
    ((X.filter fun x => ∃ h : ℤ, RichDen.W A (α x) q h ≤ L).card : ℝ) ≤ G * L

variable {V : Type*}

def ends (p : Route V) := (p.x, p.y)
def pairs (P : Finset (Route V)) := P.image ends
def fiber (P : Finset (Route V)) (e : V × V) := P.filter fun p => ends p = e
def mass (P : Finset (Route V)) (e : V × V) : ℝ := (fiber P e).card

structure Plane where
  q : ℤ
  x : ℤ
  y : ℤ
  deriving Inhabited

namespace System

variable (g : System V)

def E := ∑ z ∈ g.X, ((g.out z).card : ℝ)
def D := g.E / g.X.card
def Z := g.S ^ 4 / g.K
def charge := 3 * g.F / g.H + 2 * g.F ^ 2 / g.A
def w (z : V) (q h : ℤ) := RichDen.W g.A (g.α z) q h
def wx (n : V × V → Plane) (e : V × V) := g.w e.1 (n e).q (n e).x
def wy (n : V × V → Plane) (e : V × V) := g.w e.2 (n e).q (n e).y
def J (p : Route V) := (p.l : ℤ) * g.j p.x p.z p.s p.t + (p.t : ℤ) * g.j p.z p.y p.l p.f

lemma spos : 0 < g.S := g.scales.spos
lemma apos : 0 < g.A := (mul_pos g.scales.ypos g.spos).trans g.shift
lemma kpos : 0 < g.K := lt_of_lt_of_le (by norm_num) g.rich
lemma fpos : 0 < g.F := by
  rw [g.budget]
  have := g.spos
  have := g.kpos
  positivity
lemma width : 2 * (49 * g.F) < g.A := by
  have hBY := le_mul_of_one_le_left g.scales.bpos.le g.scales.one_le
  rw [← g.scales.grid] at hBY
  have h := hBY.trans (le_mul_of_one_le_right g.scales.ypos.le g.scales.one_le)
  linarith only [g.fpos, g.narrow, h, g.shift]

structure Selected (P : Finset (Route V)) : Prop where
  mem : ∀ p ∈ P, p.x ∈ g.X ∧ p.z ∈ g.X ∧ p.y ∈ g.X
  row : ∀ p ∈ P, InRow g.out p
  sep : ∀ p ∈ P, Separated p
  many : ∀ p ∈ P, g.K ≤ ((sameEnds P p).card : ℝ)
  total : g.E * g.D / 4 ≤ (P.card : ℝ)

def badPrime (q h : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ g.S ≤ (p : ℝ) ∧ (p : ℤ) ∣ q ∧ (p : ℤ) ∣ h

structure Ledger (R : Finset (V × V)) (m : V × V → ℝ) (n : V × V → Plane) : Prop where
  mem : ∀ e ∈ R, e.1 ∈ g.X ∧ e.2 ∈ g.X
  qpos : ∀ e ∈ R, 0 < (n e).q
  mpos : ∀ e ∈ R, 0 ≤ m e
  xbudget : ∀ e ∈ R, g.wx n e ≤ g.F ∧ m e * g.wx n e ≤ 2 ^ 22 * g.S ^ 4
  ybudget : ∀ e ∈ R, g.wy n e ≤ g.F ∧ m e * g.wy n e ≤ 2 ^ 22 * g.S ^ 4
  compare : ∀ e ∈ R, g.wx n e ≤ 49 * g.wy n e ∧ g.wy n e ≤ 49 * g.wx n e
  xbad : ∀ e ∈ R, ¬ IsCoprime (n e).x (n e).q → g.badPrime (n e).q (n e).x
  ybad : ∀ e ∈ R, ¬ IsCoprime (n e).y (n e).q → g.badPrime (n e).q (n e).y

def good (n : V × V → Plane) (e : V × V) : Prop :=
  IsCoprime (n e).x (n e).q ∧ IsCoprime (n e).y (n e).q ∧
    g.S ^ 3 < g.wx n e ∧ g.S ^ 3 < g.wy n e

def kept (P : Finset (Route V)) (n : V × V → Plane) := P.filter fun p => g.good n (ends p)
def part (P : Finset (Route V)) (n : V × V → Plane) (q : ℤ) :=
  (g.kept P n).filter fun p => (n (ends p)).q = q

def realizes (P : Finset (Route V)) (n : V × V → Plane) : Prop :=
  ∀ p ∈ P, (RichPair.products p).1 * (n (ends p)).x - (RichPair.products p).2 * (n (ends p)).y =
    (n (ends p)).q * g.J p

def num (q : ℤ) (z : V) : ℤ := round ((q : ℝ) * g.α z)
def W (q : ℤ) (z : V) := g.w z q (g.num q z)
def vertices (q : ℤ) := g.X.filter fun z => IsCoprime (g.num q z) q ∧ g.W q z ≤ 13 * g.F
def row (q : ℤ) : Row V ℕ := fun z => (g.out z).filter fun e =>
  z ∈ g.vertices q ∧ e.1 ∈ g.vertices q ∧
    (e.2.1 : ℤ) * g.num q z - (e.2.2 : ℤ) * g.num q e.1 = q * g.j z e.1 e.2.1 e.2.2

end System
end
end Goldbach19.Rich
