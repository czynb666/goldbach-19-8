import Mathlib

/-!
# Counting selected two-step paths in a row with arbitrary degrees

The row consists of labelled directed edges, with the reversed edge carrying the
reversed labels. We only require both directions for the paths being counted.
For prime labels, separating the two product sides is the primitive product
condition. Labels on a single side are allowed to repeat.

Fixing the first middle vertex in a rotation avoids a dyadic degree decomposition.
If J(z) selected paths have middle z, then J(z) ≤ deg(z)^2 and D J(z) ≤ n L^2.
Here D counts available partners per path and L bounds *all* primitive paths
between two fixed endpoints in the row. A finite Cauchy inequality then gives
D |P|^2 ≤ n L^2 E^2 with E the sum of the row degrees.
-/

namespace Goldbach19.GraphBounds

open scoped Classical

variable {V A : Type*}

/-- A path x → z → y with ordered edge labels (s,t) and (l,f). -/
structure Path (V A : Type*) where
  x : V
  z : V
  y : V
  s : A
  t : A
  l : A
  f : A

/-- At each vertex store the neighbour followed by the two ordered labels. -/
abbrev Row (V A : Type*) := V → Finset (V × A × A)

def InRow (out : Row V A) (p : Path V A) : Prop :=
  (p.z, p.s, p.t) ∈ out p.x ∧ (p.x, p.t, p.s) ∈ out p.z ∧
  (p.y, p.l, p.f) ∈ out p.z ∧ (p.z, p.f, p.l) ∈ out p.y

/-- The two lists [s,l] and [t,f] have no common label. -/
def Separated (p : Path V A) : Prop :=
  p.s ≠ p.t ∧ p.l ≠ p.f ∧ p.s ≠ p.f ∧ p.l ≠ p.t

/-- The four exclusions actually needed by the rotation. -/
def Compatible (p q : Path V A) : Prop :=
  p.s ≠ q.s ∧ p.t ≠ q.t ∧ p.l ≠ q.l ∧ p.f ≠ q.f

/-- All separated paths between fixed endpoints of the enlarged row. -/
noncomputable def between (out : Row V A) (x y : V) : Finset (Path V A) :=
  let pairs := ((out x) ×ˢ (out y)).filter fun e => e.1.1 = e.2.1
  let paths := pairs.image fun e =>
    (⟨x, e.1.1, y, e.1.2.1, e.1.2.2, e.2.2.2, e.2.2.1⟩ : Path V A)
  paths.filter fun p => InRow out p ∧ Separated p

lemma mem_between {out : Row V A} {p : Path V A} (h : InRow out p) (k : Separated p) :
    p ∈ between out p.x p.y := by
  apply Finset.mem_filter.mpr
  refine ⟨?_, h, k⟩
  apply Finset.mem_image.mpr
  refine ⟨((p.z, p.s, p.t), (p.z, p.f, p.l)), ?_, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.2.2⟩, rfl⟩

noncomputable def sameEnds (P : Finset (Path V A)) (p : Path V A) : Finset (Path V A) :=
  P.filter fun q => p.x = q.x ∧ p.y = q.y

noncomputable def through (P : Finset (Path V A)) (z : V) : Finset (Path V A) :=
  P.filter fun p => p.z = z

def viaX (p q : Path V A) : Path V A :=
  ⟨p.z, p.x, q.z, p.t, p.s, q.s, q.t⟩

def viaY (p q : Path V A) : Path V A :=
  ⟨p.z, p.y, q.z, p.l, p.f, q.f, q.l⟩

/-- Rotation preserves the row and separates both new pairs of product sides. -/
lemma rotate_mem {out : Row V A} {p q : Path V A}
    (hp : InRow out p) (hq : InRow out q)
    (sp : Separated p) (sq : Separated q)
    (hx : p.x = q.x) (hy : p.y = q.y) (k : Compatible p q) :
    viaX p q ∈ between out p.z q.z ∧ viaY p q ∈ between out p.z q.z := by
  rcases hp with ⟨a, b, c, d⟩
  rcases hq with ⟨a', b', c', d'⟩
  rw [← hx] at a' b'
  rw [← hy] at c' d'
  constructor
  · exact mem_between (p := viaX p q) ⟨b, a, a', b'⟩
      ⟨sp.1.symm, sq.1, k.2.1, k.1.symm⟩
  · exact mem_between (p := viaY p q) ⟨c, d, d', c'⟩
      ⟨sp.2.1, sq.2.1.symm, k.2.2.1, k.2.2.2.symm⟩

/-- The two outgoing edges at z determine the path with middle z. -/
lemma through_le_degree_sq {P : Finset (Path V A)} {out : Row V A}
    (hrow : ∀ p ∈ P, InRow out p) (z : V) :
    (through P z).card ≤ (out z).card ^ 2 := by
  let edges := fun p : Path V A => ((p.x, p.t, p.s), (p.y, p.l, p.f))
  let read := fun e : (V × A × A) × (V × A × A) =>
    (⟨e.1.1, z, e.2.1, e.1.2.2, e.1.2.1, e.2.2.1, e.2.2.2⟩ : Path V A)
  have back : ∀ p ∈ through P z, read (edges p) = p := by
    intro p hp
    have hz : p.z = z := (Finset.mem_filter.mp hp).2
    change (⟨p.x, z, p.y, p.s, p.t, p.l, p.f⟩ : Path V A) = p
    rw [← hz]
  rw [pow_two, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn edges
  · intro p hp
    obtain ⟨hp', hz⟩ := Finset.mem_filter.mp hp
    rw [← hz]
    exact Finset.mem_product.mpr ⟨(hrow p hp').2.1, (hrow p hp').2.2.1⟩
  · intro p hp q hq he
    exact (back p hp).symm.trans ((congrArg read he).trans (back q hq))

private abbrev Original (V A : Type*) := Σ _ : Path V A, Path V A
private abbrev Rotated (V A : Type*) := Σ _ : V, Path V A × Path V A

private def encode (i : Original V A) : Rotated V A :=
  ⟨i.2.z, viaX i.1 i.2, viaY i.1 i.2⟩

private def decode (j : Rotated V A) : Original V A :=
  let r := j.2.1
  let u := j.2.2
  ⟨⟨r.z, r.x, u.z, r.t, r.s, u.s, u.t⟩, ⟨r.z, r.y, u.z, r.l, r.f, u.f, u.l⟩⟩

private lemma decode_encode (i : Original V A) (hx : i.1.x = i.2.x) (hy : i.1.y = i.2.y) :
    decode (encode i) = i := by
  rcases i with ⟨⟨x, z, y, s, t, l, f⟩, ⟨x', z', y', s', t', l', f'⟩⟩
  change x = x' at hx
  change y = y' at hy
  subst x'
  subst y'
  rfl

/-- Count ordered pairs by the second middle vertex. The first middle z is fixed.
The two new paths can lie outside the selected set P. -/
lemma through_rotation {P : Finset (Path V A)} {S : Finset V} {out : Row V A}
    {D L : ℕ} (hm : ∀ p ∈ P, p.z ∈ S)
    (hrow : ∀ p ∈ P, InRow out p) (hsep : ∀ p ∈ P, Separated p)
    (hpartner : ∀ p ∈ P, D ≤ ((sameEnds P p).filter (Compatible p)).card)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, (between out x y).card ≤ L)
    (z : V) (hz : z ∈ S) :
    D * (through P z).card ≤ S.card * L ^ 2 := by
  let I : Finset (Original V A) :=
    (through P z).sigma fun p => (sameEnds P p).filter (Compatible p)
  let J : Finset (Rotated V A) :=
    S.sigma fun u => (between out z u) ×ˢ (between out z u)
  have info : ∀ i ∈ I, i.1 ∈ P ∧ i.1.z = z ∧ i.2 ∈ P ∧
      i.1.x = i.2.x ∧ i.1.y = i.2.y ∧ Compatible i.1 i.2 := by
    intro i hi
    obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hp', hmid⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq', hk⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq'', hx, hy⟩ := Finset.mem_filter.mp hq'
    exact ⟨hp', hmid, hq'', hx, hy, hk⟩
  have back : ∀ i ∈ I, decode (encode i) = i := by
    intro i hi
    obtain ⟨_, _, _, hx, hy, _⟩ := info i hi
    exact decode_encode i hx hy
  calc
    D * (through P z).card = ∑ _p ∈ through P z, D := by simp [mul_comm]
    _ ≤ I.card := by
      unfold I
      rw [Finset.card_sigma]
      exact Finset.sum_le_sum fun p hp => hpartner p (Finset.mem_filter.mp hp).1
    _ ≤ J.card := by
      apply Finset.card_le_card_of_injOn encode
      · intro i hi
        obtain ⟨hp, hmid, hq, hx, hy, hk⟩ := info i hi
        have hrot := rotate_mem (hrow _ hp) (hrow _ hq) (hsep _ hp) (hsep _ hq) hx hy hk
        rw [hmid] at hrot
        exact Finset.mem_sigma.mpr ⟨hm _ hq, Finset.mem_product.mpr hrot⟩
      · intro i hi j hj he
        exact (back i hi).symm.trans ((congrArg decode he).trans (back j hj))
    _ ≤ ∑ _u ∈ S, L ^ 2 := by
      unfold J
      rw [Finset.card_sigma]
      apply Finset.sum_le_sum
      intro u hu
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul (hcap z hz u hu) (hcap z hz u hu)
    _ = S.card * L ^ 2 := by simp

/-- Combine the two local bounds without any regularity hypothesis or logarithmic loss. -/
lemma sum_irregular (S : Finset V) (a d : V → ℕ) (D K : ℕ)
    (hdeg : ∀ z ∈ S, a z ≤ d z ^ 2) (hrot : ∀ z ∈ S, D * a z ≤ K) :
    D * (∑ z ∈ S, a z) ^ 2 ≤ K * (∑ z ∈ S, d z) ^ 2 := by
  by_cases hD : D = 0
  · simp [hD]
  have local_sq : ∀ z ∈ S, (D * a z) ^ 2 ≤ D * d z * (K * d z) := by
    intro z hz
    calc
      (D * a z) ^ 2 ≤ (D * d z ^ 2) * K := by
        rw [pow_two (D * a z)]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left D (hdeg z hz)) (hrot z hz)
      _ = D * d z * (K * d z) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hD)
  calc
    D * (D * (∑ z ∈ S, a z) ^ 2) = (∑ z ∈ S, D * a z) ^ 2 := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (∑ z ∈ S, D * d z) * ∑ z ∈ S, K * d z :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) local_sq
    _ = D * (K * (∑ z ∈ S, d z) ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring

/-- Finite irregular row bound. Each selected path has at least D+B paths with
its endpoints, of which at most B violate one of the four label exclusions.
The independent input L concerns the entire enlarged row. -/
theorem row_bound (S : Finset V) (out : Row V A) (P : Finset (Path V A)) (D B L : ℕ)
    (hm : ∀ p ∈ P, p.z ∈ S) (hrow : ∀ p ∈ P, InRow out p)
    (hsep : ∀ p ∈ P, Separated p)
    (hrich : ∀ p ∈ P, D + B ≤ (sameEnds P p).card)
    (hbad : ∀ p ∈ P, ((sameEnds P p).filter fun q => ¬ Compatible p q).card ≤ B)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, (between out x y).card ≤ L) :
    D * P.card ^ 2 ≤ S.card * L ^ 2 * (∑ z ∈ S, (out z).card) ^ 2 := by
  have hpartner : ∀ p ∈ P, D ≤ ((sameEnds P p).filter (Compatible p)).card := by
    intro p hp
    have hsum := Finset.card_filter_add_card_filter_not (s := sameEnds P p) (Compatible p)
    have hb := hbad p hp
    have hr := hrich p hp
    omega
  have hcount : P.card = ∑ z ∈ S, (through P z).card :=
    Finset.card_eq_sum_card_fiberwise (s := P) (t := S) (f := Path.z) (fun p hp => hm p hp)
  rw [hcount]
  exact sum_irregular S (fun z => (through P z).card) (fun z => (out z).card) D
    (S.card * L ^ 2) (fun z _ => through_le_degree_sq hrow z)
    (through_rotation hm hrow hsep hpartner hcap)

end Goldbach19.GraphBounds
