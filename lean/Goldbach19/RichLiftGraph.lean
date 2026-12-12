import Goldbach19.RichLift
import Goldbach19.LiftGraphContact

/-! # A simultaneous choice of real lifts and integer offsets on the contact graph -/

namespace Goldbach19.RichLift

open Finset GraphBounds LiftGraph

noncomputable section

/-- The radius is for a single record. Its centre depends only on the cell,
not on the label or on the particular retained subtable. -/
structure Grid (S B Y : ℝ) (X L : Finset ℕ) (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) where
  θ : ℕ → ℝ
  c : ℕ → ℝ
  scales : Scales S B Y
  labels : ∀ p ∈ L, Label S p
  kept : I ⊆ X ×ˢ L
  spacing : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 1 / Y ≤ err (θ i - θ j)
  centers : ∀ w ∈ I, c (g w) ∈ Set.Ico (0 : ℝ) 1
  radius : ∀ w ∈ I, err (w.2 * θ w.1 - c (g w)) ≤ 1 / (2 * 1024 * B)

variable {S B Y : ℝ} {X L : Finset ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
  {i j p q s t l f : ℕ} {x y z z' : ℕ × ℕ} {out : Row (ℕ × ℕ) ℕ}
  {r : ContactPath}

/-- Rounding is antisymmetric here because the fine error excludes ties. -/
theorem edgeJ_reverse {α β : ℝ} (H : Scales S B Y)
    (he : |s * α - t * β - edgeJ s t α β| ≤ 3 / (1024 * Y)) :
    edgeJ t s β α = -edgeJ s t α β := by
  have hY : 1 ≤ Y := by
    rw [H.grid]
    exact one_le_mul_of_one_le_of_one_le H.one_le (H.one_le.trans H.bandwidth)
  have hs : 3 / (1024 * Y) < 1 / 2 := by
    rw [div_lt_iff₀ (by have := H.ypos; positivity)]
    linarith only [hY]
  obtain ⟨hl, hu⟩ := abs_lt.mp (he.trans_lt hs)
  apply round_eq_iff.mpr
  rw [Int.cast_neg]
  exact ⟨by linarith, by linarith⟩

namespace Grid

variable (D : Grid S B Y X L I g)

include D

theorem same_cell (hi : (i, s) ∈ I) (hj : (j, t) ∈ I) (he : g (i, s) = g (j, t)) :
    err (s * D.θ i - t * D.θ j) ≤ 1 / (1024 * B) := by
  have hb := D.scales.bpos
  have h₁ := D.radius _ hi
  rw [he] at h₁
  rw [← sub_sub_sub_cancel_right (s * D.θ i) (t * D.θ j) (D.c (g (j, t)))]
  exact (err_sub_le _ _).trans ((add_le_add h₁ (D.radius _ hj)).trans_eq (by field_simp; ring))

theorem twoCells : TwoCells I g := by
  intro i j p q hne hi hj hi' hj' he he'
  obtain ⟨hix, hp⟩ := mem_product.mp (D.kept hi)
  have hjx := (mem_product.mp (D.kept hj)).1
  have hq := (mem_product.mp (D.kept hi')).2
  by_contra hij
  exact (D.spacing i hix j hjx hij).not_gt (two_label_close D.scales
    (D.labels p hp) (D.labels q hq) hne (D.same_cell hi hj he) (D.same_cell hi' hj' he'))

/-- Only the inequality between the incoming and outgoing middle labels is
needed. In particular, on each product side labels may repeat. -/
theorem middle_unique (h : Supports I g L out) (hne : t ≠ l)
    (h₁ : (z, s, t) ∈ out x) (h₂ : (y, l, f) ∈ out z)
    (h₁' : (z', s, t) ∈ out x) (h₂' : (y, l, f) ∈ out z') : z = z' := by
  obtain ⟨_, _, _, _, _, a, b, e⟩ := h h₁
  obtain ⟨_, _, _, _, _, a', b', e'⟩ := h h₁'
  obtain ⟨_, _, _, c, d, _, _, u⟩ := h h₂
  obtain ⟨_, _, _, c', d', _, _, u'⟩ := h h₂'
  have ht := e.symm.trans e'
  have hl := u.trans u'.symm
  exact Prod.ext
    (D.twoCells hne a a' c c' (congrArg Prod.fst ht) (congrArg Prod.fst hl))
    (D.twoCells hne b b' d d' (congrArg Prod.snd ht) (congrArg Prod.snd hl))

def angle (h : p.Coprime q) (x : ℕ × ℕ) : ℝ :=
  lift h (D.θ x.1) (D.θ x.2) (D.c (g (x.1, p)))

theorem angle_mem (h : p.Coprime q) (hx : x ∈ vertices X I g (p, q)) :
    D.angle h x ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨_, _, a, b, _⟩ := mem_vertices.mp hx
  exact lift_mem (D.labels p (mem_product.mp (D.kept a)).2).prime.pos
    (D.labels q (mem_product.mp (D.kept b)).2).prime.pos h _ _ (D.centers _ a)

theorem projects (h : p.Coprime q) (hx : x ∈ vertices X I g (p, q)) :
    Projects Y p q (D.θ x.1) (D.θ x.2) (D.angle h x) := by
  obtain ⟨_, _, a, b, e⟩ := mem_vertices.mp hx
  have hb := D.radius _ b
  rw [← e] at hb
  exact crt_lift D.scales (D.labels p (mem_product.mp (D.kept a)).2)
    (D.labels q (mem_product.mp (D.kept b)).2) h (D.radius _ a) hb

theorem edge (h : p.Coprime q) (hr : Supports I g L out)
    (hx : x ∈ vertices X I g (p, q)) (hz : z ∈ vertices X I g (p, q))
    (he : (z, s, t) ∈ out x) :
    |s * D.angle h x - t * D.angle h z - edgeJ s t (D.angle h x) (D.angle h z)| ≤
      3 / (1024 * Y) := by
  obtain ⟨_, _, a, b, _⟩ := mem_vertices.mp hx
  obtain ⟨hs, ht, _, x₁, x₂, z₁, z₂, e⟩ := hr he
  exact edge_error D.scales (D.labels p (mem_product.mp (D.kept a)).2)
    (D.labels q (mem_product.mp (D.kept b)).2) h (D.labels s hs) (D.labels t ht)
    (D.projects h hx) (D.projects h hz)
    (D.same_cell x₁ z₁ (congrArg Prod.fst e)) (D.same_cell x₂ z₂ (congrArg Prod.snd e))

def J (h : p.Coprime q) (r : ContactPath) : ℤ :=
  r.l * edgeJ r.s r.t (D.angle h r.x) (D.angle h r.z) +
    r.t * edgeJ r.l r.f (D.angle h r.z) (D.angle h r.y)

theorem path (h : p.Coprime q) (hs : Supports I g L out) (hr : InRow out r)
    (hx : r.x ∈ vertices X I g (p, q)) (hz : r.z ∈ vertices X I g (p, q))
    (hy : r.y ∈ vertices X I g (p, q)) :
    |((products r).1 : ℝ) * D.angle h r.x - (products r).2 * D.angle h r.y - D.J h r| ≤
      12 / (1024 * B) := by
  obtain ⟨_, ht, hl, _⟩ := hs.labels hr
  exact path_error D.scales (D.labels _ ht) (D.labels _ hl) (D.edge h hs hx hz hr.1)
    (D.edge h hs hz hy hr.2.2.1)

end Grid

#print axioms Grid.twoCells
#print axioms Grid.middle_unique
#print axioms Grid.path
#print axioms edgeJ_reverse

end

end Goldbach19.RichLift
