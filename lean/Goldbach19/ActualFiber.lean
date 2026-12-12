import Goldbach19.RichLiftGraph
import Goldbach19.RichDen

/-! # Fixed first-coordinate fibres of a lifted contact graph -/

namespace Goldbach19.Actual

open RichLift LiftGraph Finset

private theorem shifted_weight {B c : ℝ} {p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (K : ℕ) (q b : ℤ) :
    RichDen.W B c q ((p : ℤ) * r * b - q * K) =
      RichDen.W (B * p * r) ((c + K) / ((p : ℝ) * r)) q b := by
  unfold RichDen.W
  push_cast
  congr 2
  field_simp
  ring

/-- The common shifted numerator fixes the residue modulo `u`. Together
with the first observation this fixes the remainder in a block of length `p*u`. -/
private theorem residue_eq {p r : ℕ} {q k d u a b m n : ℤ} (h : p.Coprime r)
    (hd : 0 < d) (hku : IsCoprime k u) (he : q = k * d) (hu : (r : ℤ) = u * d)
    (hm : Int.ModEq p m n) (hw : (p : ℤ) * r * a - q * m = (p : ℤ) * r * b - q * n)
    (hb : m / ((p : ℤ) * u) = n / ((p : ℤ) * u)) : m = n := by
  have hdiv : u ∣ m - n := by
    apply hku.symm.dvd_of_dvd_mul_left
    refine ⟨(p : ℤ) * (a - b), ?_⟩
    apply mul_right_cancel₀ hd.ne'
    rw [he, hu] at hw
    linear_combination -hw
  have hpu : IsCoprime (p : ℤ) u := h.isCoprime.of_isCoprime_of_dvd_right ⟨d, hu⟩
  have hrem : n % ((p : ℤ) * u) = m % ((p : ℤ) * u) :=
    Int.modEq_iff_dvd.mpr (hpu.mul_dvd (Int.modEq_iff_dvd.mp hm.symm) hdiv)
  rw [← Int.emod_add_mul_ediv m ((p : ℤ) * u), ← hrem, hb, Int.emod_add_mul_ediv]

theorem fiber_bound {S B Y L : ℝ} {J A : Finset ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
    {p r : ℕ} {q k d u : ℤ} (D : Grid S B Y J A I g)
    (hp : p ∈ A) (hr : r ∈ A) (h : p.Coprime r) (hq : 0 < q)
    (hd : 0 < d) (hku : IsCoprime k u) (he : q = k * d) (hu : (r : ℤ) = u * d)
    (hl : 2 * L < B) (T : Finset (ℕ × ℕ)) (i : ℕ)
    (hT : ∀ x ∈ T, x ∈ vertices J I g (p, r) ∧ x.1 = i ∧
      ∃ b : ℤ, RichDen.W (B * p * r) (D.angle h x) q b ≤ L) : T.card ≤ d.toNat := by
  have hp0 := (D.labels p hp).prime.pos
  have hr0 := (D.labels r hr).prime.pos
  have hu0 : 0 < u := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [zero_mul, ← hu]
    exact_mod_cast hr0
  have hpu : 0 < (p : ℤ) * u := mul_pos (by exact_mod_cast hp0) hu0
  let c := D.c (g (i, p))
  let m := round (p * D.θ i - c)
  let n (x : ℕ × ℕ) := round (r * D.θ x.2 - c)
  let K (x : ℕ × ℕ) := residue h m (n x)
  have hcrt (x) := crt hp0 hr0 h m (n x)
  have ha (x : ℕ × ℕ) (hx : x.1 = i) : D.angle h x = (c + K x) / ((p : ℝ) * r) := by
    simp only [Grid.angle, RichLift.lift, hx, K, m, n, c]
  let F (x : ℕ × ℕ) := (K x : ℤ) / ((p : ℤ) * u)
  have hm : Set.MapsTo F (T : Set (ℕ × ℕ)) (Ico (0 : ℤ) d : Finset ℤ) := by
    intro x _
    apply mem_Ico.mpr
    refine ⟨(Int.le_ediv_iff_mul_le hpu).mpr (by rw [zero_mul]; exact Int.natCast_nonneg _),
      (Int.ediv_lt_iff_lt_mul hpu).mpr ?_⟩
    have hk : (K x : ℤ) < (p : ℤ) * r := by exact_mod_cast (hcrt x).1
    rw [hu] at hk
    exact hk.trans_eq (by ring)
  have hi : Set.InjOn F (T : Set (ℕ × ℕ)) := by
    intro x hx y hy hf
    obtain ⟨vx, ix, a, hxa⟩ := hT x hx
    obtain ⟨vy, iy, b, hyb⟩ := hT y hy
    rw [ha x ix, ← shifted_weight hp0 hr0] at hxa
    rw [ha y iy, ← shifted_weight hp0 hr0] at hyb
    have hw := RichDen.numerator_unique D.scales.bpos hl hq hxa hyb
    have hk : K x = K y := Int.ofNat_inj.mp (residue_eq h hd hku he hu
      ((hcrt x).2.1.trans (hcrt y).2.1.symm) hw hf)
    have heq : D.angle h x = D.angle h y := by rw [ha x ix, ha y iy, hk]
    refine Prod.ext (ix.trans iy.symm) ?_
    by_contra hne
    apply (D.spacing _ (mem_vertices.mp vx).1.2 _ (mem_vertices.mp vy).1.2 hne).not_gt
    have hx' := (D.projects h vx).right
    rw [heq] at hx'
    rw [← sub_sub_sub_cancel_right (D.θ x.2) (D.θ y.2) (p * D.angle h y)]
    refine (err_sub_le _ _).trans_lt ((add_le_add hx' (D.projects h vy).right).trans_lt ?_)
    have := D.scales.ypos
    field_simp
    norm_num
  simpa only [Int.card_Ico, sub_zero] using card_le_card_of_injOn F hm hi

#print axioms fiber_bound

end Goldbach19.Actual
