import Mathlib

/-!
# Lifting a pair of observations in a fine cell

The grid has at least `1024 * B` cells and `Y = S * B`. We work with real
representatives. The two residues and all edge offsets use signed rounding;
only the canonical CRT representative is restricted to a natural interval.
-/

namespace Goldbach19.RichLift

noncomputable section

variable {S B Y A α β γ θ φ ψ χ c : ℝ} {p q s t l f : ℕ}

structure Scales (S B Y : ℝ) : Prop where
  one_le : 1 ≤ S
  bandwidth : S ≤ B
  grid : Y = S * B

structure Label (S : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  lower : S ≤ (p : ℝ)
  upper : (p : ℝ) < 2 * S

lemma Scales.spos (H : Scales S B Y) : 0 < S := zero_lt_one.trans_le H.one_le

lemma Scales.bpos (H : Scales S B Y) : 0 < B := H.spos.trans_le H.bandwidth

lemma Scales.ypos (H : Scales S B Y) : 0 < Y := H.grid.symm ▸ mul_pos H.spos H.bpos

lemma Scales.fourth (H : Scales S B Y) (h : S ^ 5 ≤ Y) : S ^ 4 ≤ B := by
  apply (mul_le_mul_iff_right₀ H.spos).mp
  rw [← H.grid, mul_comm, ← pow_succ]
  exact h

theorem label_product (hS : 0 < S) (hp : Label S p) (hq : Label S q) :
    S ^ 2 ≤ (p : ℝ) * q ∧ (p : ℝ) * q < 4 * S ^ 2 := by
  constructor
  · rw [sq]
    exact mul_le_mul hp.lower hq.lower hS.le (Nat.cast_nonneg _)
  · exact (mul_lt_mul hp.upper hq.upper.le (hS.trans_le hq.lower) (by positivity)).trans_eq
      (by ring)

theorem scale_bounds (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (hne : p ≠ q)
    (hA : A = B * p * q) : Y * S < A ∧ A ≤ 4 * B * S ^ 2 := by
  have hs := H.spos
  have hlo : S * S < (p : ℝ) * q := by
    rcases hp.lower.eq_or_lt with he | hl
    · have hq' : S < (q : ℝ) := hq.lower.lt_of_ne fun h => hne (by exact_mod_cast he.symm.trans h)
      exact mul_lt_mul' hp.lower hq' hs.le (hs.trans_le hp.lower)
    · exact mul_lt_mul hl hq.lower hs (Nat.cast_nonneg _)
  rw [hA, mul_assoc]
  constructor
  · exact lt_of_eq_of_lt (by rw [H.grid]; ring) (mul_lt_mul_of_pos_left hlo H.bpos)
  · exact (mul_le_mul_of_nonneg_left (label_product hs hp hq).2.le H.bpos.le).trans_eq (by ring)

def err (x : ℝ) : ℝ := |x - round x|

lemma err_nonneg (x : ℝ) : 0 ≤ err x := abs_nonneg _

lemma err_sub_le (x y : ℝ) : err (x - y) ≤ err x + err y := by
  refine (round_le (x - y) (round x - round y)).trans ?_
  rw [Int.cast_sub, sub_sub_sub_comm, sub_eq_add_neg]
  exact (abs_add_le _ _).trans_eq (by rw [abs_neg]; rfl)

lemma err_mul_le (n : ℕ) (x : ℝ) : err (n * x) ≤ n * err x := by
  refine (round_le (n * x) ((n : ℤ) * round x)).trans_eq ?_
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rfl

/-- The canonical representative, also for negative input residues. -/
def residue (h : p.Coprime q) (m n : ℤ) : ℕ :=
  (Nat.chineseRemainder h (m % p).toNat (n % q).toNat).val

theorem crt (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) (m n : ℤ) :
    residue h m n < p * q ∧ Int.ModEq p (residue h m n) m ∧
      Int.ModEq q (residue h m n) n := by
  have hr := (Nat.chineseRemainder h (m % p).toNat (n % q).toNat).property
  refine ⟨Nat.chineseRemainder_lt_mul h _ _ hp.ne' hq.ne',
    (Int.natCast_modEq_iff.mpr hr.1).trans ?_, (Int.natCast_modEq_iff.mpr hr.2).trans ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))]
    exact Int.mod_modEq _ _
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))]
    exact Int.mod_modEq _ _

def lift (h : p.Coprime q) (θ φ c : ℝ) : ℝ :=
  (c + residue h (round (p * θ - c)) (round (q * φ - c))) / ((p : ℝ) * q)

theorem lift_mem (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q)
    (θ φ : ℝ) (hc : c ∈ Set.Ico (0 : ℝ) 1) : lift h θ φ c ∈ Set.Ico (0 : ℝ) 1 := by
  have hr := (crt hp hq h (round (p * θ - c)) (round (q * φ - c))).1
  have hk : (residue h (round (p * θ - c)) (round (q * φ - c)) : ℝ) + 1 ≤ p * (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hr
  unfold lift
  refine ⟨div_nonneg (add_nonneg hc.1 (Nat.cast_nonneg _)) (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < (p : ℝ) * q)]
  linarith only [hc.2, hk]

/-- Each coordinate is obtained by multiplying by the *other* prime. -/
structure Projects (Y : ℝ) (p q : ℕ) (θ φ α : ℝ) : Prop where
  left : err (θ - q * α) ≤ 1 / (2 * 1024 * Y)
  right : err (φ - p * α) ≤ 1 / (2 * 1024 * Y)

private lemma project (H : Scales S B Y) (hp : Label S p) (hq : Label S q) {K : ℕ}
    (he : err (p * θ - c) ≤ 1 / (2 * 1024 * B))
    (hr : Int.ModEq p K (round (p * θ - c))) :
    err (θ - q * ((c + K) / ((p : ℝ) * q))) ≤ 1 / (2 * 1024 * Y) := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_add_fac.mp hr
  have ha' : (round (p * θ - c) : ℝ) = K + (p : ℝ) * a := by exact_mod_cast ha
  have hp' := H.spos.trans_le hp.lower
  have hq' := H.spos.trans_le hq.lower
  have hs := H.spos
  have hb := H.bpos
  refine (round_le _ a).trans ?_
  apply (mul_le_mul_iff_right₀ hp').mp
  calc
    _ = err (p * θ - c) := by
      unfold err
      rw [ha', ← abs_of_pos hp', ← abs_mul]
      simp only [abs_of_pos hp']
      congr 1
      field_simp
      ring
    _ ≤ 1 / (2 * 1024 * B) := he
    _ = S * (1 / (2 * 1024 * Y)) := by rw [H.grid]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hp.lower (by have := H.ypos; positivity)

theorem crt_lift (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (h : p.Coprime q)
    (hθ : err (p * θ - c) ≤ 1 / (2 * 1024 * B))
    (hφ : err (q * φ - c) ≤ 1 / (2 * 1024 * B)) :
    Projects Y p q θ φ (lift h θ φ c) := by
  obtain ⟨_, h₁, h₂⟩ := crt hp.prime.pos hq.prime.pos h (round (p * θ - c)) (round (q * φ - c))
  refine ⟨project H hp hq hθ h₁, ?_⟩
  unfold lift
  rw [mul_comm (p : ℝ) (q : ℝ)]
  exact project H hq hp hφ h₂

/-- The two approximating integers are exactly proportional: their cross
determinant is integral and has absolute value at most `12*S/(1024*B)`. -/
theorem unscale (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (h : p.Coprime q)
    (h₁ : err (p * θ) ≤ 3 / (1024 * B)) (h₂ : err (q * θ) ≤ 3 / (1024 * B)) :
    err θ ≤ 3 / (1024 * Y) := by
  let m := round (p * θ)
  let n := round (q * θ)
  have hs := H.spos
  have hb := H.bpos
  have hdet : |(((q : ℤ) * m - (p : ℤ) * n : ℤ) : ℝ)| < 1 := by
    calc
      _ = |(p : ℝ) * (q * θ - n) + -((q : ℝ) * (p * θ - m))| := by push_cast; ring_nf
      _ ≤ (p : ℝ) * err (q * θ) + (q : ℝ) * err (p * θ) := by
        apply (abs_add_le _ _).trans_eq
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
        rfl
      _ ≤ 2 * S * (3 / (1024 * B)) + 2 * S * (3 / (1024 * B)) :=
        add_le_add (mul_le_mul hp.upper.le h₂ (err_nonneg _) (by positivity))
          (mul_le_mul hq.upper.le h₁ (err_nonneg _) (by positivity))
      _ < 1 := by field_simp; linarith only [H.bandwidth, hs]
  have hd : |(q : ℤ) * m - (p : ℤ) * n| < 1 := by exact_mod_cast hdet
  have he : (q : ℤ) * m = (p : ℤ) * n := by have := abs_lt.mp hd; omega
  obtain ⟨a, ha⟩ := h.isCoprime.dvd_of_dvd_mul_left (show (p : ℤ) ∣ q * m from ⟨n, he⟩)
  have ha' : (m : ℝ) = (p : ℝ) * a := by exact_mod_cast ha
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    _ ≤ (p : ℝ) * |θ - a| := mul_le_mul hp.lower (round_le _ _) (err_nonneg _) (by positivity)
    _ = err (p * θ) := by
      change _ = |(p : ℝ) * θ - m|
      rw [ha', ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
    _ ≤ 3 / (1024 * B) := h₁
    _ = _ := by rw [H.grid]; field_simp

private lemma projected_contact (H : Scales S B Y) (hs : Label S s) (ht : Label S t)
    (hx : err (θ - p * α) ≤ 1 / (2 * 1024 * Y))
    (hz : err (ψ - p * β) ≤ 1 / (2 * 1024 * Y))
    (he : err (s * θ - t * ψ) ≤ 1 / (1024 * B)) :
    err (p * (s * α - t * β)) ≤ 3 / (1024 * B) := by
  have hS := H.spos
  have hB := H.bpos
  have hY := H.ypos
  rw [show p * (s * α - t * β) =
      (s * θ - t * ψ) - (s * (θ - p * α) - t * (ψ - p * β)) by ring]
  refine (err_sub_le _ _).trans ((add_le_add he ((err_sub_le _ _).trans
    (add_le_add ((err_mul_le _ _).trans (mul_le_mul hs.upper.le hx (err_nonneg _) (by positivity)))
      ((err_mul_le _ _).trans (mul_le_mul ht.upper.le hz (err_nonneg _) (by positivity)))))).trans_eq ?_)
  rw [H.grid]
  field_simp
  ring

def edgeJ (s t : ℕ) (α β : ℝ) : ℤ := round (s * α - t * β)

theorem edge_error (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (h : p.Coprime q)
    (hs : Label S s) (ht : Label S t) (hx : Projects Y p q θ φ α) (hz : Projects Y p q ψ χ β)
    (h₁ : err (s * θ - t * ψ) ≤ 1 / (1024 * B)) (h₂ : err (s * φ - t * χ) ≤ 1 / (1024 * B)) :
    |s * α - t * β - edgeJ s t α β| ≤ 3 / (1024 * Y) :=
  unscale H hp hq h (projected_contact H hs ht hx.right hz.right h₂)
    (projected_contact H hs ht hx.left hz.left h₁)

/-- Compose the signed offsets before taking absolute values. -/
theorem path_error (H : Scales S B Y) (ht : Label S t) (hl : Label S l) {j k : ℤ}
    (h₁ : |s * α - t * β - j| ≤ 3 / (1024 * Y)) (h₂ : |l * β - f * γ - k| ≤ 3 / (1024 * Y)) :
    |(((s : ℤ) * l : ℤ) : ℝ) * α - (((t : ℤ) * f : ℤ) : ℝ) * γ -
      (((l : ℤ) * j + (t : ℤ) * k : ℤ) : ℝ)| ≤ 12 / (1024 * B) := by
  have hs := H.spos
  have hb := H.bpos
  calc
    _ = |(l : ℝ) * (s * α - t * β - j) + (t : ℝ) * (l * β - f * γ - k)| := by
      push_cast
      ring_nf
    _ ≤ _ := abs_add_le _ _
    _ = (l : ℝ) * |s * α - t * β - j| + (t : ℝ) * |l * β - f * γ - k| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
    _ ≤ 2 * S * (3 / (1024 * Y)) + 2 * S * (3 / (1024 * Y)) :=
      add_le_add (mul_le_mul hl.upper.le h₁ (abs_nonneg _) (by positivity))
        (mul_le_mul ht.upper.le h₂ (abs_nonneg _) (by positivity))
    _ = _ := by rw [H.grid]; field_simp; ring

/-- Two different labels fixing the two cells beat the observation spacing. -/
theorem two_label_close (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (hne : p ≠ q)
    (h₁ : err (p * θ - p * φ) ≤ 1 / (1024 * B))
    (h₂ : err (q * θ - q * φ) ≤ 1 / (1024 * B)) : err (θ - φ) < 1 / Y := by
  have hb := H.bpos
  have hy := H.ypos
  have hd : 1 / (1024 * B) ≤ 3 / (1024 * B) := by gcongr; norm_num
  rw [← mul_sub] at h₁ h₂
  refine (unscale H hp hq ((Nat.coprime_primes hp.prime hq.prime).mpr hne)
    (h₁.trans hd) (h₂.trans hd)).trans_lt ?_
  field_simp
  norm_num

#print axioms crt_lift
#print axioms edge_error
#print axioms path_error
#print axioms two_label_close

end

end Goldbach19.RichLift
