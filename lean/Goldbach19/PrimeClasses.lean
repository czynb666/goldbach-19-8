import Goldbach19.PrimeStop

namespace Goldbach19.PrimeCut

open Finset

theorem stop_internal {K m d p b : ℕ} (hb : 1 < b) :
    Stop K m d p b ↔ d*p*b=m ∧ 0 < d ∧ p.Prime ∧ d < K ∧ K ≤ d*p ∧
      (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧ p ≤ b.minFac := by
  constructor
  · rintro ⟨he, hd, hp, _, hlo, hhi, hpre, hpost⟩
    exact ⟨he, hd, hp, by exact_mod_cast hlo, by exact_mod_cast hhi, hpre,
      hpost b.minFac (Nat.minFac_prime hb.ne') (Nat.minFac_dvd b)⟩
  · rintro ⟨he, hd, hp, hlo, hhi, hpre, hmin⟩
    exact ⟨he, hd, hp, Nat.zero_lt_of_lt hb, by exact_mod_cast hlo, by exact_mod_cast hhi,
      hpre, fun q hq hqb => hmin.trans (Nat.minFac_le_of_dvd hq.two_le hqb)⟩

theorem internal_small {K m d p b : ℕ} (hb : 1 < b) (h : Stop K m d p b) :
    (d*p)^2 < K*m := by
  obtain ⟨he, hd, hp, hlo, _, _, hmin⟩ := (stop_internal hb).mp h
  have hb0 := Nat.zero_lt_of_lt hb
  have hlt : d*p < K*b :=
    (Nat.mul_le_mul_left d (hmin.trans (Nat.minFac_le hb0))).trans_lt
      (Nat.mul_lt_mul_of_pos_right hlo hb0)
  calc
    (d*p)^2 = d*p * (d*p) := pow_two _
    _ < d*p * (K*b) := Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hd hp.pos)
    _ = K*m := by rw [← he, mul_left_comm]

theorem last_prime_large {K m j p : ℕ} (hm : K^2 < m) (he : j*p=m) (hj : j < K) :
    K < p := by
  by_contra! h
  rw [← he, pow_two] at hm
  exact hm.not_ge (Nat.mul_le_mul hj.le h)

theorem stop_last {K m j p : ℕ} (hk : 1 < K) (hm : K^2 < m) :
    Stop K m j p 1 ↔ j*p=m ∧ 0 < j ∧ j < K ∧ p.Prime := by
  constructor
  · rintro ⟨he, hj, hp, _, hlo, _⟩
    exact ⟨by simpa using he, hj, by exact_mod_cast hlo, hp⟩
  · rintro ⟨he, hj, hlo, hp⟩
    have hkp := last_prime_large hm he hlo
    have hhi : K ≤ j*p := by rw [he]; nlinarith
    refine ⟨by simpa using he, hj, hp, Nat.one_pos, by exact_mod_cast hlo,
      by exact_mod_cast hhi, ?_, ?_⟩
    · exact fun q _ hqj => (Nat.le_of_dvd hj hqj).trans (hlo.trans hkp).le
    · exact fun q hq hq1 => (hq.ne_one (Nat.eq_one_of_dvd_one hq1)).elim

theorem stop_last_large {K m j p : ℕ} (hk : 1 < K) (hm : K^2 < m)
    (h : Stop K m j p 1) : K < p := by
  obtain ⟨he, _, hj, _⟩ := (stop_last hk hm).mp h
  exact last_prime_large hm he hj

private theorem prime_le_end {d p q : ℕ} (hp : p.Prime)
    (hpre : ∀ a : ℕ, a.Prime → a ∣ d → a ≤ p) (hq : q.Prime) (h : q ∣ d*p) :
    q ≤ p := by
  rcases hq.dvd_mul.mp h with h | h
  · exact hpre q hq h
  · exact Nat.le_of_dvd hp.pos h

/-- The prefix product alone determines both the previous product and its last prime. -/
theorem prefix_unique {d p e q : ℕ} (_hd : 0 < d) (hp : p.Prime)
    (hpre : ∀ a : ℕ, a.Prime → a ∣ d → a ≤ p) (_he : 0 < e) (hq : q.Prime)
    (hpre' : ∀ a : ℕ, a.Prime → a ∣ e → a ≤ q) (heq : d*p = e*q) :
    d = e ∧ p = q := by
  have hpq := prime_le_end hq hpre' hp (heq ▸ dvd_mul_left p d)
  have hqp := prime_le_end hp hpre hq (heq.symm ▸ dvd_mul_left q e)
  have h := le_antisymm hpq hqp
  subst q
  exact ⟨mul_right_cancel₀ hp.ne_zero heq, rfl⟩

/-- Class I has a nonempty suffix, possibly beginning with another copy of the last prime. -/
def ClassI (K m : ℕ) : ℕ × ℕ × ℕ → Prop
  | (d,p,b) => 1 < b ∧ d*p*b=m ∧ 0 < d ∧ p.Prime ∧ d < K ∧ K ≤ d*p ∧
      (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧ p ≤ b.minFac

/-- Class II has no prime remaining after the cut. -/
def ClassII (K m : ℕ) : ℕ × ℕ × ℕ → Prop
  | (j,p,b) => b = 1 ∧ j*p=m ∧ 0 < j ∧ j < K ∧ p.Prime

theorem classes_disjoint {K m : ℕ} {z : ℕ × ℕ × ℕ} (h : ClassI K m z) :
    ¬ ClassII K m z := by
  rcases z with ⟨d,p,b⟩
  simp only [ClassI, ClassII] at *
  exact fun h' => h.1.ne' h'.1

theorem stop_iff_classes {K m : ℕ} (hk : 1 < K) (hm : K^2 < m) (z : ℕ × ℕ × ℕ) :
    Stop K m z.1 z.2.1 z.2.2 ↔ ClassI K m z ∨ ClassII K m z := by
  rcases z with ⟨d,p,b⟩
  simp only [ClassI, ClassII]
  constructor
  · intro h
    rcases eq_or_lt_of_le (show 1 ≤ b from h.2.2.2.1) with h1 | hb
    · subst b
      exact Or.inr ⟨rfl, (stop_last hk hm).mp h⟩
    · exact Or.inl ⟨hb, (stop_internal hb).mp h⟩
  · rintro (⟨hb, h⟩ | ⟨rfl, h⟩)
    · exact (stop_internal hb).mpr h
    · exact (stop_last hk hm).mpr h

theorem exists_unique_class {K m : ℕ} (hk : 1 < K) (hm : K^2 < m) :
    ∃! z : ℕ × ℕ × ℕ, ClassI K m z ∨ ClassII K m z := by
  have hkm : K ≤ m := by nlinarith
  obtain ⟨z, hz, hu⟩ := exists_unique_stop (T := K) (m := m)
    (by exact_mod_cast hk) (by exact_mod_cast hkm)
  exact ⟨z, (stop_iff_classes hk hm z).mp hz, fun w hw =>
    hu w ((stop_iff_classes hk hm w).mpr hw)⟩

end Goldbach19.PrimeCut
