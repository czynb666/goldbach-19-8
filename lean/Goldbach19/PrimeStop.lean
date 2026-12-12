import Mathlib

namespace Goldbach19.PrimeCut

/-- In the ordered prime factors of `m`, the first prefix reaching `T` ends in `p`. -/
def Stop (T : ℝ) (m d p t : ℕ) : Prop :=
  d*p*t = m ∧ 0 < d ∧ p.Prime ∧ 0 < t ∧
  (d:ℝ) < T ∧ T ≤ (d:ℝ)*p ∧
  (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧
  (∀ q : ℕ, q.Prime → q ∣ t → p ≤ q)

/-- If the least prime is absent from the earlier prefix, that prefix is empty.
This also applies when the least prime occurs repeatedly at the cut. -/
private theorem first_or_dvd {T : ℝ} {a n d p t : ℕ} (ha : a.Prime)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ a * n → a ≤ q) (hs : Stop T (a*n) d p t) :
    (d = 1 ∧ p = a) ∨ a ∣ d := by
  by_cases had : a ∣ d
  · exact Or.inr had
  left
  obtain ⟨he, _, hp, _, _, _, hpre, hpost⟩ := hs
  have hap : a ≤ p := hmin p hp (he ▸ dvd_mul_of_dvd_left (dvd_mul_left p d) t)
  have ha' : a ∣ d * p * t := he.symm ▸ dvd_mul_right a n
  have hpa : p ≤ a := by
    rcases ha.dvd_mul.mp ha' with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq ha hp).mp ((ha.dvd_mul.mp h).resolve_left had)).ge
    · exact hpost a ha h
  refine ⟨?_, le_antisymm hpa hap⟩
  by_contra hd
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd
  have haq := hmin q hq (he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqd p) t)
  have hqa := le_antisymm ((hpre q hq hqd).trans hpa) haq
  exact had (hqa ▸ hqd)

/-- Removing the least prime from the earlier prefix rescales the threshold. -/
private theorem strip_iff {T : ℝ} {a n d p t : ℕ} (ha : a.Prime)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ a * n → a ≤ q) :
    Stop T (a*n) (a*d) p t ↔ Stop (T/a) n d p t := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha.pos
  unfold Stop
  rw [mul_assoc a d p, mul_assoc a (d*p) t, mul_right_inj' ha.ne_zero,
    Nat.cast_mul, mul_assoc (a : ℝ), lt_div_iff₀' ha', div_le_iff₀' ha']
  constructor
  · rintro ⟨he, hd, hp, ht, hlo, hhi, hpre, hpost⟩
    refine ⟨he, Nat.pos_of_ne_zero ?_, hp, ht, hlo, hhi, ?_, hpost⟩
    · rintro rfl
      simp at hd
    · exact fun q hq hqd => hpre q hq (dvd_mul_of_dvd_right hqd a)
  · rintro ⟨he, hd, hp, ht, hlo, hhi, hpre, hpost⟩
    refine ⟨he, Nat.mul_pos ha.pos hd, hp, ht, hlo, hhi, ?_, hpost⟩
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq ha).mp h]
      apply hmin p hp
      rw [← he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p d) t) a
    · exact hpre q hq h

theorem exists_unique_stop {T : ℝ} {m : ℕ} (ht : 1 < T) (hm : T ≤ m) :
    ∃! z : ℕ × ℕ × ℕ, Stop T m z.1 z.2.1 z.2.2 := by
  induction m using Nat.strong_induction_on generalizing T with
  | ind m ih =>
    have hm1 : 1 < m := by exact_mod_cast ht.trans_le hm
    let a := m.minFac
    have ha : a.Prime := Nat.minFac_prime hm1.ne'
    obtain ⟨n, he⟩ : a ∣ m := Nat.minFac_dvd m
    have hn : 0 < n := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at he
      omega
    have hmin : ∀ q : ℕ, q.Prime → q ∣ a * n → a ≤ q := by
      intro q hq hq'
      rw [← he] at hq'
      exact Nat.minFac_le_of_dvd hq.two_le hq'
    rw [he] at hm ⊢
    rcases le_or_gt T (a : ℝ) with hTa | haT
    · refine ⟨(1, a, n), ?_, ?_⟩
      · refine ⟨by simp, by simp, ha, hn, by simpa using ht, by simpa using hTa, ?_, ?_⟩
        · intro q hq hq'
          exact (hq.ne_one (Nat.eq_one_of_dvd_one hq')).elim
        · exact fun q hq hq' => hmin q hq (dvd_mul_of_dvd_right hq' a)
      · rintro ⟨d, p, t⟩ (hs : Stop T (a*n) d p t)
        rcases first_or_dvd ha hmin hs with ⟨rfl, rfl⟩ | had
        · have htn : t = n := mul_left_cancel₀ ha.ne_zero (by simpa using hs.1)
          rw [htn]
        · have had' : (a : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hs.2.1 had
          exact ((hs.2.2.2.2.1).not_ge (hTa.trans had')).elim
    · have ha' : 0 < (a : ℝ) := by exact_mod_cast ha.pos
      have hlt : n < m := he.symm ▸ lt_mul_of_one_lt_left hn ha.one_lt
      have hlo : 1 < T / a := (lt_div_iff₀' ha').mpr (by simpa using haT)
      have hhi : T / a ≤ n := (div_le_iff₀' ha').mpr (by simpa using hm)
      obtain ⟨⟨d, p, t⟩, hs, hu⟩ := ih n hlt hlo hhi
      refine ⟨(a*d, p, t), (strip_iff ha hmin).mpr hs, ?_⟩
      rintro ⟨e, q, u⟩ (hz : Stop T (a*n) e q u)
      rcases first_or_dvd ha hmin hz with ⟨rfl, rfl⟩ | ⟨f, rfl⟩
      · exact (haT.not_ge (by simpa using hz.2.2.2.2.2.1)).elim
      · exact congrArg (fun z : ℕ × ℕ × ℕ => (a*z.1, z.2))
          (hu (f, q, u) ((strip_iff ha hmin).mp hz))


end Goldbach19.PrimeCut
