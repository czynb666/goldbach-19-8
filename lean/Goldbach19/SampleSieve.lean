import Goldbach19.SampleClose
import Goldbach19.LabelTest

/-! # The full-table collision inequality for a prime-only short side -/

namespace Goldbach19.Sample

open AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {β : Type} {E : Finset β} {X S K d : ℕ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {Z A C D B : ℝ}

set_option maxRecDepth 4096 in
theorem screened_bins (f : β → ℕ) (a : ℕ × ℕ → ℂ) (b : β → ℂ)
    (cuts : List ((ℕ × ℕ → ℕ) × (β → ℕ))) (q : ℕ × ℕ → ℕ) (v : β → ℕ → ℝ)
    (hB : 1 ≤ B) (hK : K = ⌈1024*B⌉₊) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z ∧ (f m:ℝ) ≤ B)
    (hG : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D)
    (ha : ∀ w ∈ table J S, ‖a w‖ ≤ A) (hb : ∀ m ∈ E, ‖b m‖ ≤ C)
    (hk : ∀ r ∈ cuts, ∀ w ∈ table J S, r.1 w < 2^d) (hq : ∀ w ∈ table J S, q w < 2^d)
    (hw : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1)) :
    ‖screenedSum (table J S) E X t id f a b cuts q v‖^2 ≤
      32*B*Z*(A*(C*D)*((d:ℝ)+1)^(cuts.length+1))^2 *
        (1024*energy (table J S) (bin X K t) K) := by
  have hm := labelled_mass b f hD hZ (fun m h => ⟨(hf m h).1,(hf m h).2.1⟩) hG hb
  have he := label_sieve (orbitLabel X t) a f b cuts q v hB hD (fun m h => (hf m h).2.2)
    hG ha hk hq hw
  have hc : 0 ≤ closePairs (table J S) (orbitLabel X t) B :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hp := zero_lt_one.trans_le hB
  apply he.trans
  rw [show 2*(cuts.length+1) = (cuts.length+1)*2 by omega,pow_mul]
  apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (close_pairs_bins (table J S) (orbitLabel X t) hB hK) (by positivity))
  exact le_of_eq (by ring)

/-- The factor two from `rest_support` is paid by the saved comparison key.
The prime side has no multiplicity loss. -/
theorem sample_budget {N V H U F Y M s R W : ℝ}
    (hN : 0 ≤ N*V) (hH : 0 < H) (hU : 0 < U) (hs : 0 < s)
    (hY : 0 < Y) (hM : 0 < M) (hW : 0 ≤ W)
    (hf : 2*(H*U) ≤ F) (hl : N*V ≤ H*R)
    (hu : R^2 ≤ 32*(Y/s)*(2^81*M/s)*U^2*(1024*W)) :
    N^2*V^2*s^2/(32*1024*F^2*2^80*Y*M) ≤ W := by
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hf
  have hc : 2*(H*U)^2 ≤ F^2 := by
    nlinarith only [sq_nonneg (H*U),pow_le_pow_left₀ (by positivity) hf 2]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (H*R)^2*s^2 := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN hl 2) (sq_nonneg _)
    _ ≤ H^2 * (32*(Y/s)*(2^81*M/s)*U^2*(1024*W)) * s^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (sq_nonneg _)
    _ = W * (32*1024*(2*(H*U)^2)*2^80*Y*M) := by field_simp
    _ ≤ _ := by gcongr

theorem saved_key {H F T : ℝ} (hH : 0 < H) (hT : 0 < T) (hd : 1 ≤ D) (hd' : 1 ≤ d)
    (hb : H*screenCost T (T^2*D^80) D D d 3 ≤ F) :
    2*(H*(T*(T^2*D^80*D)*((d:ℝ)+1)^3)) ≤ F := by
  have hD : 0 < D := zero_lt_one.trans_le hd
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have h2 : 2 ≤ D*((d:ℝ)+1) := (by linarith : 2 ≤ (d:ℝ)+1).trans
    (le_mul_of_one_le_left (by positivity) hd)
  apply le_trans _ hb
  apply (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq
  unfold screenCost
  ring

end Goldbach19.Sample
