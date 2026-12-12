import Goldbach19.KeyEnergy
import Goldbach19.PrefixAbel
import Goldbach19.RepeatedLabels

/-! # A smooth weight and any finite list of comparisons on labelled observations -/

namespace Goldbach19.Collision

open Finset

variable {α β : Type}

private theorem sum_on_keys (S : Finset α) (q : α → ℕ) (g : α → ℂ)
    (v : ℕ → ℂ) :
    (∑ a ∈ S, v (q a) * g a) =
      ∑ b ∈ S.image q, v b * ∑ a ∈ S with q a = b, g a := by
  rw [sum_by_label S (S.image q) q (fun _ ha => mem_image_of_mem q ha)]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem key_abel (S : Finset α) (q : α → ℕ) (g : α → ℂ) (v : ℕ → ℝ)
    (hv : Antitone v) (h0 : ∀ n, 0 ≤ v n) (h1 : ∀ n, v n ≤ 1) :
    ∃ k : ℕ, ‖∑ a ∈ S, (v (q a):ℂ) * g a‖ ≤ ‖∑ a ∈ S with q a < k, g a‖ := by
  let F (b : ℕ) : ℂ := ∑ a ∈ S with q a = b, g a
  obtain ⟨k,hk⟩ := prefix_abel (S.image q) F v (hv.antitoneOn _)
    (fun n _ => h0 n) (fun n _ => h1 n)
  refine ⟨k,?_⟩
  rw [sum_on_keys S q g (fun n => (v n:ℂ))]
  have h := sum_on_keys S q g (fun n => if n < k then (1:ℂ) else 0)
  simp only [ite_mul,one_mul,zero_mul,← sum_filter] at h
  rw [h]
  exact hk

noncomputable def screened (f : β → α → ℂ)
    (cuts : List ((α → ℕ) × (β → ℕ))) (m : β) (s : α) : ℂ :=
  f m s * (if cuts.all (fun c => decide (c.1 s < c.2 m)) then 1 else 0)

theorem screened_energy (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (w : α → ℝ) (cuts : List ((α → ℕ) × (β → ℕ)))
    (q : α → ℕ) (v : β → ℕ → ℝ)
    {b : ℕ} (hs : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^b)
    (hq : ∀ s ∈ S, q s < 2^b)
    (hv : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1))
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    (∑ m ∈ E, ‖∑ s ∈ S, (v m (q s):ℂ) * screened f cuts m s‖^2) ≤
      ((b:ℝ)+1)^(2*(cuts.length+1)) * ∑ s ∈ S, w s := by
  choose k hk using (fun m => key_abel S q (screened f cuts m) (v m)
    (hv m).1 (hv m).2.1 (hv m).2.2)
  let D := ((b:ℝ)+1)^(2*cuts.length)
  have hd : 0 ≤ D := by unfold D; positivity
  have hu : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, screened f cuts m s‖^2) ≤ ∑ s ∈ T, D*w s := by
    intro T hT
    rw [← mul_sum]
    exact key_energy_list E S f w cuts hs hw h T hT
  have he := key_energy E S (screened f cuts) (fun s => D*w s) q k hq
    (fun s hs' => mul_nonneg hd (hw s hs')) hu
  apply (sum_le_sum (s := E) (fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hk m) 2)).trans
  rw [← mul_sum] at he
  apply he.trans_eq
  unfold D
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  ring

end Goldbach19.Collision
