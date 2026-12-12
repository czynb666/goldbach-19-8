import Goldbach19.EndpointPowers

/-! # From finite height and length data to exponents

Here `L` is the normalized squared height, `S` is the prime width, and
`D` is the width of the second original factor. The trimming step sets
`σ` and its complementary loss `e₀` without changing the block. -/

noncomputable section
namespace Goldbach19.EndpointPowers

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

variable {Q S N L P D : ℝ}

structure FiniteScales (p : Params) (Q S N L P : ℝ) : Prop where
  base : 1 < Q
  width : S = Q^p.a
  count : N = Q^(p.ν-p.u)
  height : L = Q^(2+p.g)
  lower : Q^(1-p.u) ≤ P
  upper : P ≤ Q
  gap : (2:ℝ)^629 < Q^p.gap
  e : p.e₀ = p.u - p.σ
  pi : p.π₀ = 0
  xi : p.ξ = 0

theorem finite_scales (hQ : 1 < Q) (hn : 0 < N) (hl : 0 < L) (hs : 0 < S)
    (hsd : S ≤ D) (hsize : S*D^4 ≤ Q^2) (hw : L < Q^2*(S*D))
    (hp : N*L ≤ P*Q^3) (hp' : P ≤ Q)
    (hex : 2^629*Q^(27/4:ℝ) < N*L^2) :
    ∃ p : Params, FiniteScales p Q S N L P ∧ p.σ = 0 := by
  have hq := zero_lt_one.trans hQ
  let a := Real.logb Q S
  let b := Real.logb Q D
  let n := Real.logb Q N
  let h := Real.logb Q L
  have ha : Q^a = S := Real.rpow_logb hq hQ.ne' hs
  have hb : Q^b = D := Real.rpow_logb hq hQ.ne' (hs.trans_le hsd)
  have hN : Q^n = N := Real.rpow_logb hq hQ.ne' hn
  have hL : Q^h = L := Real.rpow_logb hq hQ.ne' hl
  have hab : a ≤ b := (Real.rpow_le_rpow_left_iff hQ).mp (by rwa [ha,hb])
  have h4 : a + b * ↑(4:ℕ) ≤ 2 := by
    apply (Real.rpow_le_rpow_left_iff hQ).mp
    rwa [Real.rpow_add hq,Real.rpow_mul_natCast hq.le,ha,hb,Real.rpow_two]
  have hh : h < 2+(a+b) := by
    apply (Real.rpow_lt_rpow_left_iff hQ).mp
    rwa [Real.rpow_add hq,Real.rpow_add hq,Real.rpow_two,ha,hb,hL]
  have hP : Q^(n+h-3) ≤ P := by
    rw [Real.rpow_sub hq,Real.rpow_add hq,hN,hL,show Q^(3:ℝ) = Q^3 by simp]
    exact (div_le_iff₀ (by positivity)).mpr hp
  have hu : n+h-3 ≤ 1 := by
    apply (Real.rpow_le_rpow_left_iff hQ).mp
    rw [Real.rpow_one]
    exact hP.trans hp'
  have hg : (2:ℝ)^629 < Q^(n+h*↑(2:ℕ)-27/4) := by
    rw [Real.rpow_sub hq,Real.rpow_add hq,Real.rpow_mul_natCast hq.le,hN,hL]
    exact (lt_div_iff₀ (by positivity)).mpr hex
  have hg' : 0 < n+h*↑(2:ℕ)-27/4 := by
    apply (Real.rpow_lt_rpow_left_iff hQ).mp
    rw [Real.rpow_zero]
    exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans_lt hg
  push_cast at h4 hg hg'
  let u := 4 - n - h
  let w := 14/5 - h
  have hu' : 0 ≤ u := by unfold u; linarith only [hu]
  have hw' : 0 ≤ w := by unfold w; linarith only [hh,hab,h4]
  have hbudget : u + w ≤ 1/20 := by unfold u w; linarith only [hg']
  have hlo : -(4*w)/3 ≤ a-2/5 := by unfold w; linarith only [hh,h4]
  have hhi : a-2/5 ≤ 0 := by linarith only [hab,h4]
  let p : Params := ⟨u,w,a-2/5,0,u,0,0,hu',hw',hbudget,hlo,hhi,le_rfl,hu',hu',
    (sub_zero u).symm.le,le_rfl,le_rfl,le_rfl⟩
  refine ⟨p,⟨hQ,?_,?_,?_,?_,hp',?_,(sub_zero u).symm,rfl,rfl⟩,rfl⟩
  · rw [show p.a = a by simp [p,Params.a],ha]
  · rw [show p.ν-p.u = n by dsimp [p,Params.ν,u,w]; ring,hN]
  · rw [show 2+p.g = h by dsimp [p,Params.g,w]; ring,hL]
  · rw [show 1-p.u = n+h-3 by dsimp [p,u]; ring]; exact hP
  · rw [show p.gap = n+h*2-27/4 by dsimp [p,Params.gap,u,w]; ring]; exact hg

variable {p : Params}

theorem FiniteScales.reweight (h : FiniteScales p Q S N L P) {σ : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ p.u) :
    ∃ p' : Params, FiniteScales p' Q S N L P ∧ p'.σ = σ ∧ p'.u = p.u ∧
      p'.w = p.w ∧ p'.d = p.d := by
  let p' : Params := ⟨p.u,p.w,p.d,σ,p.u-σ,0,0,p.hu,p.hw,p.budget,p.dlo,p.dhi,
    hσ,hσ',sub_nonneg.mpr hσ',sub_le_sub_left hσ _,le_rfl,hσ,le_rfl⟩
  exact ⟨p',⟨h.base,h.width,h.count,h.height,h.lower,h.upper,h.gap,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem FiniteScales.mass (h : FiniteScales p Q S N L P) :
    N*L = (Q^2)^2*Q^(-p.u) := by
  have hq := zero_lt_one.trans h.base
  rw [h.count,h.height,← Real.rpow_add hq,← pow_mul,← Real.rpow_natCast,
    ← Real.rpow_add hq]
  congr 1
  unfold Params.ν Params.g
  push_cast
  ring

end Goldbach19.EndpointPowers
end
