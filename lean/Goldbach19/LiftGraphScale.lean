import Goldbach19.EndpointPowers

/-!
# Finite scales for the selected graph

`V` is the retained collision energy, whereas `v` counts vertices of a single
graph. The degree threshold is available before selecting the graph. After
selection it is the ratio `v / D^2`, not a separate bound on `v`, that controls
the path scales. The upper bound on the sum of Fejer costs is an input.
-/

namespace Goldbach19.LiftGraph

open EndpointPowers

set_option maxHeartbeats 800000

/-- Take `W = N * S^2`. The original and finer grids use `k = 215` and `k = 207`,
respectively. The last inequality suffices for the degree threshold on either grid. -/
theorem pruned_scales {Q u c W V₀ V Rc μ : ℝ} {k : ℕ}
    (hQ : 1 < Q) (hu : 0 ≤ u) (hc : 0 ≤ c) (hk : 49 ≤ k) (hW : 0 < W)
    (hbase : 2^(k+20) * Q^(c-u) ≤ V₀ / W) (hkeep : V₀ / 2 ≤ V) (hcap : V ≤ 128 * W)
    (hr : Rc = W / V) (hm : μ = 2^20 * W / V₀) :
    0 < V ∧ 1 / 128 ≤ Rc ∧ Rc ≤ Q^(u-c) / 2^(k+19) ∧
    max 0 (Real.logb Q Rc) ≤ u ∧ μ ≤ Q^(u-c) / 2^k ∧ μ ≤ Q^u / 2^49 := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hx : 0 < Q^(u-c) := Real.rpow_pos_of_pos hq _
  have ht : 2^(k+20) * W ≤ V₀ * Q^(u-c) := by
    have h := (le_div_iff₀ hW).mp hbase
    rw [show c-u = -(u-c) by ring, Real.rpow_neg hq.le, ← div_eq_mul_inv, div_mul_eq_mul_div] at h
    exact (div_le_iff₀ hx).mp h
  have hV₀ : 0 < V₀ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ht) hx.le
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hkeep
  have hlo : 1 / 128 ≤ Rc := by
    rw [hr]
    exact (div_le_div_iff₀ (by norm_num) hV).mpr (by linarith only [hcap])
  have hhi : Rc ≤ Q^(u-c) / 2^(k+19) := by
    rw [hr]
    apply (div_le_div_iff₀ hV (by positivity)).mpr
    calc
      W * 2^(k+19) = 2^(k+20) * W / 2 := by
        rw [show k+20 = k+19+1 by omega, pow_succ (2:ℝ) (k+19)]
        ring
      _ ≤ V₀ * Q^(u-c) / 2 := div_le_div_of_nonneg_right ht (by norm_num)
      _ = Q^(u-c) * (V₀ / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkeep hx.le
  have hmu : μ ≤ Q^(u-c) / 2^k := by
    rw [hm]
    apply (div_le_div_iff₀ hV₀ (by positivity)).mpr
    calc
      2^20 * W * 2^k = 2^(k+20) * W := by rw [pow_add]; ring
      _ ≤ V₀ * Q^(u-c) := ht
      _ = _ := mul_comm _ _
  have hxu : Q^(u-c) ≤ Q^u := Real.rpow_le_rpow_of_exponent_le hQ.le (sub_le_self _ hc)
  have hrp : 0 < Rc := lt_of_lt_of_le (by norm_num) hlo
  refine ⟨hV, hlo, hhi, max_le hu ((Real.logb_le_iff_le_rpow hQ hrp).mpr ?_), hmu, ?_⟩
  · exact hhi.trans ((div_le_self hx.le (one_le_pow₀ (by norm_num))).trans hxu)
  · have hpow : (2:ℝ)^49 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    exact hmu.trans ((div_le_div_of_nonneg_left hx.le (by positivity) hpow).trans
      (div_le_div_of_nonneg_right hxu (by positivity)))

/-- Clipping the logarithm costs a factor of 128 only in the reciprocal. -/
theorem density_powers {Q Rc σ : ℝ} (hQ : 1 < Q) (hlo : 1 / 128 ≤ Rc)
    (hs : σ = max 0 (Real.logb Q Rc)) :
    Rc ≤ Q^σ ∧ 1 / Rc ≤ 128 / Q^σ := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hr : 0 < Rc := lt_of_lt_of_le (by norm_num) hlo
  constructor
  · apply (Real.logb_le_iff_le_rpow hQ hr).mp
    rw [hs]
    exact le_max_right _ _
  · apply (div_le_div_iff₀ hr (Real.rpow_pos_of_pos hq σ)).mpr
    rw [one_mul, hs]
    rcases le_total (Real.logb Q Rc) 0 with h | h
    · rw [max_eq_left h, Real.rpow_zero]
      linarith only [hlo]
    · rw [max_eq_right h, Real.rpow_logb hq hQ.ne' hr]
      linarith only [hr]

/-- Express the physical bandwidth in the endpoint parametrization. -/
theorem band_power (p : Params) {Q S : ℝ} (hQ : 0 < Q) (hS : S = Q^p.a) :
    Q^2 / S = Q^p.b := by
  rw [Params.b, Real.rpow_sub hQ, Real.rpow_two, hS]

/-- The scalar factor in the Fejer estimate, without assuming any bound for
the sum of the costs itself. -/
theorem fejer_scale (p : Params) {Q P N S B V Rc : ℝ}
    (hQ : 1 < Q) (hP : 0 ≤ P) (hPQ : P ≤ Q) (hV : 0 < V)
    (hN : N = Q^(p.ν-p.u)) (hS : S = Q^p.a) (hB : B = Q^p.b)
    (hr : Rc = N * S^2 / V) (hrec : 1 / Rc ≤ 128 / Q^p.σ) :
    (P / Q)^2 + V / (B * S) ≤ 2^8 * Q^p.lam := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hn : 0 < N := by rw [hN]; positivity
  have hs : 0 < S := by rw [hS]; positivity
  have hb : 0 < B := by rw [hB]; positivity
  have h1 : (P / Q)^2 ≤ 1 := pow_le_one₀ (div_nonneg hP hq.le) ((div_le_one₀ hq).mpr hPQ)
  have h2 : N * S / (B * Q^p.σ) ≤ Q^p.lam := by
    rw [hN, hS, hB, ← Real.rpow_add hq, ← Real.rpow_add hq, ← Real.rpow_sub hq]
    apply Real.rpow_le_rpow_of_exponent_le hQ.le
    have hl : p.ν - 2*p.σ + p.a - p.b ≤ p.lam := by
      rw [p.fejer_tests.1]
      exact le_max_right _ _
    linarith only [hl, p.shi]
  have h3 : V / (B * S) ≤ 128 * Q^p.lam := by
    calc
      V / (B * S) = (N * S / B) * (1 / Rc) := by rw [hr]; field_simp
      _ ≤ (N * S / B) * (128 / Q^p.σ) := mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = 128 * (N * S / (B * Q^p.σ)) := by rw [div_mul_div_comm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
  linarith only [h1, h3, Real.one_le_rpow hQ.le p.lam_bounds.1]

/-- Specializing the endpoint losses eliminates the unused dyads. -/
theorem graph_exponents (p : Params) (he : p.e₀ = p.u - p.σ) (hp : p.π₀ = 0) (hx : p.ξ = 0) :
    p.H = 4*p.σ + p.lam ∧ p.zStar = p.ν - p.u + 7*p.σ + 2*p.lam := by
  constructor
  · unfold Params.H Params.r₀
    rw [he, hp, hx]
    ring
  · rw [p.zStar_eq, he, hp, hx]
    ring

/-- `T` denotes the sum of the Fejer costs. This bound does not involve the
number of vertices or the degree of the graph to be selected. -/
theorem dstar_lower {N S V Rc F T R Dstar : ℝ}
    (hN : 0 < N) (hS : 0 < S) (hV : 0 < V) (hT : 0 < T)
    (hr : Rc = N * S^2 / V) (hR : R = V^3 / (8 * N^2 * S))
    (hcost : T ≤ 2^28 * S^3 * V * F) (hd : Dstar = R^2 / (4 * S * T * V)) :
    S^2 / (2^36 * Rc^4 * F) ≤ Dstar := by
  have hf : 0 < F := pos_of_mul_pos_right (hT.trans_le hcost) (by positivity)
  calc
    S^2 / (2^36 * Rc^4 * F) = R^2 / (4 * S * (2^28 * S^3 * V * F) * V) := by
      rw [hr, hR]
      field_simp
      ring
    _ ≤ R^2 / (4 * S * T * V) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by positivity)) hV.le)
    _ = _ := hd.symm

/-- Square only the weighted part of the lower bound. The eighth power of
`Rc` drops to the seventh because `V * Rc = N * S^2`. -/
theorem joint_degree {N S V Rc F Dstar v D : ℝ}
    (hN : 0 < N) (hS : 0 < S) (hV : 0 < V) (hF : 0 < F) (hr : Rc = N * S^2 / V)
    (hfloor : S^2 / (2^36 * Rc^4 * F) ≤ Dstar) (hv : 0 ≤ v)
    (hD : Dstar * (1 + S * Real.sqrt (v / V)) ≤ D) :
    Dstar ≤ D ∧ 0 < D ∧ S^4 * v / D^2 ≤ 2^72 * N * Rc^7 * F^2 := by
  have hrp : 0 < Rc := by rw [hr]; positivity
  have hd : 0 < Dstar := lt_of_lt_of_le (by positivity) hfloor
  have hw : 0 ≤ S * Real.sqrt (v / V) := mul_nonneg hS.le (Real.sqrt_nonneg _)
  have hle : Dstar ≤ D := (le_mul_of_one_le_right hd.le (le_add_of_nonneg_right hw)).trans hD
  have hpos := hd.trans_le hle
  have hsmall : S^2 / (2^36 * Rc^4 * F) * (S * Real.sqrt (v / V)) ≤ D :=
    (mul_le_mul hfloor (le_add_of_nonneg_left zero_le_one) hw hd.le).trans hD
  have hsq := pow_le_pow_left₀ (by positivity) hsmall 2
  rw [mul_pow, mul_pow S, Real.sq_sqrt (div_nonneg hv hV.le)] at hsq
  refine ⟨hle, hpos, (div_le_iff₀ (pow_pos hpos 2)).mpr ?_⟩
  calc
    S^4 * v = 2^72 * N * Rc^7 * F^2 *
        ((S^2 / (2^36 * Rc^4 * F))^2 * (S^2 * (v / V))) := by
      rw [hr]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

private theorem power_as_rpow {Q : ℝ} (hQ : 0 < Q) (x : ℝ) (n : ℕ) :
    (Q^x)^n = Q^((n:ℝ) * x) := by
  rw [← Real.rpow_mul_natCast hQ.le, mul_comm x]

/-- The threshold needed for selection, the unconditional lower degree scale,
and both parts of the joint estimate for any graph meeting the selection test. -/
theorem graph_scales (p : Params) {Q N S V Rc F T R Dstar μ : ℝ}
    (he : p.e₀ = p.u - p.σ) (hp : p.π₀ = 0) (hx : p.ξ = 0)
    (hQ : 1 ≤ Q) (hN : N = Q^(p.ν-p.u)) (hS : S = Q^p.a) (hV : 0 < V) (hT : 0 < T)
    (hr : Rc = N * S^2 / V) (hrQ : Rc ≤ Q^p.σ) (hm : μ ≤ Q^p.u / 2^49)
    (hF : F ≤ 2^8 * Q^p.lam) (hcost : T ≤ 2^28 * S^3 * V * F)
    (hR : R = V^3 / (8 * N^2 * S)) (hd : Dstar = R^2 / (4 * S * T * V)) :
    24 * μ * S ≤ Dstar ∧ Q^(2*p.a-p.H) / 2^44 ≤ Dstar ∧
    ∀ {v D : ℝ}, 0 ≤ v → Dstar * (1 + S * Real.sqrt (v / V)) ≤ D →
      Dstar ≤ D ∧ 0 < D ∧ S^4 * v / D^2 ≤ 2^72 * N * Rc^7 * F^2 ∧
      2^72 * N * Rc^7 * F^2 ≤ 2^88 * Q^p.zStar := by
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have hn : 0 < N := by rw [hN]; positivity
  have hs : 0 < S := by rw [hS]; positivity
  have hrp : 0 < Rc := by rw [hr]; positivity
  have hf : 0 < F := pos_of_mul_pos_right (hT.trans_le hcost) (by positivity)
  obtain ⟨hH, hz⟩ := graph_exponents p he hp hx
  have hfloor := dstar_lower hn hs hV hT hr hR hcost hd
  have hdeg : Q^(2*p.a-p.H) / 2^44 ≤ Dstar := by
    calc
      Q^(2*p.a-p.H) / 2^44 = S^2 / (2^36 * (Q^p.σ)^4 * (2^8 * Q^p.lam)) := by
        rw [hS, power_as_rpow hq p.a 2, power_as_rpow hq p.σ 4, hH, Real.rpow_sub hq,
          Real.rpow_add hq (4*p.σ) p.lam, ← div_mul_eq_div_div]
        push_cast
        congr 1
        ring
      _ ≤ S^2 / (2^36 * Rc^4 * F) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hrQ 4) (by positivity))
          hF hf.le (by positivity))
      _ ≤ _ := hfloor
  refine ⟨?_, hdeg, ?_⟩
  · have hu : p.u + p.a ≤ 2*p.a-p.H := by
      linarith only [p.H_bounds.1, p.scales.2.2.1, p.budget, p.hw]
    calc
      24 * μ * S ≤ 24 * (Q^p.u / 2^49) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hs.le
      _ = (24 / 2^49) * Q^(p.u + p.a) := by rw [hS, Real.rpow_add hq]; ring
      _ ≤ (1 / 2^44) * Q^(2*p.a-p.H) := mul_le_mul (by norm_num)
        (Real.rpow_le_rpow_of_exponent_le hQ hu) (by positivity) (by positivity)
      _ = Q^(2*p.a-p.H) / 2^44 := by ring
      _ ≤ _ := hdeg
  · intro v D hv hD
    obtain ⟨hle, hpos, hratio⟩ := joint_degree hn hs hV hf hr hfloor hv hD
    refine ⟨hle, hpos, hratio, ?_⟩
    calc
      2^72 * N * Rc^7 * F^2 ≤ 2^72 * N * (Q^p.σ)^7 * (2^8 * Q^p.lam)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hrQ 7) (by positivity))
          (pow_le_pow_left₀ hf.le hF 2) (sq_nonneg _) (by positivity)
      _ = 2^88 * Q^p.zStar := by
        rw [hN, power_as_rpow hq p.σ 7, mul_pow (2^8:ℝ) (Q^p.lam), power_as_rpow hq p.lam 2,
          hz, Real.rpow_add hq (p.ν-p.u + 7*p.σ) (2*p.lam), Real.rpow_add hq (p.ν-p.u) (7*p.σ)]
        push_cast
        ring

/-- With `k = 629` the strict fourth-moment budget gives `2^12580 < Q`.
Keep the exponent symbolic to avoid unfolding large numerals during elaboration. -/
theorem base_of_gap (p : Params) {Q : ℝ} {k : ℕ} (hQ : 1 < Q) (hg : 2^k < Q^p.gap) :
    2^(k*20) < Q := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  calc
    (2:ℝ)^(k*20) = ((2:ℝ)^k)^20 := pow_mul _ _ _
    _ < (Q^p.gap)^20 :=
      (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (20:ℕ) ≠ 0)).mpr hg
    _ ≤ Q^(1:ℝ) := by
      rw [power_as_rpow hq]
      apply Real.rpow_le_rpow_of_exponent_le hQ.le
      unfold Params.gap
      push_cast
      linarith only [p.hu, p.hw]
    _ = Q := Real.rpow_one _

set_option maxRecDepth 16384

/-- The same small fraction of the height absorbs the losses on both sides
of the plane comparison. -/
theorem height_power {Q : ℝ} {n : ℕ} (hQ : 2^n < Q) (hn : 120 * 12 ≤ n) :
    1 < Q ∧ 2^120 < Q^(1/12:ℝ) := by
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have h1 : 1 < Q := (one_le_pow₀ h2).trans_lt hQ
  have hq : 0 < Q := zero_lt_one.trans h1
  refine ⟨h1, ?_⟩
  apply (pow_lt_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 2^120)
    (Real.rpow_pos_of_pos hq (1/12)).le (by decide : (12:ℕ) ≠ 0)).mp
  rw [← pow_mul, ← Real.rpow_mul_natCast hq.le, show (1/12:ℝ) * ↑(12:ℕ) = 1 by norm_num,
    Real.rpow_one]
  exact (pow_le_pow_right₀ h2 hn).trans_lt hQ

/-- Numerical inputs to discard the same-label contribution in the moment sum. -/
theorem moment_scales (p : Params) {Q S N V Rc Rb : ℝ} (h1 : 1 < Q) (hlarge : 2^120 < Q^(1/12:ℝ))
    (hS : S = Q^p.a) (hN : 0 < N) (hV : 0 < V) (hr : Rc = N * S^2 / V)
    (hrQ : Rc ≤ Q^p.σ) (hb : Rb ≤ 128 * S) :
    2 * Rb * N ≤ V ∧ 2^27 * S^5 * N^3 ≤ V^3 := by
  have hq : 0 < Q := zero_lt_one.trans h1
  have hs : 0 < S := by rw [hS]; positivity
  have hrp : 0 < Rc := by rw [hr]; positivity
  have h27 : (2:ℝ)^27 ≤ Q^(1/12:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : (27:ℕ) ≤ 120)).trans hlarge.le
  have hpow (i : ℕ) (hi : (i:ℝ) * p.σ ≤ 3 * p.σ) : 2^27 * Rc^i ≤ S := by
    calc
      2^27 * Rc^i ≤ Q^(1/12:ℝ) * (Q^p.σ)^i :=
        mul_le_mul h27 (pow_le_pow_left₀ hrp.le hrQ i) (by positivity) (by positivity)
      _ ≤ S := by
        rw [power_as_rpow hq, ← Real.rpow_add hq, hS]
        apply Real.rpow_le_rpow_of_exponent_le h1.le
        linarith only [hi, p.shi, p.budget, p.hw, p.scales.2.2.1]
  have hlin := hpow 1 (by push_cast; linarith only [p.slo])
  rw [pow_one] at hlin
  have hc : 256 * Rc ≤ S :=
    (mul_le_mul_of_nonneg_right (by norm_num : (256:ℝ) ≤ 2^27) hrp.le).trans hlin
  constructor
  · apply le_of_mul_le_mul_right _ hrp
    calc
      2 * Rb * N * Rc ≤ 2 * (128 * S) * N * Rc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hN.le) hrp.le
      _ = 256 * Rc * (S * N) := by ring
      _ ≤ S * (S * N) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = V * Rc := by rw [hr]; field_simp
  · apply le_of_mul_le_mul_right _ (pow_pos hrp 3)
    calc
      2^27 * S^5 * N^3 * Rc^3 = 2^27 * Rc^3 * (S^5 * N^3) := by ring
      _ ≤ S * (S^5 * N^3) := mul_le_mul_of_nonneg_right (hpow 3 (by norm_num)) (by positivity)
      _ = V^3 * Rc^3 := by rw [hr]; field_simp

/-- The selected-graph ratio gives the path budget. The strict lower bound
also covers the larger threshold used for the integer shift. -/
theorem path_scales (p : Params) {Q S B v D K Z Fp : ℝ}
    (h1 : 1 < Q) (hlarge : 2^120 < Q^(1/12:ℝ))
    (hS : S = Q^p.a) (hB : B = Q^p.b) (hv : 0 < v) (hD : 0 < D)
    (hratio : S^4 * v / D^2 ≤ 2^88 * Q^p.zStar)
    (hK : K = D^2 / (4 * v)) (hZ : Z = S^4 / K) (hFp : Fp = 2^22 * Z) :
    Z ≤ 2^90 * Q^p.zStar ∧ Fp ≤ 2^112 * Q^p.zStar ∧
    Q^(1/12:ℝ) / 2^90 ≤ K ∧ 2^22 < Q^(1/12:ℝ) / 2^90 ∧
    2^28 < K ∧ 256 * Fp < min B (S^4) := by
  have hq : 0 < Q := zero_lt_one.trans h1
  have hkp : 0 < K := by rw [hK]; positivity
  have hz : Z ≤ 2^90 * Q^p.zStar := by
    calc
      Z = 4 * (S^4 * v / D^2) := by rw [hZ, hK, div_div_eq_mul_div]; ring
      _ ≤ 4 * (2^88 * Q^p.zStar) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = _ := by ring
  have hf : Fp ≤ 2^112 * Q^p.zStar := by
    rw [hFp]
    exact (mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 2^22)).trans_eq (by ring)
  have hs : Q^(1/12:ℝ) * Q^p.zStar ≤ S^4 := by
    rw [← Real.rpow_add hq, hS, power_as_rpow hq]
    apply Real.rpow_le_rpow_of_exponent_le h1.le
    push_cast
    linarith only [p.plane_gaps.1]
  have hb : Q^(1/12:ℝ) * Q^p.zStar ≤ B := by
    rw [← Real.rpow_add hq, hB]
    apply Real.rpow_le_rpow_of_exponent_le h1.le
    linarith only [p.plane_gaps.2]
  have hk : Q^(1/12:ℝ) / 2^90 ≤ K := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^90 * Q^p.zStar by positivity)
    calc
      Q^(1/12:ℝ) / 2^90 * (2^90 * Q^p.zStar) = Q^(1/12:ℝ) * Q^p.zStar := by ring
      _ ≤ S^4 := hs
      _ ≤ 2^90 * Q^p.zStar * K := (div_le_iff₀ hkp).mp (hZ.symm.le.trans hz)
      _ = _ := mul_comm _ _
  have h28 : 2^28 < Q^(1/12:ℝ) / 2^90 :=
    (lt_div_iff₀ (by positivity)).mpr (lt_trans (by norm_num : (2:ℝ)^28 * 2^90 < 2^120) hlarge)
  have htop : 256 * Fp < Q^(1/12:ℝ) * Q^p.zStar := by
    calc
      256 * Fp ≤ 256 * (2^112 * Q^p.zStar) := mul_le_mul_of_nonneg_left hf (by norm_num)
      _ = 2^120 * Q^p.zStar := by ring
      _ < _ := mul_lt_mul_of_pos_right hlarge (by positivity)
  exact ⟨hz, hf, hk, lt_trans (by norm_num : (2:ℝ)^22 < 2^28) h28,
    h28.trans_le hk, lt_min (htop.trans_le hb) (htop.trans_le hs)⟩

end Goldbach19.LiftGraph

#print axioms Goldbach19.LiftGraph.pruned_scales
#print axioms Goldbach19.LiftGraph.density_powers
#print axioms Goldbach19.LiftGraph.fejer_scale
#print axioms Goldbach19.LiftGraph.graph_scales
#print axioms Goldbach19.LiftGraph.base_of_gap
#print axioms Goldbach19.LiftGraph.height_power
#print axioms Goldbach19.LiftGraph.moment_scales
#print axioms Goldbach19.LiftGraph.path_scales
