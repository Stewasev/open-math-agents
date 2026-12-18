import OMAReductions.R_mo_378950_R1

-- Step mo-378950.R1.H3: hypothesis H3 of reduction mo-378950.R1
-- Credit: @Stewasev

open Filter
open scoped Topology

namespace OMA.P_mo_378950_R1_H3

open OMA.S_mo_378950 (scale)

private noncomputable def a (n : ℕ) : ℝ :=
  (n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))

private lemma logb2_pos (x : ℝ) (hx : 3 ≤ x) : 0 < Real.logb 2 x := by
  apply Real.logb_pos (by norm_num : (1 : ℝ) < 2)
  linarith

private lemma sqrt_logb2_pos (n : ℕ) : 0 < Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) :=
  Real.sqrt_pos.mpr (logb2_pos _ (le_max_left 3 _))

private lemma sq_div_log_mono : MonotoneOn (fun x : ℝ => x ^ 2 / Real.log x) (Set.Ici 3) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 3)
  · apply ContinuousOn.div (continuousOn_pow 2)
    · exact Real.continuousOn_log.mono (fun x hx => by simp only [Set.mem_Ici] at hx; simp; linarith)
    · intro x hx
      have h1 : (1 : ℝ) < x := by simp only [Set.mem_Ici] at hx; linarith
      exact (Real.log_pos h1).ne'
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact ((differentiableAt_pow 2).div (Real.differentiableAt_log hx0) hlog).differentiableWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hd : HasDerivAt (fun x : ℝ => x ^ 2 / Real.log x)
        (((2 * x ^ (2 - 1)) * Real.log x - x ^ 2 * x⁻¹) / (Real.log x) ^ 2) x :=
      (hasDerivAt_pow 2 x).div (Real.hasDerivAt_log hx0) hlog_pos.ne'
    rw [hd.deriv]
    apply div_nonneg _ (sq_nonneg _)
    have hexp : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp
    have hlogx : (1 : ℝ) < Real.log x := hlog3.trans (Real.log_lt_log (by norm_num) hx)
    have hx2 : x ^ 2 * x⁻¹ = x := by field_simp [hx0]
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, hx2]
    nlinarith

private lemma a_mono : Monotone a := by
  have hle_of_ge3 : ∀ {m n : ℕ}, 3 ≤ m → m ≤ n → a m ≤ a n := by
    intro m n hm hmn
    have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hm.trans hmn)
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hsq : (m : ℝ) ^ 2 / Real.log (m : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) :=
      sq_div_log_mono hm' hn' hmn'
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha_sq : ∀ k : ℕ, 3 ≤ k → (a k) ^ 2 = Real.log 2 * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) := by
      intro k hk
      have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hmax : max (3 : ℝ) (k : ℝ) = (k : ℝ) := max_eq_right hk'
      have hpos : 0 < Real.logb 2 (k : ℝ) := logb2_pos _ hk'
      dsimp [a]
      rw [hmax, div_pow, Real.sq_sqrt hpos.le, Real.logb]
      field_simp [hlog2.ne', (Real.log_pos (by linarith : (1 : ℝ) < k)).ne']
    have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k =>
      div_nonneg (Nat.cast_nonneg k) (sqrt_logb2_pos k).le
    rw [← Real.sqrt_sq (ha_nonneg m), ← Real.sqrt_sq (ha_nonneg n)]
    apply Real.sqrt_le_sqrt
    rw [ha_sq m hm, ha_sq n (hm.trans hmn)]
    exact mul_le_mul_of_nonneg_left hsq hlog2.le
  have hle_of_le3 : ∀ {m n : ℕ}, m ≤ n → n ≤ 3 → a m ≤ a n := by
    intro m n hmn hn3
    have hm' : (m : ℝ) ≤ 3 := by exact_mod_cast (hmn.trans hn3)
    have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
    dsimp [a]
    rw [max_eq_left hm', max_eq_left hn']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmn) (Real.sqrt_nonneg _)
  intro m n hmn
  by_cases hn3 : n ≤ 3
  · exact hle_of_le3 hmn hn3
  · by_cases hm3 : 3 ≤ m
    · exact hle_of_ge3 hm3 hmn
    · exact (hle_of_le3 (by omega : m ≤ 3) le_rfl).trans (hle_of_ge3 le_rfl (by omega))

private lemma scale_mono : Monotone scale := by
  intro m n hmn
  exact max_le_max le_rfl (Nat.floor_mono (a_mono hmn))

private lemma tendsto_sqrt_logb2 :
    Tendsto (fun n : ℕ => Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogb : Tendsto (fun n : ℕ => Real.logb 2 (max 3 (n : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log 2) atTop atTop :=
      hlog.atTop_div_const (Real.log_pos (by norm_num))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [max_eq_right hn', Real.logb]
  exact Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [Filter.tendsto_atTop.mp hlogb (max b 0 ^ 2)] with n hn
    have h0 : 0 ≤ max b 0 := le_max_right b 0
    have hle : max b 0 ≤ Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) := by
      rw [← Real.sqrt_sq h0]
      exact Real.sqrt_le_sqrt hn
    exact (le_max_left b 0).trans hle

private lemma tendsto_a_div_n : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (Real.logb 2 (max 3 (n : ℝ))))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_logb2
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [a]
  field_simp [hn0]

private lemma tendsto_a_atTop : Tendsto a atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (Real.log 2) * Real.sqrt (n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => by
        filter_upwards [Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop (max b 0 ^ 2)] with n hn
        have h0 : 0 ≤ max b 0 := le_max_right b 0
        exact (le_max_left b 0).trans (by rw [← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt hn)
    exact Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))) h1
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hmax : max (3 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right hn'
  dsimp [a]
  rw [hmax, Real.logb, Real.sqrt_div hlog_pos.le, div_div_eq_mul_div, mul_comm (n : ℝ)]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) := by
    calc Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  nlinarith [Real.sqrt_nonneg (Real.log 2)]

private lemma tendsto_scale_div_a : Tendsto (fun n : ℕ => (scale n : ℝ) / a n) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n : ℕ => 1 - (a n)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp tendsto_a_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.tendsto_atTop.mp tendsto_a_atTop 1] with n hn
    have ha_pos : 0 < a n := by linarith
    have hfl : 1 ≤ ⌊a n⌋₊ := Nat.le_floor (by exact_mod_cast hn)
    have hsc : scale n = ⌊a n⌋₊ := max_eq_right hfl
    rw [hsc]
    have hlt : a n - 1 < (⌊a n⌋₊ : ℝ) := Nat.sub_one_lt_floor (a n)
    have hdiv : (a n - 1) / a n ≤ (⌊a n⌋₊ : ℝ) / a n :=
      div_le_div_of_nonneg_right hlt.le ha_pos.le
    calc 1 - (a n)⁻¹ = (a n - 1) / a n := by field_simp [ha_pos.ne']
      _ ≤ (⌊a n⌋₊ : ℝ) / a n := hdiv
  · filter_upwards [Filter.tendsto_atTop.mp tendsto_a_atTop 1] with n hn
    have ha_pos : 0 < a n := by linarith
    have hfl : 1 ≤ ⌊a n⌋₊ := Nat.le_floor (by exact_mod_cast hn)
    have hsc : scale n = ⌊a n⌋₊ := max_eq_right hfl
    rw [hsc]
    exact (div_le_one ha_pos).mpr (Nat.floor_le ha_pos.le)

end OMA.P_mo_378950_R1_H3

theorem OMA.solution : OMA.R_mo_378950_R1.H3 :=
  ⟨OMA.P_mo_378950_R1_H3.scale_mono,
   OMA.P_mo_378950_R1_H3.tendsto_scale_div_a,
   OMA.P_mo_378950_R1_H3.tendsto_a_div_n⟩
