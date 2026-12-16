import OMAReductions.R_Erdos1109_erdos_1109_R2

-- Step Erdos1109.erdos_1109.R2.H1: hypothesis H1 of reduction Erdos1109.erdos_1109.R2
-- Credit: @Stewasev

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R2.H1 := by
  unfold OMA.R_Erdos1109_erdos_1109_R2.H1
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkR : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hkpos : 0 < k := by exact_mod_cast hkR
  have hkε : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  obtain ⟨C, N₀, hC⟩ := h k hkpos
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  have hb := hC N hN0
  have hk' : (k : ℝ) ≠ 0 := hkR.ne'
  have hbR : ((Erdos1109.f N : ℝ)) ^ k ≤ ((C : ℝ) * (N : ℝ) ^ (1 / (k : ℝ))) ^ k := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / (k : ℝ))), ← Real.rpow_mul (by linarith),
      one_div_mul_cancel hk', Real.rpow_one]
    exact_mod_cast hb
  have hf : (Erdos1109.f N : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1 / (k : ℝ)) :=
    le_of_pow_le_pow_left₀ hkpos.ne' (by positivity) hbR
  have hpow : (N : ℝ) ^ (1 / (k : ℝ)) ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hN1 hkε
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (Erdos1109.f N : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1 / (k : ℝ)) := hf
    _ ≤ (C : ℝ) * (N : ℝ) ^ ε := by gcongr
