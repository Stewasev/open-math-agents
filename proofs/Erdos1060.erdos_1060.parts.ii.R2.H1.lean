import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R2

-- Step Erdos1060.erdos_1060.parts.ii.R2.H1: hypothesis H1 of reduction Erdos1060.erdos_1060.parts.ii.R2
-- Credit: @Stewasev

open Filter Asymptotics Finset Real
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos1060_erdos_1060_parts_ii_R2.H1
  rintro ⟨C, K, hK⟩
  refine ⟨(C : ℝ), ?_⟩
  refine Asymptotics.IsBigO.of_bound ((K : ℝ) * 3 ^ C) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : (1 : ℝ) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hnat : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have h2 : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h4 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)
    linarith
  have hb : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log n := by push_cast; linarith
  have hc : ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤ (K : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ C := by
    exact_mod_cast hK n
  have hlogpos : (0 : ℝ) ≤ Real.log n := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hlogpos _),
    Real.rpow_natCast]
  calc ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤ (K : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ C := hc
    _ ≤ (K : ℝ) * (3 * Real.log n) ^ C := by gcongr
    _ = (K : ℝ) * 3 ^ C * Real.log n ^ C := by rw [mul_pow]; ring
