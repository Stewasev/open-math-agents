import OMAReductions.R_Erdos238_erdos_238_R3

-- Step Erdos238.erdos_238.R3.H1: hypothesis H1 of reduction Erdos238.erdos_238.R3
-- Credit: @Stewasev

open Filter Real

private lemma primeGap_gt_one_of_pos {n : ℕ} (hn : 0 < n) : 1 < primeGap n := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : (n.nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hq : ((n + 1).nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)
  have h0 : (0 : ℕ).nth Nat.Prime = 2 := Nat.nth_prime_zero_eq_two
  have h2p : 2 < n.nth Nat.Prime := by
    rw [← h0]
    exact hmono hn
  have hpq : n.nth Nat.Prime < (n + 1).nth Nat.Prime := hmono (Nat.lt_succ_self n)
  have hp_odd : Odd (n.nth Nat.Prime) := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd ((n + 1).nth Nat.Prime) := hq.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hp_odd
  obtain ⟨b, hb⟩ := hq_odd
  unfold primeGap
  omega

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R3.H1 := by
  intro c₁ hc₁
  let M : ℝ := max 10 (64 * c₁ + 64)
  have hM10 : 10 ≤ M := le_max_left _ _
  have hMc : 64 * c₁ + 64 ≤ M := le_max_right _ _
  have hM4 : (10 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM10 4
  filter_upwards [eventually_ge_atTop (M ^ 4)] with x hx
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < log x := log_pos hx1
  let s : ℝ := √(√x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hs4 : s ^ 4 = x := by
    have h1 : s ^ 2 = √x := Real.sq_sqrt (Real.sqrt_nonneg x)
    have h2 : (√x) ^ 2 = x := Real.sq_sqrt hx_pos.le
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (√x) ^ 2 := by rw [h1]
      _ = x := h2
  have hsM : M ≤ s := by
    refine le_of_not_gt fun hlt => ?_
    have : s ^ 4 < M ^ 4 := by
      have h1 : s ^ 2 < M ^ 2 := by nlinarith
      nlinarith
    linarith
  have hlogs : log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlogx_le : log x ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    push_cast
    linarith
  have hlog2_gt : (1 : ℝ) / 2 < log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_lt : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlogx2 : log (x + 2) ≤ log 2 + log x := by
    have hle : x + 2 ≤ 2 * x := by linarith
    calc log (x + 2) ≤ log (2 * x) := Real.log_le_log (by linarith) hle
      _ = log 2 + log x := Real.log_mul (by norm_num) hx_pos.ne'
  have hpi : ((x - 1) * log 2 - log (x + 2)) / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
    Chebyshev.pi_ge' hx1
  have hbound : (c₁ * log x + 1) * log x + log (x + 2) < (x - 1) * log 2 := by
    have h1 : (c₁ * log x + 1) * log x ≤ (c₁ * (4 * s) + 1) * (4 * s) := by
      have : c₁ * log x + 1 ≤ c₁ * (4 * s) + 1 := by nlinarith
      nlinarith
    have h2 : (c₁ * (4 * s) + 1) * (4 * s) + (log 2 + 4 * s) < (s ^ 4 - 1) * (1 / 2) := by
      have hs10 : 10 ≤ s := le_trans hM10 hsM
      have hsc : 64 * c₁ + 64 ≤ s := le_trans hMc hsM
      have hs2 : 100 ≤ s ^ 2 := by nlinarith
      have hs3 : (64 * c₁ + 64) * s ^ 2 ≤ s ^ 3 := by nlinarith
      have hs4' : (64 * c₁ + 64) * s ^ 3 ≤ s ^ 4 := by nlinarith
      nlinarith
    have h3 : (s ^ 4 - 1) * (1 / 2) < (x - 1) * log 2 := by
      rw [hs4]
      nlinarith
    linarith
  have hpi_gt : c₁ * log x + 1 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have hdiv : c₁ * log x + 1 < ((x - 1) * log 2 - log (x + 2)) / log x := by
      rw [lt_div_iff₀ hlogx_pos]
      linarith
    linarith
  have hpi_ge1 : 1 ≤ Nat.primeCounting ⌊x⌋₊ := by
    have : (1 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by nlinarith
    exact_mod_cast this.le
  refine ⟨Nat.primeCounting ⌊x⌋₊ - 1, ?_, fun i => (1 + i.1).nth Nat.Prime, 1, ?_, ?_⟩
  · rw [Nat.cast_sub hpi_ge1, Nat.cast_one]
    linarith
  · intro i
    refine ⟨?_, rfl⟩
    have hi : 1 + i.1 < Nat.primeCounting ⌊x⌋₊ := by omega
    have hlt : (1 + i.1).nth Nat.Prime < ⌊x⌋₊ + 1 :=
      Nat.nth_lt_of_lt_count (by simpa [Nat.primeCounting, Nat.primeCounting'] using hi)
    have hle : (1 + i.1).nth Nat.Prime ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp hlt
    exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le hx_pos.le)
  · intro i
    exact primeGap_gt_one_of_pos (by omega)
