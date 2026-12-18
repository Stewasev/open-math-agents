import OMAReductions.R_mo_457918_R1

-- Step mo-457918.R1.H1: hypothesis H1 of reduction mo-457918.R1
-- Credit: @Stewasev

namespace OMA.P_mo_457918_R1_H1

open Finset

private lemma stdAddChar_one_zmod2 : ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) := by
  have h := ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
  simp only [Int.cast_one, mul_one, Nat.cast_ofNat] at h
  rw [h]
  have harg : (2 * ↑Real.pi * Complex.I / 2 : ℂ) = ↑Real.pi * Complex.I := by ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma stdAddChar_nat_zmod2 (n : ℕ) :
    ZMod.stdAddChar (n : ZMod 2) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, AddChar.map_add_eq_mul, ih, stdAddChar_one_zmod2, pow_succ]

private lemma sum_neg_one_pow_Icc (m : ℕ) :
    (∑ k ∈ Icc 1 m, (-1 : ℂ) ^ k) = if Odd m then (-1 : ℂ) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmem : m + 1 ∉ Icc 1 m := by simp
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert hmem, ih]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hnot : ¬ Odd (k + k) := by
        rw [Nat.not_odd_iff_even]; exact ⟨k, rfl⟩
      have hodd : Odd (k + k + 1) := ⟨k, by omega⟩
      rw [if_neg hnot, if_pos hodd, add_zero]
      have : (-1 : ℂ) ^ (k + k + 1) = -1 := by
        rw [show k + k + 1 = 2 * k + 1 by omega, pow_add, pow_mul]
        norm_num
      exact this
    · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      have hnot : ¬ Odd (2 * k + 1 + 1) := by
        rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
      rw [if_pos hodd, if_neg hnot]
      have : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
        norm_num
      rw [this]; ring

private lemma innerSum_zmod2_eq (N : ℕ) :
    (∑ n ∈ Icc 1 N,
        (ArithmeticFunction.cardDistinctFactors n : ℂ) * (-1 : ℂ) ^ n) =
      (((if 2 ≤ N then ((N / 2 : ℕ) : ℤ) else 0) -
        (((Icc 1 N).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Odd (N / p))).card : ℤ) : ℤ) : ℂ) := by
  have hcard : ∀ n ∈ Icc 1 N,
      (ArithmeticFunction.cardDistinctFactors n : ℂ) * (-1 : ℂ) ^ n =
        ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n), (-1 : ℂ) ^ n := by
    intro n hn
    have hn0 : n ≠ 0 := by simp only [mem_Icc] at hn; omega
    have hset : (Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n) = n.primeFactors := by
      ext p
      simp only [mem_filter, mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨_, hp, hdvd⟩; exact ⟨hp, hdvd, hn0⟩
      · rintro ⟨hp, hdvd, _⟩
        have hpos : 1 ≤ p := hp.one_lt.le
        have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
        have hnN : n ≤ N := (mem_Icc.mp hn).2
        exact ⟨⟨hpos, hle.trans hnN⟩, hp, hdvd⟩
    rw [hset, sum_const, nsmul_eq_mul, ArithmeticFunction.cardDistinctFactors_apply]
    have hlen : n.primeFactorsList.dedup.length = n.primeFactors.card := by
      rw [← List.card_toFinset]; rfl
    rw [hlen]
  rw [sum_congr rfl hcard]
  have hswap :
      (∑ n ∈ Icc 1 N, ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n), (-1 : ℂ) ^ n) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), (-1 : ℂ) ^ n := by
    trans (∑ n ∈ Icc 1 N, ∑ p ∈ (Icc 1 N).filter Nat.Prime,
        if p ∣ n then (-1 : ℂ) ^ n else 0)
    · refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter, filter_filter]
    · rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_filter]
  rw [hswap]
  have hinner : ∀ p ∈ (Icc 1 N).filter Nat.Prime,
      (∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), (-1 : ℂ) ^ n) =
        ∑ k ∈ Icc 1 (N / p), (-1 : ℂ) ^ (p * k) := by
    intro p hp
    have hp_prime : p.Prime := (mem_filter.mp hp).2
    have hp_pos : 0 < p := hp_prime.pos
    symm
    refine sum_bij (fun k _ => p * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Icc] at hk
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p k⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp_pos.ne' (by omega))
      · exact (Nat.le_div_iff_mul_le hp_pos).mp hk.2 |> fun h => by rwa [mul_comm] at h
    · intro k₁ _ k₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hp_pos h
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn
      rcases hn.2 with ⟨k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      simp only [mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hk0
        have hk : k = 0 := by omega
        subst hk; omega
      · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hn.1.2)
    · intro k _; rfl
  rw [sum_congr rfl hinner]
  have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime,
      (∑ k ∈ Icc 1 (N / p), (-1 : ℂ) ^ (p * k)) =
        (if p = 2 then ((N / 2 : ℕ) : ℂ) else if Odd (N / p) then (-1 : ℂ) else 0) := by
    intro p hp
    have hp_prime : p.Prime := (mem_filter.mp hp).2
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl]
      have h1 : ∀ k ∈ Icc 1 (N / 2), (-1 : ℂ) ^ (2 * k) = 1 := by
        intro k _; rw [pow_mul]; norm_num
      rw [sum_congr rfl h1, sum_const, Nat.card_Icc]
      simp
    · rw [if_neg hp2]
      have hodd : Odd p := hp_prime.odd_of_ne_two hp2
      have h1 : ∀ k ∈ Icc 1 (N / p), (-1 : ℂ) ^ (p * k) = (-1 : ℂ) ^ k := by
        intro k _
        rw [pow_mul, hodd.neg_one_pow]
      rw [sum_congr rfl h1, sum_neg_one_pow_Icc]
  rw [sum_congr rfl hterm]
  rw [sum_ite]
  have h2 : (∑ x ∈ ((Icc 1 N).filter Nat.Prime).filter (fun p => p = 2), ((N / 2 : ℕ) : ℂ)) =
      if 2 ≤ N then ((N / 2 : ℕ) : ℂ) else 0 := by
    by_cases hN : 2 ≤ N
    · rw [if_pos hN]
      have hset : ((Icc 1 N).filter Nat.Prime).filter (fun p => p = 2) = {2} := by
        ext p; simp only [mem_filter, mem_Icc, mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨⟨by omega, hN⟩, Nat.prime_two⟩, rfl⟩
      rw [hset, sum_singleton]
    · rw [if_neg hN]
      have hset : ((Icc 1 N).filter Nat.Prime).filter (fun p => p = 2) = ∅ := by
        ext p; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
        rintro ⟨⟨⟨_, hle⟩, _⟩, rfl⟩; omega
      rw [hset, sum_empty]
  rw [h2]
  have hodd_sum :
      (∑ x ∈ ((Icc 1 N).filter Nat.Prime).filter (fun p => ¬ p = 2),
          if Odd (N / x) then (-1 : ℂ) else 0) =
      -(((Icc 1 N).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Odd (N / p))).card : ℂ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_filter]
    have hset :
        (Icc 1 N).filter (fun a => a.Prime ∧ ¬ a = 2 ∧ Odd (N / a)) =
        (Icc 1 N).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Odd (N / p)) := by
      ext p; simp [ne_eq, and_assoc]
    rw [hset]; ring
  rw [hodd_sum]
  split_ifs <;> simp only [Int.cast_sub, Int.cast_natCast, Int.cast_zero] <;> ring

end OMA.P_mo_457918_R1_H1

theorem OMA.solution : OMA.R_mo_457918_R1.H1 := by
  intro x hx
  have hx0 : 0 ≤ x := by
    by_contra h
    have hs : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)
    linarith
  have huniv : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by
    decide
  rw [huniv, Finset.sum_singleton]
  simp only [inv_one, Units.val_one, OMA.P_mo_457918_R1_H1.stdAddChar_one_zmod2]
  rw [neg_one_mul, norm_neg]
  unfold OMA.S_mo_457918.innerSum
  simp only [mul_one, OMA.P_mo_457918_R1_H1.stdAddChar_nat_zmod2]
  rw [OMA.P_mo_457918_R1_H1.innerSum_zmod2_eq ⌊x⌋₊]
  set N := ⌊x⌋₊
  set A : ℤ := if 2 ≤ N then ((N / 2 : ℕ) : ℤ) else 0
  set B : ℤ := (((Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Odd (N / p))).card : ℤ)
  have hA0 : 0 ≤ A := by
    dsimp [A]; split_ifs <;> positivity
  have hAN : A ≤ (N : ℤ) := by
    dsimp [A]; split_ifs
    · exact_mod_cast Nat.div_le_self N 2
    · exact_mod_cast Nat.zero_le N
  have hB0 : 0 ≤ B := by positivity
  have hBN : B ≤ (N : ℤ) := by
    dsimp [B]
    have hle : ((Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Odd (N / p))).card ≤
        (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    have hcard : (Finset.Icc 1 N).card = N := by simp
    exact_mod_cast hle.trans hcard.le
  have hcast : ((A - B : ℤ) : ℂ) = (((A - B : ℤ) : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have habs : |((A - B : ℤ) : ℝ)| ≤ (N : ℝ) := by
    rw [abs_le]
    constructor
    · have : -(N : ℤ) ≤ A - B := by linarith
      exact_mod_cast this
    · have : A - B ≤ (N : ℤ) := by linarith
      exact_mod_cast this
  exact habs.trans (Nat.floor_le hx0)
