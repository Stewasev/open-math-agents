import OMAReductions.R_mo_75480_R1

-- Step mo-75480.R1.H1: hypothesis H1 of reduction mo-75480.R1
-- Credit: @Stewasev
-- H1 := ∀ m : ℕ, m.Prime → m ≤ 11 →     ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m

open OMA.S_mo_75480 in
theorem sp_iff_aux (n b s d : ℕ) (h : n - 1 = 2 ^ s * d) (hd : ¬ 2 ∣ d) :
    StrongPass n b ↔ ((b : ZMod n) ^ d = 1 ∨ ∃ r < s, (b : ZMod n) ^ (2 ^ r * d) = -1) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero 2)
  have hs : (n - 1).factorization 2 = s := by
    rw [h, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hd0]
    simp [Nat.factorization_pow, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hd]
  have hdd : (n - 1) / 2 ^ s = d := by
    rw [h]; exact Nat.mul_div_cancel_left d (pow_pos two_pos s)
  simp only [StrongPass, hs, hdd]

open OMA.S_mo_75480 in
theorem OMA.solution : OMA.R_mo_75480_R1.H1 := by
  intro m hm hle
  interval_cases m <;> try (exfalso; norm_num at hm; done)
  · refine ⟨9, by decide, by norm_num, by norm_num, ?_, ?_⟩
    · rw [sp_iff_aux 9 2 3 1 (by norm_num) (by norm_num)]
      rintro (h | ⟨r, hr, h⟩)
      · exact absurd h (by reduce_mod_char <;> decide)
      · interval_cases r <;> exact absurd h (by reduce_mod_char <;> decide)
    · intro b hb1 hb2
      interval_cases b <;> rw [sp_iff_aux 9 _ 3 1 (by norm_num) (by norm_num)] <;>
        first
          | (left; reduce_mod_char; done)
          | (right; refine ⟨0, by norm_num, ?_⟩; reduce_mod_char; done)
          | (right; refine ⟨1, by norm_num, ?_⟩; reduce_mod_char; done)
  · refine ⟨2047, by decide, by norm_num, by norm_num, ?_, ?_⟩
    · rw [sp_iff_aux 2047 3 1 1023 (by norm_num) (by norm_num)]
      rintro (h | ⟨r, hr, h⟩)
      · exact absurd h (by reduce_mod_char <;> decide)
      · interval_cases r <;> exact absurd h (by reduce_mod_char <;> decide)
    · intro b hb1 hb2
      interval_cases b <;> rw [sp_iff_aux 2047 _ 1 1023 (by norm_num) (by norm_num)] <;>
        first
          | (left; reduce_mod_char; done)
          | (right; refine ⟨0, by norm_num, ?_⟩; reduce_mod_char; done)
          | (right; refine ⟨1, by norm_num, ?_⟩; reduce_mod_char; done)
  · refine ⟨1373653, by decide, by norm_num, by norm_num, ?_, ?_⟩
    · rw [sp_iff_aux 1373653 5 2 343413 (by norm_num) (by norm_num)]
      rintro (h | ⟨r, hr, h⟩)
      · exact absurd h (by reduce_mod_char <;> decide)
      · interval_cases r <;> exact absurd h (by reduce_mod_char <;> decide)
    · intro b hb1 hb2
      interval_cases b <;> rw [sp_iff_aux 1373653 _ 2 343413 (by norm_num) (by norm_num)] <;>
        first
          | (left; reduce_mod_char; done)
          | (right; refine ⟨0, by norm_num, ?_⟩; reduce_mod_char; done)
          | (right; refine ⟨1, by norm_num, ?_⟩; reduce_mod_char; done)
  · refine ⟨25326001, by decide, by norm_num, by norm_num, ?_, ?_⟩
    · rw [sp_iff_aux 25326001 7 4 1582875 (by norm_num) (by norm_num)]
      rintro (h | ⟨r, hr, h⟩)
      · exact absurd h (by reduce_mod_char <;> decide)
      · interval_cases r <;> exact absurd h (by reduce_mod_char <;> decide)
    · intro b hb1 hb2
      interval_cases b <;> rw [sp_iff_aux 25326001 _ 4 1582875 (by norm_num) (by norm_num)] <;>
        first
          | (left; reduce_mod_char; done)
          | (right; refine ⟨0, by norm_num, ?_⟩; reduce_mod_char; done)
          | (right; refine ⟨1, by norm_num, ?_⟩; reduce_mod_char; done)
  · refine ⟨3215031751, by decide, by norm_num, by norm_num, ?_, ?_⟩
    · rw [sp_iff_aux 3215031751 11 1 1607515875 (by norm_num) (by norm_num)]
      rintro (h | ⟨r, hr, h⟩)
      · exact absurd h (by reduce_mod_char <;> decide)
      · interval_cases r <;> exact absurd h (by reduce_mod_char <;> decide)
    · intro b hb1 hb2
      interval_cases b <;> rw [sp_iff_aux 3215031751 _ 1 1607515875 (by norm_num) (by norm_num)] <;>
        first
          | (left; reduce_mod_char; done)
          | (right; refine ⟨0, by norm_num, ?_⟩; reduce_mod_char; done)
          | (right; refine ⟨1, by norm_num, ?_⟩; reduce_mod_char; done)
