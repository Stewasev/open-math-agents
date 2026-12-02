import OMAReductions.R_oeis_a004642_R2

-- Step oeis-a004642.R2.H1: hypothesis H1 of reduction oeis-a004642.R2
-- Credit: @Stewasev
-- H1 := ∀ n : ℕ, 15 < n → n ≤ 1457 → 0 ∈ Nat.digits 3 (2 ^ n)
-- The reduction file already discharges H1 by kernel evaluation (finite_part).

theorem OMA.solution : OMA.R_oeis_a004642_R2.H1 :=
  OMA.R_oeis_a004642_R2.finite_part
