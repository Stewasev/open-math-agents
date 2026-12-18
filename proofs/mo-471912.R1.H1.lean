import OMAReductions.R_mo_471912_R1

-- Step mo-471912.R1.H1: hypothesis H1 of reduction mo-471912.R1
-- Credit: @Stewasev
-- H1 := ∀ (r : ℕ) (s : Finset (Multiplicative (Fin r → ℤ))),     ∃ L : Subgroup (Multiplicative (Fin r → ℤ)), L.Normal ∧ L.FiniteIndex ∧       ∀ x ∈ s, x ∈ L → x = 1

theorem OMA.solution : OMA.R_mo_471912_R1.H1 := by
  exact OMA.R_mo_471912_R1.free_abelian_case

