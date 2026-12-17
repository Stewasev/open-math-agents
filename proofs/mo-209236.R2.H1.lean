import OMAReductions.R_mo_209236_R2

-- Step mo-209236.R2.H1: hypothesis H1 of reduction mo-209236.R2
-- Credit: @Stewasev
-- H1 := IsLeast (Set.range hex) (-(Real.sqrt 3) / 2) ∧     ∀ N : ℕ, 3 ≤ N → ∀ a θ φ : Fin N → ℝ,       Function.Injective θ → (∀ i, θ i ∈ Set.Ico 0 Real.pi) →       (Finset.univ.filter (fun i => a i ≠ 0)).card ≤ 2 →       IsLeast (Set.range (wave a θ φ)) (-(∑ i, |a i|))

theorem OMA.solution : OMA.R_mo_209236_R2.H1 := by
  exact OMA.R_mo_209236_R2.h1_proved

