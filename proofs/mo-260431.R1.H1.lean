import OMAReductions.R_mo_260431_R1

-- Step mo-260431.R1.H1: hypothesis H1 of reduction mo-260431.R1
-- Credit: @Stewasev
-- H1 := (∃ P : Finset ℝ, P.card = 3 ∧ (P : Set ℝ) ⊆ Set.Icc 0 1 ∧ Shatters D P)

open OMA.S_mo_260431 in
theorem OMA.solution : OMA.R_mo_260431_R1.H1 := by
  have sub_oc : ∀ s : Set ℝ, s.Subsingleton → s.OrdConnected := by
    intro s hs
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hxy : x = y := hs hx hy
    subst hxy
    have : z = x := le_antisymm hz.2 hz.1
    rw [this]
    exact hx
  have h0 : (0:ℝ) < 1 / 2 := half_pos one_pos
  have h1 : (1:ℝ) / 2 < 1 := half_lt_self one_pos
  have hPI : ((({0, 1/2, 1} : Finset ℝ)) : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨le_refl _, zero_le_one⟩
    · exact ⟨h0.le, h1.le⟩
    · exact ⟨zero_le_one, le_refl _⟩
  refine ⟨{0, 1/2, 1}, ?_, hPI, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact h1.ne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h0.ne, zero_ne_one⟩
  · set P : Set ℝ := (({0, 1/2, 1} : Finset ℝ) : Set ℝ) with hPdef
    intro (Q : Set ℝ) (hQ : Q ⊆ P)
    have mem : ∀ x ∈ P, x = 0 ∨ x = 1/2 ∨ x = 1 := by
      intro x hx
      simp only [hPdef, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      exact hx
    have key : Q.Subsingleton ∨ (P \ Q).Subsingleton := by
      by_cases a0 : (0:ℝ) ∈ Q <;> by_cases a1 : (1/2:ℝ) ∈ Q <;> by_cases a2 : (1:ℝ) ∈ Q <;>
      first
        | (left
           intro x hx y hy
           rcases mem x (hQ hx) with rfl | rfl | rfl <;>
             rcases mem y (hQ hy) with rfl | rfl | rfl <;> first | rfl | contradiction)
        | (right
           intro x hx y hy
           rcases mem x hx.1 with rfl | rfl | rfl <;>
             rcases mem y hy.1 with rfl | rfl | rfl <;> first | rfl | exact absurd ‹_ ∈ Q› hx.2 | exact absurd ‹_ ∈ Q› hy.2)
    rcases key with h | h
    · exact ⟨Q, ⟨hQ.trans hPI, Or.inl (sub_oc Q h)⟩, Set.inter_eq_left.mpr hQ⟩
    · refine ⟨Set.Icc 0 1 \ (P \ Q), ⟨Set.diff_subset, Or.inr ?_⟩, ?_⟩
      · have hsub : P \ Q ⊆ Set.Icc 0 1 := fun x hx => hPI hx.1
        have : Set.Icc (0:ℝ) 1 \ (Set.Icc 0 1 \ (P \ Q)) = P \ Q := by
          ext x
          constructor
          · rintro ⟨hx1, hx2⟩
            by_contra hn
            exact hx2 ⟨hx1, hn⟩
          · intro hx
            exact ⟨hsub hx, fun h' => h'.2 hx⟩
        rw [this]
        exact sub_oc _ h
      · ext x
        constructor
        · rintro ⟨⟨_, hx1⟩, hx2⟩
          by_contra hq
          exact hx1 ⟨hx2, hq⟩
        · intro hx
          exact ⟨⟨hPI (hQ hx), fun h' => h'.2 hx⟩, hQ hx⟩
