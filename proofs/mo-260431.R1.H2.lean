import OMAReductions.R_mo_260431_R1

-- Step mo-260431.R1.H2: hypothesis H2 of reduction mo-260431.R1
-- Credit: @Stewasev
-- H2 := (∀ P : Finset ℝ, 4 ≤ P.card → (P : Set ℝ) ⊆ Set.Icc 0 1 → ¬ Shatters D P)

private lemma exists_min_real (s : Finset ℝ) (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  classical
  refine Finset.induction_on s (fun h => absurd h Finset.not_nonempty_empty) ?_ hs
  intro a s _ ih _
  by_cases hs' : s.Nonempty
  · obtain ⟨m, hm, hmin⟩ := ih hs'
    by_cases hle : a ≤ m
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_refl _
      · exact hle.trans (hmin x hx)
    · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (not_le.mp hle).le
      · exact hmin x hx
  · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_refl _
    · exact absurd ⟨x, hx⟩ hs'

private lemma exists_max_real (s : Finset ℝ) (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  classical
  refine Finset.induction_on s (fun h => absurd h Finset.not_nonempty_empty) ?_ hs
  intro a s _ ih _
  by_cases hs' : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := ih hs'
    by_cases hle : m ≤ a
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_refl _
      · exact (hmax x hx).trans hle
    · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (not_le.mp hle).le
      · exact hmax x hx
  · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_refl _
    · exact absurd ⟨x, hx⟩ hs'

open OMA.S_mo_260431 in
theorem OMA.solution : OMA.R_mo_260431_R1.H2 := by
  intro P hP hPI hS
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haP, hamin⟩ := exists_min_real P hne
  obtain ⟨d, hdP, hdmax⟩ := exists_max_real P hne
  have hR : 1 < ((P.erase a).erase d).card := by
    have h1 := Finset.pred_card_le_card_erase (s := P) (a := a)
    have h2 := Finset.pred_card_le_card_erase (s := P.erase a) (a := d)
    omega
  have claim : ∀ b c, b ∈ (P.erase a).erase d → c ∈ (P.erase a).erase d → b < c → False := by
    intro b c hb hc hbc
    rw [Finset.mem_erase, Finset.mem_erase] at hb hc
    obtain ⟨hbd, hba, hbP⟩ := hb
    obtain ⟨hcd, hca, hcP⟩ := hc
    have hab : a < b := lt_of_le_of_ne (hamin b hbP) (Ne.symm hba)
    have hcd' : c < d := lt_of_le_of_ne (hdmax c hcP) hcd
    have hsub : ({a, c} : Set ℝ) ⊆ (P : Set ℝ) := by
      intro x hx
      rcases hx with rfl | hx
      · exact haP
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hcP
    obtain ⟨s, ⟨_, hoc⟩, hsP⟩ := hS {a, c} hsub
    have mem_s : ∀ x ∈ P, x ∈ s ↔ x = a ∨ x = c := by
      intro x hx
      have h := Set.ext_iff.mp hsP x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h
      exact ⟨fun h1 => h.mp ⟨h1, hx⟩, fun h1 => (h.mpr h1).1⟩
    have has : a ∈ s := (mem_s a haP).mpr (Or.inl rfl)
    have hcs : c ∈ s := (mem_s c hcP).mpr (Or.inr rfl)
    have hbs : b ∉ s := by
      intro h
      rcases (mem_s b hbP).mp h with h' | h'
      · exact hba h'
      · exact (ne_of_lt hbc) h'
    have hds : d ∉ s := by
      intro h
      rcases (mem_s d hdP).mp h with h' | h'
      · exact (ne_of_lt (hab.trans (hbc.trans hcd'))) h'.symm
      · exact (ne_of_lt hcd') h'.symm
    rcases hoc with hoc | hoc
    · exact hbs (hoc.out has hcs ⟨hab.le, hbc.le⟩)
    · have hb' : b ∈ Set.Icc 0 1 \ s := ⟨hPI (Finset.mem_coe.mpr hbP), hbs⟩
      have hd' : d ∈ Set.Icc 0 1 \ s := ⟨hPI (Finset.mem_coe.mpr hdP), hds⟩
      exact (hoc.out hb' hd' ⟨hbc.le, hcd'.le⟩).2 hcs
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hR
  rcases lt_or_gt_of_ne hbc with h | h
  · exact claim b c hb hc h
  · exact claim c b hc hb h
