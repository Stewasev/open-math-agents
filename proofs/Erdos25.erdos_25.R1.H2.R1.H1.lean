import OMAReductions.R_Erdos25_erdos_25_R1_H2_R1

-- Step Erdos25.erdos_25.R1.H2.R1.H1: hypothesis H1 of reduction Erdos25.erdos_25.R1.H2.R1
-- Credit: @Stewasev

open Finset Filter Topology
open scoped BigOperators Classical

private lemma harmonic_lower (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ ∑ q ∈ Finset.Icc 1 m, (q : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlog : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.log_div hm2.ne' hm1.ne']
      calc Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1))
          ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
        _ = ((m + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp; ring
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma harmonic_upper (m : ℕ) (hm : 1 ≤ m) :
    ∑ q ∈ Finset.Icc 1 m, (q : ℝ)⁻¹ ≤ 1 + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
      rw [Real.log_div hm0.ne' hm1.ne'] at h1
      have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp; ring
      linarith
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlog ⊢
    linarith

private lemma tendsto_const_div_log_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c / Real.log (n : ℝ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop hlog

private lemma residue_class_tendsto (M a : ℕ) (hM : 0 < M) (ha : a < M) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹) / Real.log (n : ℝ))
      atTop (nhds ((M : ℝ)⁻¹)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h_upper : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹) / Real.log (n : ℝ) ≤
        (M : ℝ)⁻¹ + (1 + (M : ℝ)⁻¹) / Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max 2 M)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnM : M ≤ n := le_trans (le_max_right _ _) hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hsplit : ∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹ =
        (∑ k ∈ (Finset.Iic n).filter (fun k => k < M ∧ k % M = a), (k : ℝ)⁻¹) +
        (∑ k ∈ (Finset.Iic n).filter (fun k => M ≤ k ∧ k % M = a), (k : ℝ)⁻¹) := by
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [mem_union, mem_filter]; constructor
        · intro ⟨hk1, hk2⟩; by_cases hlt : k < M
          · exact Or.inl ⟨hk1, hlt, hk2⟩
          · exact Or.inr ⟨hk1, Nat.le_of_not_lt hlt, hk2⟩
        · rintro (⟨hk1, _, hk2⟩ | ⟨hk1, _, hk2⟩) <;> exact ⟨hk1, hk2⟩
      · rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [mem_filter] at hk1 hk2; omega
    have hlow : ∑ k ∈ (Finset.Iic n).filter (fun k => k < M ∧ k % M = a), (k : ℝ)⁻¹ ≤ 1 := by
      have hsub : (Finset.Iic n).filter (fun k => k < M ∧ k % M = a) ⊆ {a} := by
        intro k hk; simp only [mem_filter, mem_singleton] at hk ⊢
        rw [← Nat.mod_eq_of_lt hk.2.1]; exact hk.2.2
      calc ∑ k ∈ (Finset.Iic n).filter (fun k => k < M ∧ k % M = a), (k : ℝ)⁻¹
          ≤ ∑ k ∈ ({a} : Finset ℕ), (k : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (a : ℝ)⁻¹ := by simp
        _ ≤ 1 := by
            rcases Nat.eq_zero_or_pos a with rfl | ha0
            · simp
            · exact inv_le_one_of_one_le₀ (by exact_mod_cast ha0)
    have hhigh : ∑ k ∈ (Finset.Iic n).filter (fun k => M ≤ k ∧ k % M = a), (k : ℝ)⁻¹ ≤
        (M : ℝ)⁻¹ * (1 + Real.log (n : ℝ)) := by
      have h1 := OMA.R_Erdos25_erdos_25_R1_H2_R1.delayed_class_mass M a n hM
      have hq1 : 1 ≤ n / M := Nat.div_pos hnM hM
      have h2 := harmonic_upper (n / M) hq1
      have h3 : Real.log ((n / M : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.div_le_self n M
      have h4 : ∑ q ∈ Finset.Icc 1 (n / M), (q : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by linarith
      calc ∑ k ∈ (Finset.Iic n).filter (fun k => M ≤ k ∧ k % M = a), (k : ℝ)⁻¹
          ≤ (M : ℝ)⁻¹ * ∑ q ∈ Finset.Icc 1 (n / M), (q : ℝ)⁻¹ := h1
        _ ≤ (M : ℝ)⁻¹ * (1 + Real.log (n : ℝ)) := by gcongr
    have hsum : ∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹ ≤
        (M : ℝ)⁻¹ * Real.log (n : ℝ) + (1 + (M : ℝ)⁻¹) := by
      linarith
    rw [div_le_iff₀ hlog_pos]
    calc ∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹
        ≤ (M : ℝ)⁻¹ * Real.log (n : ℝ) + (1 + (M : ℝ)⁻¹) := hsum
      _ = ((M : ℝ)⁻¹ + (1 + (M : ℝ)⁻¹) / Real.log (n : ℝ)) * Real.log (n : ℝ) := by
          field_simp [hlog_pos.ne']
  have h_lower : ∀ᶠ n : ℕ in atTop,
      (M : ℝ)⁻¹ - ((M : ℝ)⁻¹ * (Real.log (M : ℝ) + 1)) / Real.log (n : ℝ) ≤
        (∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹) / Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * M))] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn2M : 2 * M ≤ n := le_trans (le_max_right _ _) hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    let Q := n / M - 1
    have hQ : 1 ≤ Q := by
      have : 2 ≤ n / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
      omega
    let f : ℕ → ℕ := fun q => q * M + a
    have hf_inj : Set.InjOn f (Finset.Icc 1 Q) := by
      intro x _ y _ hxy
      dsimp [f] at hxy
      have : x * M = y * M := by omega
      exact Nat.eq_of_mul_eq_mul_right hM this
    have hf_sub : (Finset.Icc 1 Q).image f ⊆ (Finset.Iic n).filter (fun k => k % M = a) := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_Icc] at hq
      simp only [mem_filter, mem_Iic, f]
      refine ⟨?_, ?_⟩
      · have hq1 : q + 1 ≤ n / M := by omega
        have hmul : (q + 1) * M ≤ n := (Nat.le_div_iff_mul_le hM).mp hq1
        nlinarith
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
    have hbound : (M : ℝ)⁻¹ * (Real.log (n : ℝ) - Real.log (M : ℝ) - 1) ≤
        ∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹ := by
      have h1 : ∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ℝ)⁻¹ * (M : ℝ)⁻¹ ≤
          ∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹ := by
        calc ∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ℝ)⁻¹ * (M : ℝ)⁻¹
            ≤ ∑ q ∈ Finset.Icc 1 Q, ((f q : ℕ) : ℝ)⁻¹ := by
              apply Finset.sum_le_sum; intro q hq
              rw [Finset.mem_Icc] at hq
              rw [← mul_inv_rev]
              have hfq_pos : (0 : ℝ) < ((f q : ℕ) : ℝ) := by
                have : 0 < f q := by dsimp [f]; nlinarith [hq.1]
                exact_mod_cast this
              apply inv_anti₀ hfq_pos
              have : f q ≤ (q + 1) * M := by dsimp [f]; nlinarith
              have : ((f q : ℕ) : ℝ) ≤ (M : ℝ) * ((q + 1 : ℕ) : ℝ) := by
                have hcast : ((M * (q + 1) : ℕ) : ℝ) = (M : ℝ) * ((q + 1 : ℕ) : ℝ) := by push_cast; ring
                rw [← hcast]; exact_mod_cast (by linarith : f q ≤ M * (q + 1))
              exact this
          _ = ∑ k ∈ (Finset.Icc 1 Q).image f, (k : ℝ)⁻¹ := by
              rw [Finset.sum_image hf_inj]
          _ ≤ ∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hf_sub (fun _ _ _ => by positivity)
      have hshift : ∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ℝ)⁻¹ =
          (∑ r ∈ Finset.Icc 1 (Q + 1), (r : ℝ)⁻¹) - 1 := by
        have hIcc : Finset.Icc 1 (Q + 1) = insert 1 (Finset.Icc 2 (Q + 1)) := by
          ext r; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hbij : ∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ℝ)⁻¹ =
            ∑ r ∈ Finset.Icc 2 (Q + 1), (r : ℝ)⁻¹ := by
          apply Finset.sum_bij (fun q _ => q + 1)
          · intro q hq; simp only [mem_Icc] at hq ⊢; omega
          · intro _ _ _ _ h; omega
          · intro r hr; simp only [mem_Icc] at hr; exact ⟨r - 1, by simp only [mem_Icc]; omega, by omega⟩
          · intro q _; rfl
        rw [hbij]; norm_num
      have hQ1 : Q + 1 = n / M := by
        have : 2 ≤ n / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
        omega
      have hlog_ge : Real.log (n : ℝ) - Real.log (M : ℝ) ≤ Real.log (((Q + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.log_div (by positivity) hMpos.ne']
        apply Real.log_le_log (div_pos (by positivity) hMpos)
        rw [div_le_iff₀ hMpos, hQ1]
        have hdiv : n < (n / M + 1) * M := by
          have := Nat.lt_div_mul_add hM (a := n)
          nlinarith
        have hcast : (((n / M + 1) * M : ℕ) : ℝ) = (((n / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
          push_cast; ring
        rw [← hcast]
        exact_mod_cast hdiv.le
      have hharm := harmonic_lower (Q + 1)
      have hfactor : ∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ℝ)⁻¹ * (M : ℝ)⁻¹ =
          (M : ℝ)⁻¹ * ∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Finset.sum_mul, mul_comm]
      rw [hfactor, hshift] at h1
      have h2 : (M : ℝ)⁻¹ * (Real.log (n : ℝ) - Real.log (M : ℝ) - 1) ≤
          (M : ℝ)⁻¹ * ((∑ r ∈ Finset.Icc 1 (Q + 1), (r : ℝ)⁻¹) - 1) := by
        gcongr; linarith
      linarith
    rw [le_div_iff₀ hlog_pos]
    calc ((M : ℝ)⁻¹ - ((M : ℝ)⁻¹ * (Real.log (M : ℝ) + 1)) / Real.log (n : ℝ)) * Real.log (n : ℝ)
        = (M : ℝ)⁻¹ * (Real.log (n : ℝ) - Real.log (M : ℝ) - 1) := by
          field_simp [hlog_pos.ne']; ring
      _ ≤ ∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹ := hbound
  have ht_upper : Tendsto (fun n : ℕ => (M : ℝ)⁻¹ + (1 + (M : ℝ)⁻¹) / Real.log (n : ℝ))
      atTop (nhds ((M : ℝ)⁻¹)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_log_nat (1 + (M : ℝ)⁻¹))
  have ht_lower : Tendsto (fun n : ℕ =>
      (M : ℝ)⁻¹ - ((M : ℝ)⁻¹ * (Real.log (M : ℝ) + 1)) / Real.log (n : ℝ))
      atTop (nhds ((M : ℝ)⁻¹)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_div_log_nat ((M : ℝ)⁻¹ * (Real.log (M : ℝ) + 1)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lower ht_upper h_lower h_upper

theorem OMA.solution : OMA.R_Erdos25_erdos_25_R1_H2_R1.H1 := by
  intro I d r hd _ _
  let P : ℕ → Prop := fun k => ∀ i ∈ I, k < d i ∨ k % d i ≠ r i
  let Q : ℕ → Prop := fun k => ∀ i ∈ I, k % d i ≠ r i
  let M : ℕ := ∏ i ∈ I, d i
  have hM : 0 < M := Finset.prod_pos (fun i _ => hd i)
  have hQ_mod : ∀ k : ℕ, Q k ↔ Q (k % M) := by
    intro k
    refine forall₂_congr fun i hi => ?_
    have hdvd : d i ∣ M := Finset.dvd_prod_of_mem d hi
    rw [Nat.mod_mod_of_dvd k hdvd]
  let R : Finset ℕ := (Finset.range M).filter Q
  have hQ_part : ∀ n : ℕ,
      ∑ k ∈ (Finset.Iic n).filter Q, (k : ℝ)⁻¹ =
        ∑ a ∈ R, ∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹ := by
    intro n
    have hdisj : (R : Set ℕ).PairwiseDisjoint (fun a => (Finset.Iic n).filter (fun k => k % M = a)) := by
      intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]; intro k hka hkb
      simp only [mem_filter] at hka hkb
      exact hab (hka.2.symm.trans hkb.2)
    rw [← Finset.sum_biUnion hdisj]
    congr 1; ext k
    simp only [mem_filter, mem_biUnion, R, mem_range]
    constructor
    · intro ⟨hkn, hkQ⟩
      exact ⟨k % M, ⟨Nat.mod_lt k hM, (hQ_mod k).mp hkQ⟩, hkn, rfl⟩
    · rintro ⟨a, ⟨_, haQ⟩, hkn, hkm⟩
      exact ⟨hkn, (hQ_mod k).mpr (hkm ▸ haQ)⟩
  have hQ_tendsto : Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.Iic n).filter Q, (k : ℝ)⁻¹) / Real.log (n : ℝ))
      atTop (nhds (∑ _a ∈ R, (M : ℝ)⁻¹)) := by
    have hfun : (fun n : ℕ => (∑ k ∈ (Finset.Iic n).filter Q, (k : ℝ)⁻¹) / Real.log (n : ℝ)) =
        (fun n : ℕ => ∑ a ∈ R,
          (∑ k ∈ (Finset.Iic n).filter (fun k => k % M = a), (k : ℝ)⁻¹) / Real.log (n : ℝ)) := by
      ext n; rw [hQ_part n, Finset.sum_div]
    rw [hfun]
    apply tendsto_finsetSum
    intro a ha
    have ha_lt : a < M := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    exact residue_class_tendsto M a hM ha_lt
  let K₀ : ℕ := I.sup d
  let C : ℝ := ∑ k ∈ Finset.range K₀, (k : ℝ)⁻¹
  have hdiff_tendsto : Tendsto (fun n : ℕ =>
      ((∑ k ∈ (Finset.Iic n).filter P, (k : ℝ)⁻¹) -
        (∑ k ∈ (Finset.Iic n).filter Q, (k : ℝ)⁻¹)) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have h0 : ∀ᶠ n : ℕ in atTop,
        0 ≤ ((∑ k ∈ (Finset.Iic n).filter P, (k : ℝ)⁻¹) -
          (∑ k ∈ (Finset.Iic n).filter Q, (k : ℝ)⁻¹)) / Real.log (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      apply div_nonneg _ hlog_pos.le
      rw [sub_nonneg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; simp only [mem_filter] at hk ⊢
        exact ⟨hk.1, fun i hi => Or.inr (hk.2 i hi)⟩
      · intro _ _ _; positivity
    have hC : ∀ᶠ n : ℕ in atTop,
        ((∑ k ∈ (Finset.Iic n).filter P, (k : ℝ)⁻¹) -
          (∑ k ∈ (Finset.Iic n).filter Q, (k : ℝ)⁻¹)) / Real.log (n : ℝ) ≤
          C / Real.log (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      apply div_le_div_of_nonneg_right _ hlog_pos.le
      have hsub : (Finset.Iic n).filter Q ⊆ (Finset.Iic n).filter P := by
        intro k hk; simp only [mem_filter] at hk ⊢
        exact ⟨hk.1, fun i hi => Or.inr (hk.2 i hi)⟩
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      have hsdiff_sub : (Finset.Iic n).filter P \ (Finset.Iic n).filter Q ⊆ Finset.range K₀ := by
        intro k hk
        rw [Finset.mem_sdiff] at hk
        simp only [mem_filter, not_and] at hk
        have hnotQ : ¬ Q k := hk.2 hk.1.1
        simp only [Q, not_forall, not_not] at hnotQ
        obtain ⟨i, hi, hmod⟩ := hnotQ
        have hlt : k < d i := (hk.1.2 i hi).resolve_right (by simpa using hmod)
        exact Finset.mem_range.mpr (lt_of_lt_of_le hlt (Finset.le_sup (f := d) hi))
      exact Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun _ _ _ => by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_log_nat C) h0 hC
  have hP_tendsto : Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.Iic n).filter P, (k : ℝ)⁻¹) / Real.log (n : ℝ))
      atTop (nhds (∑ _a ∈ R, (M : ℝ)⁻¹)) := by
    have hadd := hQ_tendsto.add hdiff_tendsto
    rw [add_zero] at hadd
    refine hadd.congr fun n => ?_
    ring
  exact hP_tendsto.cauchySeq
