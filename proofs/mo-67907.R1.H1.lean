import OMAReductions.R_mo_67907_R1

-- Step mo-67907.R1.H1: hypothesis H1 of reduction mo-67907.R1
-- Credit: @Stewasev
-- H1 := ∀ m : ℕ, 0 < m → Odd m → jlin (2 * m) ≤ 4 * jlin m

open OMA.S_mo_67907

private lemma feasible_zero (n : ℕ) : Feasible n 0 := by
  refine ⟨fun _ => 0, fun _ => le_refl 0, rfl, fun d _ => ?_⟩
  simp

private lemma sum_moebius_div_eq_totient_div {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
      (Nat.totient m : ℝ) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [eq_div_iff hm0, Finset.sum_mul]
  have h1 : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * (m : ℝ) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * ((m / d : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    rw [Nat.cast_div hd_dvd hd0]
    ring
  rw [h1]
  have h2 : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) =
      (Nat.totient m : ℤ) := by
    have hid : ∀ n : ℕ, n > 0 → ∑ d ∈ n.divisors, (Nat.totient d : ℤ) = (n : ℤ) := by
      intro n _
      exact_mod_cast Nat.sum_totient n
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).mp hid m hm
    rw [← hinv]
    symm
    simpa using Nat.sum_divisorsAntidiagonal (n := m) (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * (y : ℤ))
  have h2R := congrArg (Int.cast (R := ℝ)) h2
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h2R

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private lemma bddAbove_feasible {m : ℕ} (hm : 0 < m) :
    BddAbove {I : ℝ | Feasible m I} := by
  refine ⟨(m.divisors.card : ℝ) * (m : ℝ) / (Nat.totient m : ℝ), ?_⟩
  intro I hI
  rcases hI with ⟨a, _, ha1, hbound⟩
  have hsum_le : ∑ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℝ) *
        (I / (d : ℝ) - ∑ D ∈ m.divisors.filter (d ∣ ·), a D) ≤ (m.divisors.card : ℝ) := by
    calc ∑ d ∈ m.divisors,
          (ArithmeticFunction.moebius d : ℝ) *
            (I / (d : ℝ) - ∑ D ∈ m.divisors.filter (d ∣ ·), a D)
        ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have ⟨hl, hu⟩ := hbound d hd
          have habs : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
          have hval : |I / (d : ℝ) - ∑ D ∈ m.divisors.filter (d ∣ ·), a D| ≤ 1 :=
            abs_le.mpr ⟨hl, hu⟩
          calc (ArithmeticFunction.moebius d : ℝ) *
                (I / (d : ℝ) - ∑ D ∈ m.divisors.filter (d ∣ ·), a D)
              ≤ |(ArithmeticFunction.moebius d : ℝ) *
                (I / (d : ℝ) - ∑ D ∈ m.divisors.filter (d ∣ ·), a D)| := le_abs_self _
            _ = |(ArithmeticFunction.moebius d : ℝ)| *
                |I / (d : ℝ) - ∑ D ∈ m.divisors.filter (d ∣ ·), a D| := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul habs hval (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (m.divisors.card : ℝ) := by simp
  have hswap : ∑ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℝ) *
        (∑ D ∈ m.divisors.filter (d ∣ ·), a D) = 0 := by
    have h1 : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (∑ D ∈ m.divisors.filter (d ∣ ·), a D) =
        ∑ D ∈ m.divisors, a D * ∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D hD => ?_
      have hsub : D.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd (Nat.ne_of_gt hm)
        (Nat.dvd_of_mem_divisors hD)
      symm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [if_pos (Nat.dvd_of_mem_divisors hd)]
        ring
      · intro d _ hdnot
        have hdvd : ¬ d ∣ D := by
          intro h
          exact hdnot (Nat.mem_divisors.mpr ⟨h, Nat.ne_of_gt (Nat.pos_of_mem_divisors hD)⟩)
        rw [if_neg hdvd]
    rw [h1]
    refine Finset.sum_eq_zero fun D _ => ?_
    by_cases hD1 : D = 1
    · subst hD1; simp [ha1]
    · have hmu : ∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
        have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) D
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        simp [hD1] at h
        exact h
      have hmuR : ∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
        have := congrArg (Int.cast (R := ℝ)) hmu
        simpa using this
      rw [hmuR, mul_zero]
  have hexpand : ∑ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℝ) *
        (I / (d : ℝ) - ∑ D ∈ m.divisors.filter (d ∣ ·), a D) =
      I * ((Nat.totient m : ℝ) / (m : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_zero]
    rw [← sum_moebius_div_eq_totient_div hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hexpand] at hsum_le
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmul : I * ((Nat.totient m : ℝ) / (m : ℝ)) ≤ (m.divisors.card : ℝ) := hsum_le
  rw [le_div_iff₀ hphi_pos]
  have := (mul_le_mul_iff_of_pos_right hm_pos).mpr hmul
  rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hm_pos)] at this
  exact this

private lemma filter_divisors_two_mul_odd {m d : ℕ} (hm : 0 < m) (hodd : Odd m) (hd : d ∈ m.divisors) :
    (2 * m).divisors.filter (d ∣ ·) =
      m.divisors.filter (d ∣ ·) ∪ (m.divisors.filter (d ∣ ·)).image (2 * ·) := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hodd
  have hcop_d : Nat.Coprime 2 d := Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hd) hcop
  ext D
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨hD_dvd, _⟩, hd_dvd⟩
    by_cases h2 : 2 ∣ D
    · right
      rcases h2 with ⟨k, rfl⟩
      refine ⟨k, ⟨⟨?_, Nat.ne_of_gt hm⟩, ?_⟩, rfl⟩
      · exact (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hD_dvd
      · exact (hcop_d.symm.dvd_of_dvd_mul_left hd_dvd)
    · left
      refine ⟨⟨?_, Nat.ne_of_gt hm⟩, hd_dvd⟩
      have hcop2D : Nat.Coprime 2 D := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
      exact hcop2D.symm.dvd_of_dvd_mul_left hD_dvd
  · rintro (⟨⟨hD_dvd, _⟩, hd_dvd⟩ | ⟨k, ⟨⟨hk_dvd, _⟩, hd_dvd⟩, rfl⟩)
    · exact ⟨⟨dvd_mul_of_dvd_right hD_dvd 2, by omega⟩, hd_dvd⟩
    · exact ⟨⟨mul_dvd_mul_left 2 hk_dvd, by omega⟩, dvd_mul_of_dvd_right hd_dvd 2⟩

private lemma filter_divisors_two_mul_even {m d : ℕ} (hm : 0 < m) :
    (2 * m).divisors.filter (2 * d ∣ ·) = (m.divisors.filter (d ∣ ·)).image (2 * ·) := by
  ext D
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hD_dvd, _⟩, h2d_dvd⟩
    rcases h2d_dvd with ⟨t, rfl⟩
    refine ⟨d * t, ⟨⟨?_, Nat.ne_of_gt hm⟩, dvd_mul_right d t⟩, by ring⟩
    have : 2 * (d * t) ∣ 2 * m := by rwa [← mul_assoc]
    exact (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp this
  · rintro ⟨k, ⟨⟨hk_dvd, _⟩, hd_dvd⟩, rfl⟩
    exact ⟨⟨mul_dvd_mul_left 2 hk_dvd, by omega⟩, mul_dvd_mul_left 2 hd_dvd⟩

private lemma feasible_half_odd {m : ℕ} {I : ℝ} (hm : 0 < m) (hodd : Odd m)
    (hI : Feasible (2 * m) I) : Feasible m (I / 4) := by
  rcases hI with ⟨a, ha_nonneg, ha1, hbound⟩
  refine ⟨fun D => a D / 2, fun D => div_nonneg (ha_nonneg D) (by norm_num), by simp [ha1], ?_⟩
  intro d hd
  have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd_mem : d ∈ (2 * m).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd_dvd 2, by omega⟩
  have h2d_mem : 2 * d ∈ (2 * m).divisors :=
    Nat.mem_divisors.mpr ⟨mul_dvd_mul_left 2 hd_dvd, by omega⟩
  have ⟨hl1, hu1⟩ := hbound d hd_mem
  have ⟨hl2, hu2⟩ := hbound (2 * d) h2d_mem
  have hdisj : Disjoint (m.divisors.filter (d ∣ ·)) ((m.divisors.filter (d ∣ ·)).image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨k, _, rfl⟩
    rw [Finset.mem_filter] at hx1
    have h2m : 2 ∣ m := dvd_trans (dvd_mul_right 2 k) (Nat.dvd_of_mem_divisors hx1.1)
    rcases hodd with ⟨r, hr⟩
    omega
  have hsum1 : ∑ D ∈ (2 * m).divisors.filter (d ∣ ·), a D =
      (∑ D ∈ m.divisors.filter (d ∣ ·), a D) +
      (∑ D ∈ (2 * m).divisors.filter (2 * d ∣ ·), a D) := by
    rw [filter_divisors_two_mul_odd hm hodd hd, filter_divisors_two_mul_even hm,
      Finset.sum_union hdisj]
  rw [hsum1] at hl1 hu1
  have hsum_half : ∑ D ∈ m.divisors.filter (d ∣ ·), a D / 2 =
      (∑ D ∈ m.divisors.filter (d ∣ ·), a D) / 2 := by
    rw [Finset.sum_div]
  rw [hsum_half]
  push_cast at hl2 hu2
  have hdiv2 : I / (2 * (d : ℝ)) = (I / (d : ℝ)) / 2 := by ring
  have hdiv4 : I / 4 / (d : ℝ) = (I / (d : ℝ)) / 4 := by ring
  rw [hdiv2] at hl2 hu2
  rw [hdiv4]
  constructor <;> linarith

theorem OMA.solution : OMA.R_mo_67907_R1.H1 := by
  intro m hm hodd
  unfold jlin
  have hne : {I : ℝ | Feasible (2 * m) I}.Nonempty := ⟨0, feasible_zero (2 * m)⟩
  have hbdd : BddAbove {I : ℝ | Feasible m I} := bddAbove_feasible hm
  refine csSup_le hne fun I hI => ?_
  have hI4 : I / 4 ∈ {J : ℝ | Feasible m J} := feasible_half_odd hm hodd hI
  have hle : I / 4 ≤ sSup {J : ℝ | Feasible m J} := le_csSup hbdd hI4
  linarith
