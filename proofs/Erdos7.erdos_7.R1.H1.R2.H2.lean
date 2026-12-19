import OMAReductions.R_Erdos7_erdos_7_R1_H1_R2

-- Step Erdos7.erdos_7.R1.H1.R2.H2: hypothesis H2 of reduction Erdos7.erdos_7.R1.H1.R2
-- Credit: @Stewasev

private lemma dvd_sub_mod_iff {K d x : ℕ} {r : ℤ} (hd : d ∣ K) :
    ((d : ℤ) ∣ (x : ℤ) - r) ↔ ((d : ℤ) ∣ ((x % K : ℕ) : ℤ) - r) := by
  have h1 : (K : ℤ) ∣ (x : ℤ) - ((x % K : ℕ) : ℤ) := by
    refine ⟨(x / K : ℕ), ?_⟩
    have hdiv := Nat.div_add_mod x K
    omega
  have h2 : (d : ℤ) ∣ (x : ℤ) - ((x % K : ℕ) : ℤ) :=
    (Int.ofNat_dvd.mpr hd).trans h1
  constructor
  · intro h
    have hsub := dvd_sub h h2
    have heq : (x : ℤ) - r - ((x : ℤ) - ((x % K : ℕ) : ℤ)) = ((x % K : ℕ) : ℤ) - r := by ring
    rwa [heq] at hsub
  · intro h
    have hadd := dvd_add h2 h
    have heq : (x : ℤ) - ((x % K : ℕ) : ℤ) + (((x % K : ℕ) : ℤ) - r) = (x : ℤ) - r := by ring
    rwa [heq] at hadd

private lemma dvd_sub_of_mod_eq {K x y : ℕ} (h : x % K = y % K) :
    (K : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  refine ⟨(x / K : ℕ) - (y / K : ℕ), ?_⟩
  have hx : (K : ℤ) * (x / K : ℕ) + (x % K : ℕ) = x := by exact_mod_cast Nat.div_add_mod x K
  have hy : (K : ℤ) * (y / K : ℕ) + (y % K : ℕ) = y := by exact_mod_cast Nat.div_add_mod y K
  have hxy : ((x % K : ℕ) : ℤ) = ((y % K : ℕ) : ℤ) := by exact_mod_cast h
  linarith

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1_H1_R2.H2 := by
  intro M N a b hM hN hMN
  have hMpos : 0 < M := hM.pos
  have hNpos : 0 < N := hN.pos
  have hMNpos : 0 < M * N := Nat.mul_pos hMpos hNpos
  let c : ∀ d : (M * N).divisors.erase 1, Fin d.val := fun e =>
    let g := Nat.gcd e.val M
    have he_mem : e.val ∈ (M * N).divisors := (Finset.mem_erase.mp e.property).2
    have he_ne1 : e.val ≠ 1 := (Finset.mem_erase.mp e.property).1
    have he_dvd : e.val ∣ M * N := (Nat.mem_divisors.mp he_mem).1
    have he_pos : 0 < e.val := Nat.pos_of_dvd_of_pos he_dvd hMNpos
    if hg : g ≠ 1 then
      have hg_mem : g ∈ M.divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨hg, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e.val M, hMpos.ne'⟩⟩
      ⟨(a ⟨g, hg_mem⟩).val,
        lt_of_lt_of_le (a ⟨g, hg_mem⟩).isLt (Nat.le_of_dvd he_pos (Nat.gcd_dvd_left e.val M))⟩
    else
      have hcop_eM : Nat.Coprime e.val M := by
        unfold Nat.Coprime
        push Not at hg
        exact hg
      have he_dvdN : e.val ∣ N := hcop_eM.dvd_of_dvd_mul_left he_dvd
      have he_memN : e.val ∈ N.divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨he_ne1, Nat.mem_divisors.mpr ⟨he_dvdN, hNpos.ne'⟩⟩
      b ⟨e.val, he_memN⟩
  refine ⟨c, ?_⟩
  change (Finset.univ.filter fun x : Fin (M * N) =>
      ∀ d ∈ (M * N).divisors.erase 1,
        ¬ (d : ℤ) ∣ (x.val : ℤ) - (if hd : d ∈ (M * N).divisors.erase 1 then ((c ⟨d, hd⟩).val : ℤ) else 0)).card =
    (Finset.univ.filter fun x : Fin M =>
      ∀ d ∈ M.divisors.erase 1,
        ¬ (d : ℤ) ∣ (x.val : ℤ) - (if hd : d ∈ M.divisors.erase 1 then ((a ⟨d, hd⟩).val : ℤ) else 0)).card *
    (Finset.univ.filter fun x : Fin N =>
      ∀ d ∈ N.divisors.erase 1,
        ¬ (d : ℤ) ∣ (x.val : ℤ) - (if hd : d ∈ N.divisors.erase 1 then ((b ⟨d, hd⟩).val : ℤ) else 0)).card
  let f : Fin (M * N) → Fin M × Fin N := fun x =>
    (⟨x.val % M, Nat.mod_lt _ hMpos⟩, ⟨x.val % N, Nat.mod_lt _ hNpos⟩)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hxM : x.val % M = y.val % M := congrArg (fun p => p.1.val) hxy
    have hxN : x.val % N = y.val % N := congrArg (fun p => p.2.val) hxy
    have hM_dvd : (M : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := dvd_sub_of_mod_eq hxM
    have hN_dvd : (N : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := dvd_sub_of_mod_eq hxN
    have hMN_dvd : ((M * N : ℕ) : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
      rw [Nat.cast_mul]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hMN)).mul_dvd hM_dvd hN_dvd
    obtain ⟨k, hk⟩ := hMN_dvd
    have hxlt : (x.val : ℤ) < (M * N : ℕ) := by exact_mod_cast x.isLt
    have hylt : (y.val : ℤ) < (M * N : ℕ) := by exact_mod_cast y.isLt
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have hval : x.val = y.val := by omega
    exact Fin.ext hval
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp [Fintype.card_fin, Fintype.card_prod]⟩
  let e : Fin (M * N) ≃ Fin M × Fin N := Equiv.ofBijective f hf_bij
  let S := Finset.univ.filter fun x : Fin (M * N) =>
    ∀ d ∈ (M * N).divisors.erase 1,
      ¬ (d : ℤ) ∣ (x.val : ℤ) - (if hd : d ∈ (M * N).divisors.erase 1 then ((c ⟨d, hd⟩).val : ℤ) else 0)
  let A := Finset.univ.filter fun x : Fin M =>
    ∀ d ∈ M.divisors.erase 1,
      ¬ (d : ℤ) ∣ (x.val : ℤ) - (if hd : d ∈ M.divisors.erase 1 then ((a ⟨d, hd⟩).val : ℤ) else 0)
  let B := Finset.univ.filter fun x : Fin N =>
    ∀ d ∈ N.divisors.erase 1,
      ¬ (d : ℤ) ∣ (x.val : ℤ) - (if hd : d ∈ N.divisors.erase 1 then ((b ⟨d, hd⟩).val : ℤ) else 0)
  change S.card = A.card * B.card
  rw [← Finset.card_product]
  refine Finset.card_equiv e fun x => ?_
  simp only [S, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  change (∀ d ∈ (M * N).divisors.erase 1,
      ¬ (d : ℤ) ∣ (x.val : ℤ) - (if hd : d ∈ (M * N).divisors.erase 1 then ((c ⟨d, hd⟩).val : ℤ) else 0)) ↔
    (∀ d ∈ M.divisors.erase 1,
      ¬ (d : ℤ) ∣ ((x.val % M : ℕ) : ℤ) - (if hd : d ∈ M.divisors.erase 1 then ((a ⟨d, hd⟩).val : ℤ) else 0)) ∧
    (∀ d ∈ N.divisors.erase 1,
      ¬ (d : ℤ) ∣ ((x.val % N : ℕ) : ℤ) - (if hd : d ∈ N.divisors.erase 1 then ((b ⟨d, hd⟩).val : ℤ) else 0))
  constructor
  · intro hx
    constructor
    · intro d hd
      have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hd_dvdM : d ∣ M := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
      have hd_memMN : d ∈ (M * N).divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨hd_ne1, Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hd_dvdM N, hMNpos.ne'⟩⟩
      have hgcd : Nat.gcd d M = d := Nat.gcd_eq_left hd_dvdM
      have hcval : (c ⟨d, hd_memMN⟩).val = (a ⟨d, hd⟩).val := by
        simp only [c, dif_pos (by rw [hgcd]; exact hd_ne1 : Nat.gcd d M ≠ 1)]
        have hsub : (⟨Nat.gcd d M, Finset.mem_erase.mpr
            ⟨by rw [hgcd]; exact hd_ne1, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M, hMpos.ne'⟩⟩⟩ :
            ↥(M.divisors.erase 1)) = ⟨d, hd⟩ := Subtype.ext hgcd
        exact congrArg (fun u : ↥(M.divisors.erase 1) => (a u).val) hsub
      have hnot := hx d hd_memMN
      simp only [dif_pos hd_memMN, dif_pos hd, hcval] at hnot ⊢
      exact fun hdiv => hnot ((dvd_sub_mod_iff hd_dvdM).mpr hdiv)
    · intro d hd
      have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hd_dvdN : d ∣ N := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
      have hd_memMN : d ∈ (M * N).divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨hd_ne1, Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd_dvdN M, hMNpos.ne'⟩⟩
      have hgcd : Nat.gcd d M = 1 := (hMN.symm.coprime_dvd_left hd_dvdN).gcd_eq_one
      have hcval : (c ⟨d, hd_memMN⟩).val = (b ⟨d, hd⟩).val := by
        simp only [c, hgcd, ne_eq, not_true_eq_false, ↓reduceDIte]
      have hnot := hx d hd_memMN
      simp only [dif_pos hd_memMN, dif_pos hd, hcval] at hnot ⊢
      exact fun hdiv => hnot ((dvd_sub_mod_iff hd_dvdN).mpr hdiv)
  · rintro ⟨hxM, hxN⟩ d hd
    simp only [dif_pos hd]
    have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
    have hd_dvdMN : d ∣ M * N := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    by_cases hg : Nat.gcd d M ≠ 1
    · have hg_mem : Nat.gcd d M ∈ M.divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨hg, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M, hMpos.ne'⟩⟩
      have hcval : (c ⟨d, hd⟩).val = (a ⟨Nat.gcd d M, hg_mem⟩).val := by
        simp only [c, dif_pos hg]
      rw [hcval]
      intro hdiv
      have hg_dvd_d : (Nat.gcd d M : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d M)
      have hg_div : (Nat.gcd d M : ℤ) ∣ (x.val : ℤ) - ((a ⟨Nat.gcd d M, hg_mem⟩).val : ℤ) :=
        hg_dvd_d.trans hdiv
      have hnot := hxM (Nat.gcd d M) hg_mem
      simp only [dif_pos hg_mem] at hnot
      exact hnot ((dvd_sub_mod_iff (Nat.gcd_dvd_right d M)).mp hg_div)
    · have hgcd1 : Nat.gcd d M = 1 := not_ne_iff.mp hg
      have hd_dvdN : d ∣ N := (Nat.coprime_iff_gcd_eq_one.mpr hgcd1).dvd_of_dvd_mul_left hd_dvdMN
      have hd_memN : d ∈ N.divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨hd_ne1, Nat.mem_divisors.mpr ⟨hd_dvdN, hNpos.ne'⟩⟩
      have hcval : (c ⟨d, hd⟩).val = (b ⟨d, hd_memN⟩).val := by
        simp only [c, dif_neg hg]
      rw [hcval]
      intro hdiv
      have hnot := hxN d hd_memN
      simp only [dif_pos hd_memN] at hnot
      exact hnot ((dvd_sub_mod_iff hd_dvdN).mp hdiv)
