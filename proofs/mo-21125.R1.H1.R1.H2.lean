import OMAReductions.R_mo_21125_R1_H1_R1

-- Step mo-21125.R1.H1.R1.H2: hypothesis H2 of reduction mo-21125.R1.H1.R1
-- Credit: @Stewasev
-- Reuses the Hurwitz zeta / cotangent identity from proofs/mo-202158.lean.

namespace OMA.P_mo_21125_R1_H1_R1_H2

open Complex Filter Set Finset
open scoped Topology BigOperators

private lemma rpow_pair_bound {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Icc (1 : ℝ) 2) (n : ℕ) (hn : n ≠ 0) :
    ‖((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s)‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  let f : ℝ → ℝ := fun x => x ^ (-s)
  let f' : ℝ → ℝ := fun x => (-s) * x ^ ((-s) - 1)
  have hd (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) : HasDerivAt f (f' x) x := by
    simpa [f, f', mul_comm] using
      Real.hasDerivAt_rpow_const (p := -s) (Or.inl (by linarith [hx.1] : x ≠ 0))
  have hb (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) :
      ‖f' x‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    dsimp [f']
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith [hs.1]),
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)]
    apply mul_le_mul hs.2 _ (Real.rpow_nonneg (by linarith [hx.1]) _) (by norm_num)
    calc
      x ^ (-s - 1) ≤ x ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (hn'.trans hx.1) (by linarith [hs.1])
      _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by norm_num)
  have hx : (n : ℝ) + a ∈ Icc (n : ℝ) (n + 1) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hy : (n : ℝ) + 1 - a ∈ Icc (n : ℝ) (n + 1) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) :
      ‖deriv f x‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    rw [(hd x hx).deriv]
    exact hb x hx
  refine ((convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hb' hy hx).trans ?_
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ha.1, ha.2]

private lemma hurwitz_odd_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1 =
      (Real.pi : ℂ) * Complex.cot (Real.pi * (a : ℂ)) / 2 := by
  have hpos (n : ℕ) : 0 < (n : ℝ) + a := by have := ha.1; positivity
  have hpos' (n : ℕ) : 0 < (n : ℝ) + 1 - a := by linarith [ha.2, Nat.cast_nonneg (α := ℝ) n]
  let F (s : ℝ) (n : ℕ) : ℂ :=
    (((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s) : ℝ)
  have hF (s : ℝ) (n : ℕ) :
      F s n = 1 / ((n : ℂ) + (a : ℂ)) ^ (s : ℂ) -
        1 / ((n : ℂ) + 1 - (a : ℂ)) ^ (s : ℂ) := by
    simp only [F, Complex.ofReal_sub, Complex.ofReal_cpow (hpos _).le,
      Complex.ofReal_cpow (hpos' _).le, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.cpow_neg, one_div]
  have hc (n : ℕ) : ContinuousAt (fun s => F s n) 1 := by
    apply Complex.continuous_ofReal.continuousAt.comp
    exact ((Real.continuous_const_rpow (hpos _).ne').comp continuous_neg).continuousAt.sub
      ((Real.continuous_const_rpow (hpos' _).ne').comp continuous_neg).continuousAt
  let l := 𝓝[>] (1 : ℝ)
  have hs : ∀ᶠ s in l, s ∈ Ioc (1 : ℝ) 2 := Ioc_mem_nhdsGT (by norm_num)
  let bound (n : ℕ) : ℝ := if n = 0 then ‖F 1 0‖ + 1 else 2 * (n : ℝ) ^ (-2 : ℝ)
  have hsum : Summable bound := by
    apply (summable_nat_add_iff 1).mp
    simpa [bound] using
      (summable_nat_add_iff 1).mpr
        (((Real.summable_nat_rpow).mpr (by norm_num : (-2 : ℝ) < -1)).mul_left 2)
  have hb0 : ∀ᶠ s in l, ‖F s 0‖ < ‖F 1 0‖ + 1 :=
    ((hc 0).norm.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  have hb' (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) (n : ℕ) (hn : n ≠ 0) :
      ‖F s n‖ ≤ bound n := by
    rw [show ‖F s n‖ = _ from Complex.norm_real _]
    simpa only [bound, if_neg hn] using rpow_pair_bound ha hs n hn
  have hlim : Tendsto (fun s => ∑' n, F s n) l (𝓝 (∑' n, F 1 n)) := by
    apply tendsto_tsum_of_dominated_convergence hsum
      (fun n => (hc n).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hs, hb0] with s hs h0 n
    by_cases hn : n = 0
    · simpa [bound, hn] using h0.le
    · exact hb' s ⟨hs.1.le, hs.2⟩ n hn
  have hlim' : Tendsto (fun s : ℝ => 2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (s : ℂ))
      l (𝓝 (2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1)) := by
    have hh := (HurwitzZeta.differentiable_hurwitzZetaOdd (a : UnitAddCircle) 1).continuousAt
    exact tendsto_const_nhds.mul <| hh.tendsto.comp <|
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun s => ∑' n, F s n) =ᶠ[l]
      (fun s : ℝ => 2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (s : ℂ)) := by
    filter_upwards [hs] with s hs
    have hh := HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc ⟨ha.1.le, ha.2.le⟩
      (s := (s : ℂ)) (by simpa using hs.1)
    simpa only [hF, mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      (hh.mul_left (2 : ℂ)).tsum_eq
  have htotal := tendsto_nhds_unique (hlim.congr' heq) hlim'
  have hz : (a : ℂ) ∈ integerComplement := by
    intro h
    obtain ⟨k, hk⟩ := h
    have hka : (k : ℝ) = a := by exact_mod_cast hk
    have hk1 : (0 : ℤ) < k := by exact_mod_cast (hka ▸ ha.1)
    have hk2 : k < (1 : ℤ) := by exact_mod_cast (hka ▸ ha.2)
    omega
  have hsplit : (∑' n : ℕ, F 1 n) =
      1 / (a : ℂ) + ∑' n : ℕ, (1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1))) := by
    have hp : Summable fun n : ℕ => 1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1)) := by
      simpa only [cotTerm, one_div] using summable_cotTerm hz
    let g (n : ℕ) : ℂ := 1 / ((a : ℂ) + n)
    have hg : Tendsto g atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp ht.inv_tendsto_atTop
      simpa [g, Function.comp_def, one_div] using hh
    have hF' (n : ℕ) : F 1 n =
        (1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1))) + (g n - g (n + 1)) := by
      rw [hF, Complex.ofReal_one, Complex.cpow_one, Complex.cpow_one]
      have he : ((a : ℂ) - (n + 1)) = -((n : ℂ) + 1 - (a : ℂ)) := by ring
      simp only [g, Nat.cast_add, Nat.cast_one, he, div_neg]
      abel_nf
    have hFsum : Summable (F 1) := hsum.of_norm_bounded (by
      intro n
      by_cases hn : n = 0
      · subst n
        simp [bound]
      · exact hb' 1 (by norm_num) n hn)
    apply HasSum.tsum_eq
    apply (hFsum.hasSum_iff_tendsto_nat).mpr
    have hh := hp.hasSum.tendsto_sum_nat.add ((tendsto_const_nhds (x := g 0)).sub hg)
    convert hh using 1
    · ext n
      simp only [hF', Finset.sum_add_distrib]
      congr 1
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    · simp [g, add_comm]
  rw [hsplit, ← cot_series_rep' hz] at htotal
  linear_combination - htotal / 2

private noncomputable def cotRatio (z : ℂ) : ℂ := (z + 1) / (Complex.I * (1 - z))

private lemma sum_units_eq {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) : ∑ u : (ZMod N)ˣ, f u = ∑ x, f x := by
  classical
  calc
    _ = ∑ x ∈ (Finset.univ.filter IsUnit : Finset (ZMod N)), f x := by
      apply Finset.sum_bij (fun (u : (ZMod N)ˣ) _ => (u : ZMod N))
      · intro u _
        simp [u.isUnit]
      · intro u _ v _ hv
        exact Units.ext hv
      · intro x hx
        have hu := (Finset.mem_filter.mp hx).2
        exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
      · intros
        rfl
    _ = _ := by
      apply Finset.sum_filter_of_ne
      intro x _ hx
      exact not_not.mp (not_imp_not.mpr (hf x) hx)

private lemma odd_ratio_sum_std_ne_zero {N : ℕ} [NeZero N] (hN : 1 < N)
    (ψ : DirichletCharacter ℂ N) (hψ : ψ.Odd) :
    (∑ u : (ZMod N)ˣ, ψ u * cotRatio (ZMod.stdAddChar (u : ZMod N))) ≠ 0 := by
  classical
  have hn : ψ ≠ 1 := by
    intro he
    have h : ψ (-1) = -1 := hψ
    rw [he, MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod N))] at h
    norm_num at h
  have hnonzero := ψ.LFunction_apply_one_ne_zero hn
  rw [DirichletCharacter.LFunction, ZMod.LFunction_def_odd hψ.to_fun] at hnonzero
  rw [sum_units_eq (fun x => ψ x * cotRatio (ZMod.stdAddChar x))
    (fun x hx => by rw [MulChar.map_nonunit _ hx, zero_mul])]
  intro h
  apply hnonzero
  have hs :
      (∑ j : ZMod N, ψ j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) 1) =
        ((Real.pi : ℂ) / 2) * ∑ j : ZMod N, ψ j * cotRatio (ZMod.stdAddChar j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hu : IsUnit j
    · have hj : j ≠ 0 := by
        have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
        exact hu.ne_zero
      have hval : 0 < j.val := Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hj)
      have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hx : (j.val : ℝ) / N ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast hval) hN',
        (div_lt_one hN').mpr (by exact_mod_cast ZMod.val_lt j)⟩
      rw [ZMod.toAddCircle_apply, hurwitz_odd_one hx, Complex.cot_pi_eq_exp_ratio,
        ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      push_cast
      unfold cotRatio
      ring_nf
    · rw [MulChar.map_nonunit _ hu, zero_mul, zero_mul, mul_zero]
  simp [hs, h]

private lemma cotRatio_fold {p : ℕ} (hodd : Odd p) {z : ℂ}
    (hzp : z ^ p = 1) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    cotRatio z - 2 * cotRatio (z ^ 2) =
      Complex.I * (2 * (∑ a ∈ Finset.range (p / 2 + 1), z ^ (2 * a)) - 1) := by
  have hz2 : z ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hz1 rfl
    · exact hzm1 rfl
  have hgeom : ∑ a ∈ Finset.range (p / 2 + 1), z ^ (2 * a) = (1 - z) / (1 - z ^ 2) := by
    have hpow : ∀ a, z ^ (2 * a) = (z ^ 2) ^ a := fun a => pow_mul z 2 a
    simp_rw [hpow, geom_sum_eq hz2]
    have hexp : 2 * (p / 2 + 1) = p + 1 := by rcases hodd with ⟨k, rfl⟩; omega
    rw [← pow_mul, hexp, pow_succ, hzp, one_mul]
    have hne1 : z ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz2
    have hne2 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2.symm
    field_simp
    ring
  rw [hgeom]
  unfold cotRatio
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h2 : (1 : ℂ) - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2.symm
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma stdAddChar_pow_nat {p : ℕ} [NeZero p] (u : ZMod p) (n : ℕ) :
    (ZMod.stdAddChar u : ℂ) ^ n = ZMod.stdAddChar ((n : ZMod p) * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, AddChar.map_add_eq_mul]

private lemma sum_units_char_eq_zero {p : ℕ} [NeZero p] (ψ : DirichletCharacter ℂ p) (hψ : ψ ≠ 1) :
    ∑ u : (ZMod p)ˣ, ψ u = 0 := by
  rw [sum_units_eq (fun x => ψ x) (fun x hx => MulChar.map_nonunit _ hx)]
  exact MulChar.sum_eq_zero_of_ne_one hψ

theorem main : OMA.R_mo_21125_R1_H1_R1.H2 := by
  classical
  intro p hp χ hodd hχodd _hprim
  have hp_prime : p.Prime := hp.out
  have hp_gt1 : 1 < p := hp_prime.one_lt
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  -- Let ψ = χ⁻¹; it is also an odd Dirichlet character mod p.
  let ψ : DirichletCharacter ℂ p := χ⁻¹
  have hψ_odd : ψ.Odd := by
    change ψ (-1) = -1
    change (χ⁻¹) (-1) = -1
    rw [MulChar.inv_apply', inv_neg, inv_one, hχodd]
  have hψ_ne1 : ψ ≠ 1 := by
    intro h
    have : ψ (-1) = -1 := hψ_odd
    rw [h, MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod p))] at this
    norm_num at this
  -- 2 is a unit in ZMod p since p is an odd prime.
  have h2cop : Nat.Coprime 2 p := (hp_prime.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    rcases hodd with ⟨k, hk⟩
    omega)).symm
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2 h2cop
  have hu2_val : (u2 : ZMod p) = 2 := by simp [u2]
  -- Nonvanishing of S = ∑ u, ψ u * cotRatio (stdAddChar u).
  let S : ℂ := ∑ u : (ZMod p)ˣ, ψ u * cotRatio (ZMod.stdAddChar (u : ZMod p))
  have hS : S ≠ 0 := odd_ratio_sum_std_ne_zero hp_gt1 ψ hψ_odd
  -- Nonvanishing of 1 - 2 * χ 2.
  have hnorm_chi2 : ‖χ (2 : ZMod p)‖ = 1 := by
    have hu : IsUnit (2 : ZMod p) := hu2_val ▸ u2.isUnit
    have hpow : (χ (2 : ZMod p)) ^ (Fintype.card (ZMod p)ˣ) = 1 := by
      rw [← map_pow, ← hu2_val, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hcard : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
    have hnp : ‖χ (2 : ZMod p)‖ ^ (Fintype.card (ZMod p)ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard.ne').mp hnp
  have hfactor : (1 : ℂ) - 2 * χ (2 : ZMod p) ≠ 0 := by
    intro h
    have h1 : (2 : ℂ) * χ (2 : ZMod p) = 1 := by linear_combination -h
    have h2 : ‖(2 : ℂ) * χ (2 : ZMod p)‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, hnorm_chi2, mul_one] at h2
    norm_num at h2
  -- Compute ∑ u, ψ u * cotRatio (stdAddChar u ^ 2) = χ 2 * S.
  have hshift2 :
      (∑ u : (ZMod p)ˣ, ψ u * cotRatio ((ZMod.stdAddChar (u : ZMod p) : ℂ) ^ 2)) =
        χ (2 : ZMod p) * S := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft u2) _ _ (fun u => ?_)
    have harg : (ZMod.stdAddChar (u : ZMod p) : ℂ) ^ 2 =
        ZMod.stdAddChar ((u2 * u : (ZMod p)ˣ) : ZMod p) := by
      rw [stdAddChar_pow_nat, Units.val_mul, hu2_val]
      norm_cast
    rw [harg]
    have hψu : ψ (u : ZMod p) = χ (2 : ZMod p) * ψ ((u2 * u : (ZMod p)ˣ) : ZMod p) := by
      rw [Units.val_mul, map_mul, ← mul_assoc, ← hu2_val]
      have hcancel : χ (u2 : ZMod p) * ψ (u2 : ZMod p) = 1 := by
        change χ (u2 : ZMod p) * (χ⁻¹) (u2 : ZMod p) = 1
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u2.isUnit]
      rw [hcancel, one_mul]
    rw [hψu, mul_assoc]
    rfl
  -- Apply cotRatio_fold to each unit u.
  have hfold_sum :
      (1 - 2 * χ (2 : ZMod p)) * S =
        Complex.I * (2 * (∑ u : (ZMod p)ˣ, ψ u *
          ∑ a ∈ Finset.range (p / 2 + 1), (ZMod.stdAddChar (u : ZMod p) : ℂ) ^ (2 * a))) := by
    have hlhs :
        (1 - 2 * χ (2 : ZMod p)) * S =
          ∑ u : (ZMod p)ˣ, ψ u *
            (cotRatio (ZMod.stdAddChar (u : ZMod p)) -
              2 * cotRatio ((ZMod.stdAddChar (u : ZMod p) : ℂ) ^ 2)) := by
      calc
        (1 - 2 * χ (2 : ZMod p)) * S = S - 2 * (χ (2 : ZMod p) * S) := by ring
        _ = (∑ u : (ZMod p)ˣ, ψ u * cotRatio (ZMod.stdAddChar (u : ZMod p))) -
              2 * (∑ u : (ZMod p)ˣ, ψ u * cotRatio ((ZMod.stdAddChar (u : ZMod p) : ℂ) ^ 2)) := by
          rw [hshift2]
        _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun u _ => by ring)
    rw [hlhs]
    have hterm : ∀ u : (ZMod p)ˣ,
        ψ u * (cotRatio (ZMod.stdAddChar (u : ZMod p)) -
          2 * cotRatio ((ZMod.stdAddChar (u : ZMod p) : ℂ) ^ 2)) =
        Complex.I * (2 * (ψ u * ∑ a ∈ Finset.range (p / 2 + 1),
          (ZMod.stdAddChar (u : ZMod p) : ℂ) ^ (2 * a))) - Complex.I * ψ u := by
      intro u
      let z : ℂ := ZMod.stdAddChar (u : ZMod p)
      have hzp : z ^ p = 1 := by
        change (ZMod.stdAddChar (u : ZMod p) : ℂ) ^ p = 1
        rw [stdAddChar_pow_nat, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
      have hz_prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) p :=
        Complex.isPrimitiveRoot_exp p (NeZero.ne p)
      have hz_eq : z = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ (u : ZMod p).val := by
        change (ZMod.stdAddChar (u : ZMod p) : ℂ) = _
        rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul]
        congr 1; ring
      have hu_ne0 : (u : ZMod p).val ≠ 0 := by
        intro h0
        have hu0 : (u : ZMod p) = 0 := (ZMod.val_eq_zero _).mp h0
        have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp_gt1.ne'
        exact u.ne_zero hu0
      have hu_lt : (u : ZMod p).val < p := ZMod.val_lt _
      have hz1 : z ≠ 1 := by
        rw [hz_eq]
        exact hz_prim.pow_ne_one_of_pos_of_lt hu_ne0 hu_lt
      have hzm1 : z ≠ -1 := by
        intro hm
        have h1 : (-1 : ℂ) ^ p = 1 := by rw [← hm, hzp]
        rw [hodd.neg_one_pow] at h1
        norm_num at h1
      rw [cotRatio_fold hodd hzp hz1 hzm1]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_units_char_eq_zero ψ hψ_ne1,
      mul_zero, sub_zero]
  -- Swap the sums and factor out the Gauss sum G = ∑ v, ψ v * stdAddChar v.
  let G : ℂ := ∑ v : (ZMod p)ˣ, ψ v * ZMod.stdAddChar (v : ZMod p)
  have hswap :
      (∑ u : (ZMod p)ˣ, ψ u *
        ∑ a ∈ Finset.range (p / 2 + 1), (ZMod.stdAddChar (u : ZMod p) : ℂ) ^ (2 * a)) =
      χ (2 : ZMod p) * G * (∑ a ∈ Finset.range (p / 2 + 1), χ (a : ZMod p)) := by
    rw [Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha_lt : a < p := by
      have := Finset.mem_range.mp ha
      rcases hodd with ⟨k, rfl⟩
      omega
    by_cases ha0 : a = 0
    · subst ha0
      simp only [mul_zero, pow_zero, mul_one, Nat.cast_zero]
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp_gt1.ne'
      rw [sum_units_char_eq_zero ψ hψ_ne1, MulChar.map_zero, mul_zero]
    · have hacop : Nat.Coprime a p := (hp_prime.coprime_iff_not_dvd.mpr (by
        intro hd
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd
        omega)).symm
      let ua : (ZMod p)ˣ := ZMod.unitOfCoprime a hacop
      have hua_val : (ua : ZMod p) = a := by simp [ua]
      have hterm_a :
          (∑ u : (ZMod p)ˣ, ψ u * (ZMod.stdAddChar (u : ZMod p) : ℂ) ^ (2 * a)) =
            χ (2 : ZMod p) * χ (a : ZMod p) * G := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft (u2 * ua)) _ _ (fun u => ?_)
        have harg : (ZMod.stdAddChar (u : ZMod p) : ℂ) ^ (2 * a) =
            ZMod.stdAddChar (((u2 * ua) * u : (ZMod p)ˣ) : ZMod p) := by
          rw [stdAddChar_pow_nat, Units.val_mul, Units.val_mul, hu2_val, hua_val]
          push_cast; rfl
        rw [harg]
        have hψu : ψ (u : ZMod p) =
            χ (2 : ZMod p) * χ (a : ZMod p) * ψ (((u2 * ua) * u : (ZMod p)ˣ) : ZMod p) := by
          rw [Units.val_mul, Units.val_mul, map_mul, map_mul, ← hu2_val, ← hua_val]
          have hc2 : χ (u2 : ZMod p) * ψ (u2 : ZMod p) = 1 := by
            change χ (u2 : ZMod p) * (χ⁻¹) (u2 : ZMod p) = 1
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u2.isUnit]
          have hca : χ (ua : ZMod p) * ψ (ua : ZMod p) = 1 := by
            change χ (ua : ZMod p) * (χ⁻¹) (ua : ZMod p) = 1
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ua.isUnit]
          calc
            ψ (u : ZMod p) = 1 * 1 * ψ (u : ZMod p) := by ring
            _ = (χ (u2 : ZMod p) * ψ (u2 : ZMod p)) * (χ (ua : ZMod p) * ψ (ua : ZMod p)) * ψ (u : ZMod p) := by
              rw [hc2, hca]
            _ = _ := by ring
        rw [hψu, mul_assoc]
        rfl
      rw [hterm_a]
      ring
  rw [hswap] at hfold_sum
  intro hzero
  rw [hzero, mul_zero, mul_zero, mul_zero] at hfold_sum
  exact mul_ne_zero hfactor hS hfold_sum

end OMA.P_mo_21125_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_21125_R1_H1_R1.H2 := OMA.P_mo_21125_R1_H1_R1_H2.main
