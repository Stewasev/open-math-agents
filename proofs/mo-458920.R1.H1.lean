import OMAReductions.R_mo_458920_R1

-- Step mo-458920.R1.H1: hypothesis H1 of reduction mo-458920.R1
-- Credit: @Stewasev

open scoped RealInnerProductSpace

namespace OMA.P_mo_458920_R1_H1

open Set OMA.S_mo_458920

private noncomputable def γ (t : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

private lemma plane_inner (u v : Plane) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma plane_norm_sq (u : Plane) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner]
  ring

private lemma inner_γ (s t : ℝ) :
    ⟪γ s, γ t⟫ = Real.cos (2 * Real.pi * (s - t)) := by
  rw [plane_inner]
  simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_sub, Real.cos_sub]

private lemma norm_sq_γ (t : ℝ) : ‖γ t‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_γ]
  simp

private lemma norm_sq_γ_sub (s t : ℝ) :
    ‖γ s - γ t‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * (s - t)) := by
  have hcomm : ⟪γ t, γ s⟫ = ⟪γ s, γ t⟫ := real_inner_comm (γ s) (γ t)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sq_γ, norm_sq_γ,
      hcomm, inner_γ]
  ring

private lemma cos_lt_one_of_pos_lt_two_pi {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    Real.cos θ < 1 := by
  have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  refine lt_of_le_of_ne hle ?_
  intro heq
  rw [Real.cos_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
  have hk1' : k < 1 := by exact_mod_cast hk1
  omega

private lemma deriv_γ (t : ℝ) :
    deriv γ t = WithLp.toLp 2 ![-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
                                 (2 * Real.pi) * Real.cos (2 * Real.pi * t)] := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h0 : HasDerivAt (fun s => Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * t)) t := by
    have hc := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
    exact hc.congr_deriv (by ring)
  have h1 : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
      ((2 * Real.pi) * Real.cos (2 * Real.pi * t)) t := by
    have hs := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
    exact hs.congr_deriv (by ring)
  let e0 : Plane := WithLp.toLp 2 ![1, 0]
  let e1 : Plane := WithLp.toLp 2 ![0, 1]
  have hγeq : γ = fun s => Real.cos (2 * Real.pi * s) • e0 + Real.sin (2 * Real.pi * s) • e1 := by
    funext s; ext i; fin_cases i <;> simp [γ, e0, e1]
  have hveq : (-(2 * Real.pi) * Real.sin (2 * Real.pi * t)) • e0 +
      ((2 * Real.pi) * Real.cos (2 * Real.pi * t)) • e1 =
      WithLp.toLp 2 ![-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
                      (2 * Real.pi) * Real.cos (2 * Real.pi * t)] := by
    ext i; fin_cases i <;> simp [e0, e1]
  have hγ : HasDerivAt γ (WithLp.toLp 2 ![-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
                                           (2 * Real.pi) * Real.cos (2 * Real.pi * t)]) t := by
    rw [hγeq, ← hveq]
    exact (h0.smul_const e0).add (h1.smul_const e1)
  exact hγ.deriv

private lemma norm_sq_deriv_γ (t : ℝ) : ‖deriv γ t‖ ^ 2 = (2 * Real.pi) ^ 2 := by
  rw [deriv_γ, plane_norm_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  nlinarith

private lemma inner_γ_deriv_γ (t : ℝ) : ⟪γ t, deriv γ t⟫ = 0 := by
  rw [deriv_γ, plane_inner]
  simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma inner_sub_deriv_γ (s t : ℝ) :
    ⟪γ t - γ s, deriv γ t⟫ = 2 * Real.pi * Real.sin (2 * Real.pi * (t - s)) := by
  rw [inner_sub_left, inner_γ_deriv_γ, zero_sub, deriv_γ, plane_inner]
  simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_sub, Real.sin_sub]
  ring

private lemma reflect_chord (θ α : ℝ) :
    let u := deriv γ θ
    (2 * ⟪γ θ - γ (θ - α), u⟫ / ‖u‖ ^ 2) • u - (γ θ - γ (θ - α)) =
      γ (θ + α) - γ θ := by
  intro u
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hu : ‖u‖ ^ 2 = (2 * Real.pi) ^ 2 := norm_sq_deriv_γ θ
  have hin : ⟪γ θ - γ (θ - α), u⟫ = 2 * Real.pi * Real.sin (2 * Real.pi * α) := by
    have := inner_sub_deriv_γ (θ - α) θ
    simpa [sub_sub_cancel] using this
  have hcoeff : 2 * ⟪γ θ - γ (θ - α), u⟫ / ‖u‖ ^ 2 =
      Real.sin (2 * Real.pi * α) / Real.pi := by
    rw [hin, hu]
    field_simp [hpi]
  rw [hcoeff]
  ext i
  fin_cases i
  · simp [u, deriv_γ, γ]
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    field_simp [hpi]
    ring
  · simp [u, deriv_γ, γ]
    rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]
    field_simp [hpi]
    ring

end OMA.P_mo_458920_R1_H1

theorem OMA.solution : OMA.R_mo_458920_R1.H1 := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : ℕ → ℝ := fun i => (i : ℝ) / (n : ℝ)
  let x : ℕ → OMA.S_mo_458920.Plane := fun i => OMA.P_mo_458920_R1_H1.γ (t i)
  have hcos_step : Real.cos (2 * Real.pi / (n : ℝ)) < 1 := by
    apply OMA.P_mo_458920_R1_H1.cos_lt_one_of_pos_lt_two_pi
    · positivity
    · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      rw [div_lt_iff₀ hnpos]
      nlinarith [Real.pi_pos]
  have hstep_norm_sq : ∀ i : ℕ, ‖x (i + 1) - x i‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
    intro i
    change ‖OMA.P_mo_458920_R1_H1.γ (t (i + 1)) - OMA.P_mo_458920_R1_H1.γ (t i)‖ ^ 2 = _
    rw [OMA.P_mo_458920_R1_H1.norm_sq_γ_sub]
    have hdt : t (i + 1) - t i = 1 / (n : ℝ) := by
      dsimp [t]; push_cast; field_simp [hn0]; ring
    rw [hdt]; ring_nf
  have hstep_pos : ∀ i : ℕ, 0 < ‖x (i + 1) - x i‖ := by
    intro i
    have hsq : 0 < ‖x (i + 1) - x i‖ ^ 2 := by rw [hstep_norm_sq i]; linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)
  refine ⟨x, t, ?_, ?_, ?_, ?_⟩
  · -- Periodic x n
    intro i
    change OMA.P_mo_458920_R1_H1.γ (t (i + n)) = OMA.P_mo_458920_R1_H1.γ (t i)
    have htn : 2 * Real.pi * t (i + n) = 2 * Real.pi * t i + 2 * Real.pi := by
      dsimp [t]; push_cast; field_simp [hn0]
    simp only [OMA.P_mo_458920_R1_H1.γ, htn, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · -- On curve, distinct consecutive points, openSegment in ball
    intro i
    refine ⟨rfl, ?_, ?_⟩
    · intro h
      have hp := hstep_pos i
      rw [h, sub_self, norm_zero] at hp
      exact lt_irrefl 0 hp
    · intro z hz
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖a • x i + b • x (i + 1)‖ ^ 2 < 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, real_inner_self_eq_norm_sq]
        have h1 : ‖x i‖ ^ 2 = 1 := OMA.P_mo_458920_R1_H1.norm_sq_γ (t i)
        have h2 : ‖x (i + 1)‖ ^ 2 = 1 := OMA.P_mo_458920_R1_H1.norm_sq_γ (t (i + 1))
        have h12 : ⟪x i, x (i + 1)⟫ = Real.cos (2 * Real.pi / (n : ℝ)) := by
          change ⟪OMA.P_mo_458920_R1_H1.γ (t i), OMA.P_mo_458920_R1_H1.γ (t (i + 1))⟫ = _
          rw [OMA.P_mo_458920_R1_H1.inner_γ]
          have hdt : 2 * Real.pi * (t i - t (i + 1)) = -(2 * Real.pi / (n : ℝ)) := by
            dsimp [t]; push_cast; field_simp [hn0]; ring
          rw [hdt, Real.cos_neg]
        have h21 : ⟪x (i + 1), x i⟫ = Real.cos (2 * Real.pi / (n : ℝ)) := by
          rw [real_inner_comm, h12]
        rw [h1, h2, h12, h21]
        have hprod : 0 < a * b := mul_pos ha hb
        nlinarith
      nlinarith [norm_nonneg (a • x i + b • x (i + 1))]
  · -- Non-tangency and reflection law
    intro i
    dsimp only
    constructor
    · intro c hc
      have hperp : ⟪OMA.S_mo_458920.direction (x i) (x (i + 1)), x (i + 1)⟫ =
          ‖x (i + 1) - x i‖⁻¹ * (1 - Real.cos (2 * Real.pi / (n : ℝ))) := by
        unfold OMA.S_mo_458920.direction
        rw [inner_smul_left, conj_trivial, inner_sub_left, real_inner_self_eq_norm_sq,
            OMA.P_mo_458920_R1_H1.norm_sq_γ]
        have h12 : ⟪x i, x (i + 1)⟫ = Real.cos (2 * Real.pi / (n : ℝ)) := by
          change ⟪OMA.P_mo_458920_R1_H1.γ (t i), OMA.P_mo_458920_R1_H1.γ (t (i + 1))⟫ = _
          rw [OMA.P_mo_458920_R1_H1.inner_γ]
          have hdt : 2 * Real.pi * (t i - t (i + 1)) = -(2 * Real.pi / (n : ℝ)) := by
            dsimp [t]; push_cast; field_simp [hn0]; ring
          rw [hdt, Real.cos_neg]
        rw [h12]
      have hpos : 0 < ⟪OMA.S_mo_458920.direction (x i) (x (i + 1)), x (i + 1)⟫ := by
        rw [hperp]
        exact mul_pos (inv_pos.mpr (hstep_pos i)) (by linarith)
      rw [hc, inner_smul_left, conj_trivial, real_inner_comm] at hpos
      have hzero : ⟪x (i + 1), deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1))⟫ = 0 :=
        OMA.P_mo_458920_R1_H1.inner_γ_deriv_γ (t (i + 1))
      change 0 < c * ⟪x (i + 1), deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1))⟫ at hpos
      rw [hzero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · have hnorm_eq : ‖x (i + 2) - x (i + 1)‖ = ‖x (i + 1) - x i‖ := by
        have h1 := hstep_norm_sq (i + 1)
        have h2 := hstep_norm_sq i
        have hsq : ‖x (i + 2) - x (i + 1)‖ ^ 2 = ‖x (i + 1) - x i‖ ^ 2 := by
          simpa [Nat.add_assoc] using h1.trans h2.symm
        nlinarith [norm_nonneg (x (i + 2) - x (i + 1)), norm_nonneg (x (i + 1) - x i)]
      unfold OMA.S_mo_458920.direction OMA.S_mo_458920.reflect
      rw [hnorm_eq]
      set L := ‖x (i + 1) - x i‖⁻¹
      have hti : t i = t (i + 1) - 1 / (n : ℝ) := by
        dsimp [t]; push_cast; field_simp [hn0]; ring
      have hti2 : t (i + 2) = t (i + 1) + 1 / (n : ℝ) := by
        dsimp [t]; push_cast; field_simp [hn0]; ring
      have hrc := OMA.P_mo_458920_R1_H1.reflect_chord (t (i + 1)) (1 / (n : ℝ))
      dsimp only at hrc
      rw [← hti, ← hti2] at hrc
      change L • (x (i + 2) - x (i + 1)) =
        (2 * ⟪L • (x (i + 1) - x i), deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1))⟫ /
          ‖deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1))‖ ^ 2) •
          deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1)) -
        L • (x (i + 1) - x i)
      rw [inner_smul_left, conj_trivial]
      rw [show 2 * (L * ⟪x (i + 1) - x i, deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1))⟫) /
            ‖deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1))‖ ^ 2 =
          L * (2 * ⟪x (i + 1) - x i, deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1))⟫ /
            ‖deriv OMA.P_mo_458920_R1_H1.γ (t (i + 1))‖ ^ 2) by ring]
      rw [mul_smul, ← smul_sub]
      exact congrArg (L • ·) hrc.symm
  · -- Minimal period n
    intro k hk0 hkn ⟨hxk, _⟩
    have hcos_k : Real.cos (2 * Real.pi * t k) < 1 := by
      apply OMA.P_mo_458920_R1_H1.cos_lt_one_of_pos_lt_two_pi
      · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
        dsimp [t]; positivity
      · have hklt : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
        dsimp [t]
        rw [mul_div_assoc', div_lt_iff₀ hnpos]
        nlinarith [Real.pi_pos]
    have h0 : ⟪x k, x 0⟫ = Real.cos (2 * Real.pi * t k) := by
      change ⟪OMA.P_mo_458920_R1_H1.γ (t k), OMA.P_mo_458920_R1_H1.γ (t 0)⟫ = _
      rw [OMA.P_mo_458920_R1_H1.inner_γ]
      simp [t]
    rw [hxk, real_inner_self_eq_norm_sq, OMA.P_mo_458920_R1_H1.norm_sq_γ] at h0
    linarith
