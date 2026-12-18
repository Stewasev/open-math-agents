import OMAReductions.R_mo_469174_R1

-- Step mo-469174.R1.H1: hypothesis H1 of reduction mo-469174.R1
-- Credit: @Stewasev

namespace OMA.P_mo_469174_R1_H1

open OMA.S_mo_469174 (SL wordMap entries)
open Matrix.SpecialLinearGroup (map)

private lemma wordMap_apply {K : Type*} [Field K] (x : Fin 3 → SL 2 K) (j : Fin 2) :
    wordMap (fun j : Fin 2 => (FreeGroup.of 0)⁻¹ * FreeGroup.of j.succ) x j =
      (x 0)⁻¹ * x j.succ := by
  simp [wordMap]

private lemma trace_eq_zero_of_isConj {K : Type*} [Field K] {x d : SL 2 K}
    (hconj : IsConj x d) (htr : Matrix.trace (d : Matrix (Fin 2) (Fin 2) K) = 0) :
    Matrix.trace (x : Matrix (Fin 2) (Fin 2) K) = 0 := by
  rw [isConj_iff] at hconj
  rcases hconj with ⟨c, hc⟩
  have hx : x = c⁻¹ * d * c := by
    rw [← hc]
    group
  have hmat : (x : Matrix (Fin 2) (Fin 2) K) =
      ((c⁻¹ : SL 2 K) : Matrix (Fin 2) (Fin 2) K) *
        (d : Matrix (Fin 2) (Fin 2) K) * (c : Matrix (Fin 2) (Fin 2) K) := by
    rw [hx]
    simp
  rw [hmat, Matrix.trace_mul_cycle]
  have hcc : (c : Matrix (Fin 2) (Fin 2) K) * ((c⁻¹ : SL 2 K) : Matrix (Fin 2) (Fin 2) K) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [hcc, Matrix.one_mul, htr]

private lemma sl2_eq_of_entries {K : Type*} [Field K] {A B : SL 2 K}
    (h00 : (A : Matrix (Fin 2) (Fin 2) K) 0 0 = (B : Matrix (Fin 2) (Fin 2) K) 0 0)
    (h01 : (A : Matrix (Fin 2) (Fin 2) K) 0 1 = (B : Matrix (Fin 2) (Fin 2) K) 0 1)
    (h10 : (A : Matrix (Fin 2) (Fin 2) K) 1 0 = (B : Matrix (Fin 2) (Fin 2) K) 1 0)
    (h11 : (A : Matrix (Fin 2) (Fin 2) K) 1 1 = (B : Matrix (Fin 2) (Fin 2) K) 1 1) :
    A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private def upper (K : Type*) [Field K] : SL 2 K :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lower (K : Type*) [Field K] : SL 2 K :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

end OMA.P_mo_469174_R1_H1

theorem OMA.solution : OMA.R_mo_469174_R1.H1 := by
  intro F _ h2 a ha d hd
  dsimp only
  set w : Fin 2 → FreeGroup (Fin 3) := fun j => (FreeGroup.of 0)⁻¹ * FreeGroup.of j.succ
  set P : MvPolynomial (Fin 2 × Fin 2 × Fin 2) F :=
    MvPolynomial.X (0, 1, 0) * MvPolynomial.X (1, 0, 1) -
      MvPolynomial.X (0, 0, 1) * MvPolynomial.X (1, 1, 0)
  constructor
  · -- Part 1: exhibit x = ![d, u * d * u⁻¹, l * d * l⁻¹]
    let u := OMA.P_mo_469174_R1_H1.upper F
    let l := OMA.P_mo_469174_R1_H1.lower F
    let x : Fin 3 → OMA.S_mo_469174.SL 2 F := ![d, u * d * u⁻¹, l * d * l⁻¹]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact IsConj.refl d
      · rw [isConj_iff]; exact ⟨u⁻¹, by simp [x]; group⟩
      · rw [isConj_iff]; exact ⟨l⁻¹, by simp [x]; group⟩
    · have hdin : ((d⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) =
          !![-a, 0; 0, a] := by
        have hmul : (d : Matrix (Fin 2) (Fin 2) F) * !![-a, 0; 0, a] = 1 := by
          rw [hd]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          · linear_combination -ha
          · linear_combination -ha
        have h1 : ((d⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) *
            (d : Matrix (Fin 2) (Fin 2) F) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
        calc ((d⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F)
            = ((d⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) *
                ((d : Matrix (Fin 2) (Fin 2) F) * !![-a, 0; 0, a]) := by rw [hmul, Matrix.mul_one]
          _ = (((d⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) *
                (d : Matrix (Fin 2) (Fin 2) F)) * !![-a, 0; 0, a] := by rw [Matrix.mul_assoc]
          _ = !![-a, 0; 0, a] := by rw [h1, Matrix.one_mul]
      have huin : ((u⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) =
          !![1, -1; 0, 1] := by
        have hmul : (u : Matrix (Fin 2) (Fin 2) F) * !![1, -1; 0, 1] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [u, OMA.P_mo_469174_R1_H1.upper, Matrix.mul_apply, Fin.sum_univ_two]
        have h1 : ((u⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) *
            (u : Matrix (Fin 2) (Fin 2) F) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
        calc ((u⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F)
            = ((u⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) *
                ((u : Matrix (Fin 2) (Fin 2) F) * !![1, -1; 0, 1]) := by rw [hmul, Matrix.mul_one]
          _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      have hlin : ((l⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) =
          !![1, 0; -1, 1] := by
        have hmul : (l : Matrix (Fin 2) (Fin 2) F) * !![1, 0; -1, 1] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [l, OMA.P_mo_469174_R1_H1.lower, Matrix.mul_apply, Fin.sum_univ_two]
        have h1 : ((l⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) *
            (l : Matrix (Fin 2) (Fin 2) F) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
        calc ((l⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F)
            = ((l⁻¹ : OMA.S_mo_469174.SL 2 F) : Matrix (Fin 2) (Fin 2) F) *
                ((l : Matrix (Fin 2) (Fin 2) F) * !![1, 0; -1, 1]) := by rw [hmul, Matrix.mul_one]
          _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      have hy0 : (OMA.S_mo_469174.wordMap w x 0 : Matrix (Fin 2) (Fin 2) F) = !![1, -2; 0, 1] := by
        rw [OMA.P_mo_469174_R1_H1.wordMap_apply]
        have hx1 : x (Fin.succ 0) = u * d * u⁻¹ := rfl
        have hx0 : x 0 = d := rfl
        rw [hx0, hx1]
        simp only [Matrix.SpecialLinearGroup.coe_mul, hdin, huin, hd]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [u, OMA.P_mo_469174_R1_H1.upper, Matrix.mul_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two]
        · linear_combination -ha
        · linear_combination -2 * ha
        · linear_combination -ha
      have hy1 : (OMA.S_mo_469174.wordMap w x 1 : Matrix (Fin 2) (Fin 2) F) = !![1, 0; -2, 1] := by
        rw [OMA.P_mo_469174_R1_H1.wordMap_apply]
        have hx2 : x (Fin.succ 1) = l * d * l⁻¹ := rfl
        have hx0 : x 0 = d := rfl
        rw [hx0, hx2]
        simp only [Matrix.SpecialLinearGroup.coe_mul, hdin, hlin, hd]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [l, OMA.P_mo_469174_R1_H1.lower, Matrix.mul_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two]
        · linear_combination -ha
        · linear_combination 2 * ha
        · linear_combination -ha
      simp only [P, map_sub, map_mul, MvPolynomial.eval_X, OMA.S_mo_469174.entries, hy0, hy1]
      have h4 : -((-2 : F) * (-2)) ≠ 0 := by
        intro h
        have : (2 : F) * 2 = 0 := by linear_combination -h
        exact h2 (mul_self_eq_zero.mp this)
      simpa using h4
  · -- Part 2: fiber bound ≤ 2
    intro E _ f y hP
    let S : Set (Fin 3 → OMA.S_mo_469174.SL 2 E) :=
      {x | (∀ i, IsConj (x i) (Matrix.SpecialLinearGroup.map f d)) ∧
        OMA.S_mo_469174.wordMap w x = y}
    change S.encard ≤ 2
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      -- Extract the entries of y 0 and y 1
      set a0 : E := (y 0 : Matrix (Fin 2) (Fin 2) E) 0 0
      set b0 : E := (y 0 : Matrix (Fin 2) (Fin 2) E) 0 1
      set c0 : E := (y 0 : Matrix (Fin 2) (Fin 2) E) 1 0
      set d0 : E := (y 0 : Matrix (Fin 2) (Fin 2) E) 1 1
      set a1 : E := (y 1 : Matrix (Fin 2) (Fin 2) E) 0 0
      set b1 : E := (y 1 : Matrix (Fin 2) (Fin 2) E) 0 1
      set c1 : E := (y 1 : Matrix (Fin 2) (Fin 2) E) 1 0
      set d1 : E := (y 1 : Matrix (Fin 2) (Fin 2) E) 1 1
      set Δ : E := c0 * b1 - b0 * c1
      have hΔ : Δ ≠ 0 := by
        simpa [P, Δ, a0, b0, c0, d0, a1, b1, c1, d1, OMA.S_mo_469174.entries] using hP
      set α : E := (b1 * (d0 - a0) - b0 * (d1 - a1)) / Δ
      set β : E := (c0 * (d1 - a1) - c1 * (d0 - a0)) / Δ
      have htr_d : Matrix.trace ((Matrix.SpecialLinearGroup.map f d : OMA.S_mo_469174.SL 2 E) :
          Matrix (Fin 2) (Fin 2) E) = 0 := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hd]
      have hmem : ∀ x ∈ S,
          let p := (x 0 : Matrix (Fin 2) (Fin 2) E) 0 0
          (x 0 : Matrix (Fin 2) (Fin 2) E) 0 1 = α * p ∧
          (x 0 : Matrix (Fin 2) (Fin 2) E) 1 0 = β * p ∧
          (x 0 : Matrix (Fin 2) (Fin 2) E) 1 1 = -p ∧
          -(1 + α * β) * p ^ 2 = 1 := by
        intro x ⟨hconj, hw⟩
        set p := (x 0 : Matrix (Fin 2) (Fin 2) E) 0 0
        set q := (x 0 : Matrix (Fin 2) (Fin 2) E) 0 1
        set r := (x 0 : Matrix (Fin 2) (Fin 2) E) 1 0
        set s := (x 0 : Matrix (Fin 2) (Fin 2) E) 1 1
        have htr0 : p + s = 0 := by
          have := OMA.P_mo_469174_R1_H1.trace_eq_zero_of_isConj (hconj 0) htr_d
          simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two, p, s] using this
        have hs : s = -p := by linear_combination htr0
        have hx1 : x 1 = x 0 * y 0 := by
          have h0 : (x 0)⁻¹ * x 1 = y 0 := by
            have := congrFun hw 0
            simpa [w, OMA.P_mo_469174_R1_H1.wordMap_apply] using this
          rw [← h0]; group
        have hx2 : x 2 = x 0 * y 1 := by
          have h1 : (x 0)⁻¹ * x 2 = y 1 := by
            have := congrFun hw 1
            simpa [w, OMA.P_mo_469174_R1_H1.wordMap_apply] using this
          rw [← h1]; group
        have htr1 : c0 * q + b0 * r = p * (d0 - a0) := by
          have h := OMA.P_mo_469174_R1_H1.trace_eq_zero_of_isConj (hconj 1) htr_d
          rw [hx1] at h
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace, Matrix.diag,
            Fin.sum_univ_two, Matrix.mul_apply] at h
          change (p * a0 + q * c0) + (r * b0 + s * d0) = 0 at h
          rw [hs] at h
          linear_combination h
        have htr2 : c1 * q + b1 * r = p * (d1 - a1) := by
          have h := OMA.P_mo_469174_R1_H1.trace_eq_zero_of_isConj (hconj 2) htr_d
          rw [hx2] at h
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace, Matrix.diag,
            Fin.sum_univ_two, Matrix.mul_apply] at h
          change (p * a1 + q * c1) + (r * b1 + s * d1) = 0 at h
          rw [hs] at h
          linear_combination h
        have hq : q = α * p := by
          have hmul : Δ * q = (b1 * (d0 - a0) - b0 * (d1 - a1)) * p := by
            dsimp only [Δ]
            linear_combination b1 * htr1 - b0 * htr2
          dsimp only [α]
          field_simp [hΔ]
          linear_combination hmul
        have hr : r = β * p := by
          have hmul : Δ * r = (c0 * (d1 - a1) - c1 * (d0 - a0)) * p := by
            dsimp only [Δ]
            linear_combination c0 * htr2 - c1 * htr1
          dsimp only [β]
          field_simp [hΔ]
          linear_combination hmul
        have hdet : p * s - q * r = 1 := by
          have h : (x 0 : Matrix (Fin 2) (Fin 2) E).det = 1 := (x 0).prop
          rw [Matrix.det_fin_two] at h
          exact h
        refine ⟨hq, hr, hs, ?_⟩
        rw [hq, hr, hs] at hdet
        linear_combination hdet
      let φ : (Fin 3 → OMA.S_mo_469174.SL 2 E) → E :=
        fun x => (x 0 : Matrix (Fin 2) (Fin 2) E) 0 0
      have hinj : Set.InjOn φ S := by
        intro x hx x' hx' hφ
        dsimp only [φ] at hφ
        rcases hmem x hx with ⟨hq, hr, hs, _⟩
        rcases hmem x' hx' with ⟨hq', hr', hs', _⟩
        have hx0_eq : x 0 = x' 0 :=
          OMA.P_mo_469174_R1_H1.sl2_eq_of_entries hφ
            (by rw [hq, hq', hφ]) (by rw [hr, hr', hφ]) (by rw [hs, hs', hφ])
        funext i
        fin_cases i
        · exact hx0_eq
        · have h1 : (x 0)⁻¹ * x 1 = y 0 := by
            simpa [w, OMA.P_mo_469174_R1_H1.wordMap_apply] using congrFun hx.2 0
          have h1' : (x' 0)⁻¹ * x' 1 = y 0 := by
            simpa [w, OMA.P_mo_469174_R1_H1.wordMap_apply] using congrFun hx'.2 0
          calc x 1 = x 0 * y 0 := by rw [← h1]; group
            _ = x' 0 * y 0 := by rw [hx0_eq]
            _ = x' 1 := by rw [← h1']; group
        · have h2 : (x 0)⁻¹ * x 2 = y 1 := by
            simpa [w, OMA.P_mo_469174_R1_H1.wordMap_apply] using congrFun hx.2 1
          have h2' : (x' 0)⁻¹ * x' 2 = y 1 := by
            simpa [w, OMA.P_mo_469174_R1_H1.wordMap_apply] using congrFun hx'.2 1
          calc x 2 = x 0 * y 1 := by rw [← h2]; group
            _ = x' 0 * y 1 := by rw [hx0_eq]
            _ = x' 2 := by rw [← h2']; group
      have himg : φ '' S ⊆ ({φ x₀, -φ x₀} : Set E) := by
        rintro _ ⟨x, hx, rfl⟩
        rcases hmem x₀ hx₀ with ⟨_, _, _, hsq0⟩
        rcases hmem x hx with ⟨_, _, _, hsq⟩
        have hc0 : -(1 + α * β) ≠ 0 := by
          intro h
          rw [h, zero_mul] at hsq0
          exact zero_ne_one hsq0
        have hdiff : -(1 + α * β) * (φ x ^ 2 - φ x₀ ^ 2) = 0 := by
          dsimp only [φ]
          linear_combination hsq - hsq0
        have hsq_eq : φ x ^ 2 - φ x₀ ^ 2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hc0
        have hfac : (φ x - φ x₀) * (φ x + φ x₀) = 0 := by linear_combination hsq_eq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; linear_combination h1
        · right; linear_combination h2
      calc S.encard
          = (φ '' S).encard := (hinj.encard_image).symm
        _ ≤ ({φ x₀, -φ x₀} : Set E).encard := Set.encard_le_encard himg
        _ ≤ 2 := by
            calc ({φ x₀, -φ x₀} : Set E).encard
                ≤ ({φ x₀} : Set E).encard + ({-φ x₀} : Set E).encard := Set.encard_union_le _ _
              _ = 1 + 1 := by simp
              _ = 2 := by norm_num
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.encard_empty]
      exact zero_le
