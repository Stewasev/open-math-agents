import OMAReductions.R_mo_239965_R1

-- Step mo-239965.R1.H3: hypothesis H3 of reduction mo-239965.R1
-- Credit: @Stewasev

open OMA.S_mo_239965 Finset

private theorem mo239965H3_finSum_eq {R : Type} [CommRing R] :
    ∀ {n : Nat} (f : Fin n → R), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, mo239965H3_finSum_eq, Fin.sum_univ_castSucc]

private theorem mo239965H3_tri {S : Type} [CommRing S] (a : ℕ → S) (x y : S) (r : ℕ) :
    (∑ i ∈ range r, ∑ j ∈ range r,
        (if i + j ≤ r - 1 then a (r - 1 - (i + j)) else 0) * x ^ i * y ^ j)
      = ∑ i ∈ range r, ∑ j ∈ range (r - i), a (r - 1 - (i + j)) * x ^ i * y ^ j := by
  apply sum_congr rfl
  intro i hi
  have hi' : i < r := mem_range.mp hi
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  have hf : (range r).filter (fun j => i + j ≤ r - 1) = range (r - i) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [hf]

private theorem mo239965H3_flip {S : Type} [CommRing S] (a : ℕ → S) (x y : S) (r : ℕ) :
    (∑ i ∈ range r, ∑ j ∈ range (r - i), a (r - 1 - (i + j)) * x ^ i * y ^ j)
      = ∑ n ∈ range r, a (r - 1 - n) * ∑ i ∈ range (n + 1), x ^ i * y ^ (n - i) := by
  rw [← sum_range_diag_flip r (fun i j => a (r - 1 - (i + j)) * x ^ i * y ^ j)]
  apply sum_congr rfl
  intro n hn
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i < n + 1 := mem_range.mp hi
  have : i + (n - i) = n := by omega
  rw [this]; ring

theorem OMA.solution : OMA.R_mo_239965_R1.H3 := by
  intro R _ r c B x y
  let φ : R →+* B.carrier :=
    { toFun := B.algebraMap, map_one' := B.map_one, map_mul' := B.map_mul,
      map_zero' := B.map_zero, map_add' := B.map_add }
  have hφ : B.algebraMap = ⇑φ := rfl
  let g : ℕ → R := fun m => if h : m < r + 1 then c ⟨m, h⟩ else 0
  have hg : ∀ (m : ℕ) (h : m < r + 1), c ⟨m, h⟩ = g m := by
    intro m h; simp only [g, dif_pos h]
  let a : ℕ → B.carrier := fun m => φ (g m)
  have hΔ' : ∀ u v : B.carrier, relDiagClass c B u v
      = ∑ i ∈ range r, ∑ j ∈ range (r - i), a (r - 1 - (i + j)) * u ^ i * v ^ j := by
    intro u v
    rw [← mo239965H3_tri]
    unfold relDiagClass relDiagCoeff
    simp only [mo239965H3_finSum_eq]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range r,
        (if i + j ≤ r - 1 then a (r - 1 - (i + j)) else 0) * u ^ i * v ^ j)]
    apply sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if i.val + j ≤ r - 1 then a (r - 1 - (i.val + j)) else 0) * u ^ i.val * v ^ j)]
    apply sum_congr rfl
    intro j _
    by_cases hij : i.val + j.val ≤ r - 1
    · rw [dif_pos hij, if_pos hij, hφ, hg]
    · rw [dif_neg hij, if_neg hij, B.map_zero]
  have hΔ : ∀ u v : B.carrier, relDiagClass c B u v
      = ∑ n ∈ range r, a (r - 1 - n) * ∑ i ∈ range (n + 1), u ^ i * v ^ (n - i) := by
    intro u v; rw [hΔ', mo239965H3_flip]
  have hq : ∀ (m : ℕ) (hm : m < r), quotChernClass c B y ⟨m, hm⟩
      = ∑ j ∈ range (m + 1), a (m - j) * y ^ j := by
    intro m hm
    unfold quotChernClass
    simp only [mo239965H3_finSum_eq]
    rw [← Fin.sum_univ_eq_sum_range (fun j => a (m - j) * y ^ j)]
    apply sum_congr rfl
    intro j _
    rw [hφ, hg]
  have hf : ∀ u : B.carrier, evalChernPoly c B u = ∑ k ∈ range (r + 1), a (r - k) * u ^ k := by
    intro u
    unfold evalChernPoly
    simp only [mo239965H3_finSum_eq]
    rw [← Fin.sum_univ_eq_sum_range (fun k => a (r - k) * u ^ k)]
    apply sum_congr rfl
    intro k _
    rw [hφ, hg]
  have hd : chernPolyDeriv c B x
      = ∑ k ∈ range r, ((r - k : ℕ) : B.carrier) * a k * x ^ (r - 1 - k) := by
    unfold chernPolyDeriv
    simp only [mo239965H3_finSum_eq]
    rw [← Fin.sum_univ_eq_sum_range (fun k => ((r - k : ℕ) : B.carrier) * a k * x ^ (r - 1 - k))]
    apply sum_congr rfl
    intro k _
    rw [hφ, map_mul, map_natCast, hg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hΔ' x y]
    simp only [hq, mo239965H3_finSum_eq]
    rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i * ∑ j ∈ range (r - 1 - i + 1), a (r - 1 - i - j) * y ^ j) r]
    apply sum_congr rfl
    intro i hi
    have hi' : i < r := mem_range.mp hi
    rw [show r - 1 - i + 1 = r - i by omega, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show r - 1 - i - j = r - 1 - (i + j) by omega]; ring
  · rw [hΔ, hf, hf, sum_range_succ', sum_range_succ', mul_sum]
    have key : ∀ n ∈ range r, (x - y) * (a (r - 1 - n) * ∑ i ∈ range (n + 1), x ^ i * y ^ (n - i))
        = a (r - (n + 1)) * x ^ (n + 1) - a (r - (n + 1)) * y ^ (n + 1) := by
      intro n _
      have hg2 := geom_sum₂_mul x y (n + 1)
      simp only [Nat.add_sub_cancel] at hg2
      rw [show r - (n + 1) = r - 1 - n by omega]
      linear_combination a (r - 1 - n) * hg2
    rw [sum_congr rfl key, sum_sub_distrib]
    ring
  · rw [hΔ, hd]
    conv_rhs => rw [← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have hj' : j < r := mem_range.mp hj
    rw [show r - (r - 1 - j) = j + 1 by omega, show r - 1 - (r - 1 - j) = j by omega]
    have hin : ∑ i ∈ range (j + 1), x ^ i * x ^ (j - i) = ((j + 1 : ℕ) : B.carrier) * x ^ j := by
      rw [sum_congr rfl (fun i hi => by
        rw [← pow_add, show i + (j - i) = j by have := mem_range.mp hi; omega]),
        sum_const, card_range, nsmul_eq_mul]
    rw [hin]
    ring
