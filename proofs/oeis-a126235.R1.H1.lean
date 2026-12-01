import OMAReductions.R_oeis_a126235_R1

-- Step oeis-a126235.R1.H1: hypothesis H1 of reduction oeis-a126235.R1
-- Credit: @Stewasev
-- H1 := (∀ n : ℕ, 2 ≤ n →     (∃ T : CodeTree, IsHuffmanTree n T) ∧     ∀ T : CodeTree, IsHuffmanTree n T →       T.minCodewordLength = Nat.log 2 (2 * (n + 1) / 3)) →   ∀ n : ℕ, 2 ≤ n →     (∃ T : CodeTree, IsHuffmanTree n T) ∧     ∀ T : CodeTree, IsHuffmanTree n T →       ((T.minCodewordLength : ℕ) : ℤ) = ⌊Real.logb 2 (2 * (n + 1) / 3)⌋

theorem OMA.solution : OMA.R_oeis_a126235_R1.H1 := by
  intro h n hn
  refine ⟨(h n hn).1, fun T hT => ?_⟩
  rw [(h n hn).2 T hT]
  have hr : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : ⌊Real.logb ((2 : ℕ) : ℝ) (2 * ((n : ℝ) + 1) / 3)⌋ = Int.log 2 (2 * ((n : ℝ) + 1) / 3) :=
    Real.floor_logb_natCast (by positivity)
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2] at key
  rw [key, Int.log_of_one_le_right _ hr]
  have : (2 * ((n : ℝ) + 1) / 3) = ((2 * (n + 1) : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by push_cast; ring
  rw [this, Nat.floor_div_natCast, Nat.floor_natCast]
