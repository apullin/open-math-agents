import OMAStatements.S_mo_312953

-- Problem: mo-312953
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Filter

private lemma factorial_norm_step (z : ℂ) (n : ℕ) :
    ‖((n + 1).factorial : ℂ) * z ^ (n + 1)‖ =
      ((n : ℝ) + 1) * ‖z‖ * ‖(n.factorial : ℂ) * z ^ n‖ := by
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  simp only [norm_mul, Complex.norm_natCast]
  rw [Nat.cast_succ]
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_312953.main := by
  intro z hz
  apply not_summable_of_ratio_norm_eventually_ge (r := 2) (by norm_num)
  · apply Eventually.frequently
    exact Eventually.of_forall fun n =>
      norm_ne_zero_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        (pow_ne_zero n hz))
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖z‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [factorial_norm_step]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mp
    exact hN.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
