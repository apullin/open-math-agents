import OMAStatements.S_mo_250993

-- Problem: mo-250993
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_250993.main := by
  intro V _ _ a b x y hx hxy hne
  have ha : 0 < a ^ 2 := lt_of_le_of_lt (sq_nonneg _) hx
  have hy : y ≠ 0 := by
    intro h
    have hab : a * b = 0 := by simpa [h] using hxy
    rcases mul_eq_zero.mp hab with e | e
    · simp [e] at ha
    · simp [e, h] at hne
  apply lt_of_mul_lt_mul_left _ ha.le
  calc
    a ^ 2 * b ^ 2 = (inner ℝ x y) ^ 2 := by rw [← mul_pow, hxy]
    _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact real_inner_mul_inner_self_le x y
    _ < a ^ 2 * ‖y‖ ^ 2 := mul_lt_mul_of_pos_right hx (pow_pos (norm_pos_iff.mpr hy) 2)
