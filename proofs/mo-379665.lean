import OMAStatements.S_mo_379665

-- Problem: mo-379665
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma travel_time {x y v : ℝ} (hxy : x < y) (hv : 0 < v) :
    ∃ T : ℝ, 0 < T ∧ x + v * T = y ∧ ∀ t < T, x + v * t < y := by
  have hit : x + v * ((y - x) / v) = y := by
    rw [mul_div_cancel₀ _ hv.ne', add_sub_cancel]
  refine ⟨_, div_pos (sub_pos.mpr hxy) hv, hit, ?_⟩
  intro t ht
  exact (add_lt_add_right (mul_lt_mul_of_pos_left ht hv) x).trans_eq hit

theorem OMA.solution : type_of% @OMA.S_mo_379665.main := by
  intro a b p v S hab hbp hv hS
  obtain ⟨T, hT, hit, before⟩ := travel_time (show a < b - 2 by linarith) hv
  obtain ⟨U, hU, sink, _⟩ := travel_time hbp hv
  refine ⟨T, U, hT, hU, hit, sink, ?_, ?_, ?_⟩
  · intro t _ ht
    linarith only [before t ht]
  · intro t ht
    constructor
    · rw [sub_self, zero_mul, add_zero]
      linarith only [hbp]
    · linarith only [mul_nonneg hv.le ht]
  · intro w hw x
    exact (hS w hw).trans_le (le_add_of_nonneg_left (sq_nonneg (x - w.1)))
