import OMAStatements.S_mo_181684

-- Problem: mo-181684
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_181684.main := by
  intro R _ F hF
  have hK : (-F) ^ 2 = 0 := (neg_sq F).trans hF
  refine ⟨hK, pow_eq_zero_of_le (by decide : 2 ≤ 3) hK, ?_, neg_add_cancel F, ?_,
    fun _ hn => pow_eq_zero_of_le hn hK⟩
  · rw [neg_mul, ← sq, hF, neg_zero]
  · ring
