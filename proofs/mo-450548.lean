import OMAStatements.S_mo_450548

-- Problem: mo-450548
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_450548.main := by
  intro r _hr0 hr1
  refine ⟨Real.exp_zero, Real.hasDerivAt_exp, ?_⟩
  intro t ht
  rw [abs_of_pos (Real.exp_pos t)]
  exact hr1.le.trans (Real.one_le_exp ht)
