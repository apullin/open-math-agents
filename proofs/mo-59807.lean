import OMAStatements.S_mo_59807

-- Problem: mo-59807
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    refine ⟨x 0 - x 1, ?_⟩
    funext i
    fin_cases i <;> simp
  · intro t
    refine ⟨![t, 0, -t], ?_, ?_⟩
    · simp
    · funext i
      fin_cases i <;> simp
  · intro h
    have h0 := congr_fun h 0
    simp at h0
