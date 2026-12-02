import OMAStatements.S_mo_409053

-- Problem: mo-409053
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_409053.main := by
  intro K _ _ a0 a1 a2 a3 a4 a5
  simp [Matrix.det_fin_three]
  ring
