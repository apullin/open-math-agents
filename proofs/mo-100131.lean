import OMAStatements.S_mo_100131

-- Problem: mo-100131
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_100131.main := by
  constructor
  · intro d ρ hd hd' h
    omega
  · norm_num
