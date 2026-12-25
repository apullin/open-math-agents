import OMAStatements.S_mo_411930

-- Problem: mo-411930
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_411930.main := by
  -- Both pairs have sum of squares 65.
  refine ⟨1, 4, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  intro k hk
  interval_cases k <;> norm_num
