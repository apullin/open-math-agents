import OMAStatements.S_mo_378603

-- Problem: mo-378603
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_378603.main := by
  intro x y
  constructor
  · ring
  · norm_num
