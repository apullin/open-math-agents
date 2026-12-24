import OMAStatements.S_mo_406847

-- Problem: mo-406847
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_406847.main := by
  intro e c t de dc he hc he0
  rw [(hc.fun_mul he).deriv]
  grind
