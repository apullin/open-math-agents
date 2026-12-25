import OMAStatements.S_mo_352895

-- Problem: mo-352895
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_352895.main := by
  intro M _ t01 t12 t02
  constructor
  · intro h
    ext f
    simpa [sub_eq_zero] using h 0 0 0 0 0 f
  · rintro rfl a b c d e f
    rw [map_add, map_sub, AddMonoidHom.comp_apply]
    abel
