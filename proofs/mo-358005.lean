import OMAStatements.S_mo_358005

-- Problem: mo-358005
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_358005.main := by
  intro A B C D _ _ _ _ partialMap u v F
  let r := u.symm.toAddMonoidHom.comp (AddMonoidHom.snd B D)
  refine ⟨AddMonoidHom.fst B D - v.comp r, (0 : B × D →+ A).prod r, ?_, ?_, ?_, ?_⟩
  all_goals simp [F, r, Prod.ext_iff]
