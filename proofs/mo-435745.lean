import OMAStatements.S_mo_435745

-- Problem: mo-435745
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_435745.main := by
  constructor
  · intro π K _ _ r ρ g
    dsimp only
    constructor
    · intro γ
      exact ⟨Matrix.det_units_conj g (ρ γ).val, Matrix.trace_units_conj g (ρ γ).val⟩
    · rw [MonoidHom.range_comp]
      exact Nat.card_congr ((MulAut.conj g).subgroupMap ρ.range).symm.toEquiv
  · intro G _ _ _ H
    exact ⟨H.le_topologicalClosure, isClosed_closure,
      fun _ hK hHK => H.topologicalClosure_minimal hHK hK⟩
