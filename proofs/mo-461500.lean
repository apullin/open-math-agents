import OMAStatements.S_mo_461500

-- Problem: mo-461500
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_461500.main := by
  intro G _
  exact ⟨⟨(toUnits.trans (Units.toAut G)).symm⟩,
    fun X Y => ⟨CategoryTheory.eqToIso (Subsingleton.elim X Y)⟩⟩
