import OMAStatements.S_mo_334047

-- Problem: mo-334047
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_334047.main := by
  intro K _ n
  refine ⟨fun x => ⟨∑ j : Fin (n + 1), x j, ?_⟩,
    fun c => ⟨fun j => if j = 0 then c else 0, ?_⟩⟩
  · ext i
    simp [Matrix.mulVec, dotProduct]
  · ext i
    simp [Matrix.mulVec, dotProduct]
