import OMAStatements.S_mo_392449

-- Problem: mo-392449
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_392449

theorem OMA.solution : type_of% @OMA.S_mo_392449.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d
    unfold blowupCube
    refine ⟨by ring, by ring, ?_, by ring, ?_⟩
    · intro H E
      ring
    · intro g hg
      omega
  · intro _ ρY
    omega
  · intro u v w
    unfold tripleP1Cube
    exact ⟨by ring, by ring, by ring⟩
  · decide
  · intro r d
    exact ⟨by ring, by decide, by decide⟩
