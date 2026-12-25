import OMAStatements.S_mo_120951

-- Problem: mo-120951
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_120951.main := by
  classical
  intro B N l r K _
  constructor
  · intro onto n
    by_contra h
    obtain ⟨f, hf⟩ := onto (fun b => if l n = b then 1 else 0)
    have matchAt := f.property n
    change f.val = _ at hf
    rw [hf] at matchAt
    simp [h] at matchAt
  · intro loops g
    exact ⟨⟨g, fun n => congrArg g (loops n)⟩, rfl⟩
