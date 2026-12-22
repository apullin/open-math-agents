import OMAStatements.S_mo_478142

-- Problem: mo-478142
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_478142.main := by
  intro R _ a M _ _
  apply le_antisymm
  · intro m hm
    obtain ⟨r, ⟨n, rfl⟩, h⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp hm
    exact Submodule.mem_iSup_of_mem n (by simpa using h)
  · refine iSup_le fun n m hm => ?_
    exact LocalizedModule.mem_ker_mkLinearMap_iff.mpr ⟨a ^ n, ⟨n, rfl⟩, by simpa using hm⟩
