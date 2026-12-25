import OMAStatements.S_mo_378035

-- Problem: mo-378035
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_378035.main := by
  intro R _ _ u mul c q
  refine ⟨fun _ _ h => congrArg Prod.fst h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simp [mul, c]
  · intro x
    simp [mul, c]
  · intro x y
    ext <;> simp only [mul] <;> ring
  · intro x y z
    ext <;> simp only [mul] <;> ring
  · simp [mul, q, c]
  · simp [mul, q, c]
  · intro x
    apply Prod.ext
    · simp only [mul, c]
      ring
    · exact CharTwo.add_eq_zero.mpr (mul_comm _ _)
