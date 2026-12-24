import OMAStatements.S_mo_144714

-- Problem: mo-144714
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_144714.main := by
  intro G a c d q
  constructor
  · intro h g
    simpa [and_comm] using h g 0 1
  · intro h g x y
    obtain ⟨hc, ha⟩ := h g
    simp [hc, ha, mul_assoc]
