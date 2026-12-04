import OMAStatements.S_mo_423730

-- Problem: mo-423730
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  simp only [OMA.S_mo_423730.bracket, Derivation.leibniz, Derivation.map_sub,
    smul_eq_mul, hcD, hcE, mul_zero, add_zero, hcomm]
  ring
