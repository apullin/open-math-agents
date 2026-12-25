import OMAStatements.S_mo_257346

-- Problem: mo-257346
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_257346

theorem OMA.solution : type_of% @OMA.S_mo_257346.main := by
  constructor
  · intro X hX
    exact Cardinal.eq.mp (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X))
  · intro X _ p v w h
    obtain ⟨u, hu⟩ := exists_ne v
    -- Equality of the outer first coordinates would give p (v, v) = p (v, u).
    have he := congrFun h (p (p (v, u), w))
    simp [tensor, Ne.symm hu] at he
