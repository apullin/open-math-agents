import OMAStatements.S_mo_98432

-- Problem: mo-98432
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_98432.main := by
  constructor
  · intro R _ p _ _ f k m hf hkm
    rw [add_pow_char_pow, one_pow, mul_pow, pow_eq_zero_of_le hkm hf, mul_zero, add_zero]
  · refine ⟨DualNumber.eps_pow_two, ?_⟩
    intro n hn h
    -- At X = 1 the second coordinate of the power is n, while that of 1 is zero.
    apply hn.ne'
    simpa using congrArg (fun f : Polynomial (DualNumber ℤ) =>
      TrivSqZeroExt.snd (f.eval 1)) h
