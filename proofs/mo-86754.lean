import OMAStatements.S_mo_86754

-- Problem: mo-86754
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_86754.main := by
  intro a b N hab F
  constructor
  · intro x
    have h : |x| < Real.sqrt (1 + x ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      rw [sq_abs]
      exact lt_add_of_pos_left _ zero_lt_one
    unfold F
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_lt_one (lt_of_le_of_lt (abs_nonneg x) h)).mpr h
  · apply (Set.finite_Iio N).subset
    intro n hn
    exact lt_of_not_ge fun le => hn (sub_eq_zero.mpr (congrArg F (hab n le)))
