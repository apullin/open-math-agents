import OMAStatements.S_mo_306373

-- Problem: mo-306373
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_306373.main := by
  intro d n vdim
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [vdim]
  · intro _
    norm_num [vdim]
  · intro R _ r₁ r₂ lam
    ring
  · intro int mul obs one H H2
    -- Only the coefficient of H²λ contributes to each integral.
    norm_num [int, mul, obs, one, H, H2, Fin.sum_univ_three, Fin.sum_univ_two]
