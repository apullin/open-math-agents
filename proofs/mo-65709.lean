import OMAStatements.S_mo_65709

-- Problem: mo-65709
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_65709.main := by
  intro g s K2 e chi hg
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · intro h hk
    by_contra hs
    have hmul := mul_le_mul_of_nonneg_left (show s - 2 ≤ 4 by omega)
      (show 0 ≤ 2 * g - 2 by omega)
    omega
  · rintro rfl rfl h
    omega
