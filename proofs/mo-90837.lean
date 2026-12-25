import OMAStatements.S_mo_90837

-- Problem: mo-90837
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_90837.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ p _
    exact IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors
  · intro S _ _ _
    -- Krull intersection gives the Hausdorff instance for the finite self-module.
    exact ⟨inferInstance, AdicCompletion.of_injective _ _⟩
  · intro R _ _ _ p _
    exact (AdicCompletion.of_injective (IsLocalRing.maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p)).comp
        (IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors)
