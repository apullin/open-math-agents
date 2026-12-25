import OMAStatements.S_mo_306577

-- Problem: mo-306577
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_306577.main := by
  intro N _ h1 rec
  -- Expand each interval using the values at smaller degrees.
  have h2 : N 2 = 1 := by
    rw [rec 2 (by decide)]
    norm_num [Finset.sum_Ico_succ_top, h1] <;> decide
  have h3 : N 3 = 12 := by
    rw [rec 3 (by decide)]
    norm_num [Finset.sum_Ico_succ_top, h1, h2] <;> decide
  have h4 : N 4 = 620 := by
    rw [rec 4 (by decide)]
    norm_num [Finset.sum_Ico_succ_top, h1, h2, h3] <;> decide
  have h5 : N 5 = 87304 := by
    rw [rec 5 (by decide)]
    norm_num [Finset.sum_Ico_succ_top, h1, h2, h3, h4] <;> decide
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, by decide⟩
  · intro d i hi hd
    omega
  · intro d hd
    -- With d = 3 + n the node count before subtracting one is positive.
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.choose_two_right, show 3 + n - 1 = n + 2 by omega,
      show 3 + n - 2 = n + 1 by omega, show 3 + n + 2 - 1 = n + 4 by omega]
    ring_nf
    omega
