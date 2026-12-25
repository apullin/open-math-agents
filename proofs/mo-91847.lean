import OMAStatements.S_mo_91847

-- Problem: mo-91847
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_91847.main := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro R _ r N g A I
    -- Selecting columns leaves the summation index of the product unchanged.
    exact Matrix.det_mul g (A.submatrix id I)
  · intro R _ A
    dsimp only
    ring
  · intro K _ V W _ _ _ _ _ q hq
    rw [Nat.add_comm]
    have h := q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hq, finrank_top] at h
    exact h
