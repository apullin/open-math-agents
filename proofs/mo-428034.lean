import OMAStatements.S_mo_428034

-- Problem: mo-428034
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_428034.main := by
  intro G _ central a b c d hab hbc hcd hda
  have edge {x y : G} (h : x * y * x⁻¹ = y * y) : y = 1 := by
    -- The commutator is y itself, so y commutes with x.
    have hc := central x y x
    rw [h, mul_inv_cancel_right] at hc
    rw [← hc, mul_inv_cancel_right] at h
    exact mul_left_cancel (h.symm.trans (mul_one y).symm)
  exact ⟨edge hda, edge hab, edge hbc, edge hcd⟩
