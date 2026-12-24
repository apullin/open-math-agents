import OMAStatements.S_mo_429634

-- Problem: mo-429634
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_429634.main := by
  intro x y hr
  let r := max |x| |y|
  have fiber (u v : ℝ) : r + max |u| |v| ≤ 1 ↔ |u| ≤ 1 - r ∧ |v| ≤ 1 - r := by
    rw [← le_sub_iff_add_le', max_le_iff]
  refine ⟨fiber, ?_, ?_⟩
  · intro h
    have h₀ : 0 ≤ 1 - r := sub_nonneg.mpr hr
    have hp := (fiber (1 - r) 0).mpr (by simp [abs_of_nonneg h₀, h₀])
    exact (sub_eq_zero.mp (h _ _ hp).1).symm
  · intro heq u v h
    have hrim : r = 1 := heq
    simpa [hrim] using (fiber u v).mp h
