import OMAStatements.S_mo_385186

-- Problem: mo-385186
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_385186.main := by
  intro H _ _ _ F
  let u := (InnerProductSpace.toDual ℝ H).symm F
  have h : ∀ v, inner ℝ u v = F v := fun _ => InnerProductSpace.toDual_symm_apply
  refine ⟨u, ⟨h, ?_⟩, ?_⟩
  · intro v
    rw [← h v, ← h u, norm_sub_sq_real, real_inner_comm u v, real_inner_self_eq_norm_sq]
    ring
  · intro w hw
    exact (InnerProductSpace.toDual ℝ H).injective
      (ContinuousLinearMap.ext fun v => (hw.1 v).trans (h v).symm)
