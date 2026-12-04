import OMAStatements.S_mo_371999

-- Problem: mo-371999
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem deriv_cos_add_sin (a b : ℝ) :
    deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) =
      fun t : ℝ => b * Real.cos t + (-a) * Real.sin t := by
  funext t
  simpa only [Pi.add_def, mul_neg, neg_mul, add_comm] using
    (((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)).deriv

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  refine ⟨?_, by simp, ?_⟩
  · intro t
    rw [deriv_cos_add_sin a b, deriv_cos_add_sin b (-a)]
    ring
  · rw [deriv_cos_add_sin a b]
    simp
