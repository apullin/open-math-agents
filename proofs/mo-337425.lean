import OMAStatements.S_mo_337425

-- Problem: mo-337425
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  refine ⟨?_, by nlinarith [Real.pi_gt_three]⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq, Real.sin_neg, Real.sin_pi]
  ring
