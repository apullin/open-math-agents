import OMAStatements.S_mo_431639

-- Problem: Screened Poisson equation
-- Upstream: formal-conjectures statements/mo-431639.lean:0 (declaration OMA.S_mo_431639.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have scaledExp (c k y : ℝ) :
      HasDerivAt (fun t : ℝ => c * Real.exp (k * t)) (c * k * Real.exp (k * y)) y := by
    have hlin : HasDerivAt (fun t : ℝ => k * t) k y := hasDerivAt_const_mul k
    simpa only [mul_comm (Real.exp (k * y)) k, ← mul_assoc] using
      hlin.exp.const_mul c
  have pairExp (c d y : ℝ) :
      HasDerivAt (fun t : ℝ => c * Real.exp (lam * t) + d * Real.exp (-lam * t))
        (c * lam * Real.exp (lam * y) + d * (-lam) * Real.exp (-lam * y)) y :=
    (scaledExp c lam y).add (scaledExp d (-lam) y)
  have first :
      deriv (fun t : ℝ => a * Real.exp (lam * t) + b * Real.exp (-lam * t)) =
        fun t : ℝ => a * lam * Real.exp (lam * t) + b * (-lam) * Real.exp (-lam * t) :=
    funext fun t => (pairExp a b t).deriv
  rw [first, (pairExp (a * lam) (b * (-lam)) x).deriv]
  ring
