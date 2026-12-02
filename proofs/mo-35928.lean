import OMAStatements.S_mo_35928

-- Problem: What will be the distribution of harmonic mean of two correlated gamma random variables?
-- Upstream: formal-conjectures statements/mo-35928.lean:0 (declaration OMA.S_mo_35928.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_35928.main := by
  intro x y hx hy
  have hxy : 0 < x + y := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hxy (by norm_num)]
    nlinarith [sq_nonneg (x - y)]
  · constructor
    · intro h
      have h1 : 2 * x * y * 2 = (x + y) * (x + y) := by
        exact (div_eq_div_iff (ne_of_gt hxy) (by norm_num)).mp h
      have h2 : (x - y) ^ 2 = 0 := by linarith
      nlinarith
    · intro h
      subst h
      field_simp
      ring
