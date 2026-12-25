import OMAStatements.S_mo_376281

-- Problem: mo-376281
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma ray_lower (n : ℕ) :
    ((↑(n + 1) : ℝ))⁻¹ ≤ (Real.sqrt ((n : ℝ)^2 + 1))⁻¹ := by
  apply inv_anti₀ (by positivity)
  push_cast
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

private lemma ray_upper (n : ℕ) (hn : 0 < n) :
    (Real.sqrt ((n : ℝ)^2 + 1))⁻¹ ^ 2 ≤ ((n : ℝ)^2)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_anti₀ (by positivity) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_376281.main := by
  constructor
  · intro h
    apply Real.not_summable_natCast_inv
    apply (summable_nat_add_iff 1).mp
    exact h.of_nonneg_of_le (fun n => by positivity) ray_lower
  · have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    apply (summable_nat_add_iff 1).mp
    exact ((summable_nat_add_iff 1).mpr h).of_nonneg_of_le
      (fun n => by positivity) (fun n => ray_upper (n + 1) (by omega))
