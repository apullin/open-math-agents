import OMAStatements.S_mo_427816

-- Problem: mo-427816
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_427816.main := by
  intro K _ _ p
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, rfl⟩
    rcases ih₂ with ⟨q₂, rfl⟩
    exact ⟨q₁ + q₂, map_add Polynomial.derivative q₁ q₂⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / ((n + 1 : ℕ) : K)), ?_⟩
    rw [Polynomial.derivative_monomial]
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    congr 1
    exact div_mul_cancel₀ a hn
