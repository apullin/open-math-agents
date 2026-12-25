import OMAStatements.S_mo_436951

-- Problem: mo-436951
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem fib_dimension_obstruction (n : ℕ) : n * n ≠ 1 + n := by
  by_cases h : 2 ≤ n
  · have := Nat.mul_le_mul_right n h
    omega
  · interval_cases n <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_436951.main := by
  rintro C unit X sum tensor fusion ⟨d, hu, hs, ht⟩
  apply fib_dimension_obstruction (d X)
  rw [← ht, fusion, hs, hu]
