import OMAStatements.S_mo_453124

-- Problem: mo-453124
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_453124.main := by
  intro m hm
  constructor
  · intro s x
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show m * (s + 1) - m = m * s by rw [Nat.mul_succ, Nat.add_sub_cancel]]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have h : k ≤ m * (s + 1) := by
      rw [Nat.mul_succ]
      exact (Finset.mem_range.mp hk).le.trans (Nat.le_add_left _ _)
    rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  · intro s
    have h : (m : ℝ) ≠ 0 := by positivity
    simp only [Finset.prod_eq_zero_iff, Finset.mem_range, eq_div_iff h]
    apply exists_congr
    intro k
    apply and_congr_right
    intro _
    constructor <;> intro he <;> linarith
