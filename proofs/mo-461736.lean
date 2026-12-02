import OMAStatements.S_mo_461736

-- Problem: mo-461736
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro K _ _ x y B hy hcurve
  have h2y : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hy)
  rw [div_pow, div_eq_iff h2y, mul_pow 2 y, hcurve, eq_comm, ← sub_eq_zero]
  have hid : 3 * x * (2 ^ 2 * (x ^ 3 + B)) - (3 * x ^ 2) ^ 2 = 3 * x * (x ^ 3 + 4 * B) := by ring
  rw [hid]
