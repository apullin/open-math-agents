import OMAStatements.S_mo_429740

-- Problem: mo-429740
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_429740

theorem OMA.solution : type_of% @OMA.S_mo_429740.main := by
  -- Distribute each exceptional coordinate through the product to sum at its index.
  norm_num [inter, fiber, canonical, exceptional, ite_mul, mul_ite]
  intro n hn
  have h : (n : ℚ) ≠ 0 := by positivity
  constructor <;> field_simp <;> ring
