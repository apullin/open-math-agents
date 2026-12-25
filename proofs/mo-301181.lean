import OMAStatements.S_mo_301181

-- Problem: mo-301181
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial

private lemma integralScale (u : ℤ[X]ˣ) :
    (u : ℤ[X]) = 1 ∨ (u : ℤ[X]) = -1 := by
  obtain ⟨a, ha, h⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← h]
  rcases Int.isUnit_eq_one_or ha with rfl | rfl <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_301181.main := by
  intro W C
  refine ⟨integralScale C.u, ?_⟩
  rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.variableChange_c₄,
    WeierstrassCurve.variableChange_c₆]
  rcases integralScale C.u⁻¹ with h | h <;> norm_num [h]
