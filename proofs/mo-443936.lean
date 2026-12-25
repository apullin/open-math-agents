import OMAStatements.S_mo_443936

-- Problem: mo-443936
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_443936.main :=
  fun _ _ _ A B =>
    ⟨fun _ _ => Matrix.mul_apply, star_mul A B, A, Matrix.matrix_eq_sum_single A,
      fun _ hc => (Matrix.sum_sum_single _).symm.trans hc.symm⟩
