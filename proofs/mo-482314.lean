import OMAStatements.S_mo_482314

-- Problem: mo-482314
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_482314.main := by
  intro d e L a b M N
  have outer (x y : Fin d → ℝ) :
      L * vecMulVec x y * Lᵀ = vecMulVec (L *ᵥ x) (L *ᵥ y) := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mul_add, Matrix.add_mul, outer]
  · intro hM
    rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      ← Matrix.add_mul, ← Matrix.mul_add, hM, outer]
  · intro hM hN
    rw [transpose_add, transpose_add, transpose_vecMulVec, add_vecMulVec,
      vecMulVec_add, vecMulVec_add, ← hM, ← hN]
    ac_rfl
