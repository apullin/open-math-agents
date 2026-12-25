import OMAStatements.S_mo_173280

-- Problem: mo-173280
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_173280 Polynomial

theorem tuple_matrix {K : Type*} [Field K] {n : ℕ} (f : Fin n → K) :
    Algebra.leftMulMatrix (Pi.basisFun K (Fin n)) f = Matrix.diagonal f := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply, h, Pi.single_eq_of_ne h]

theorem root_result {K : Type*} [Field K] {f : Polynomial K} (hf : f.Monic) :
    letI : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite
    Module.finrank K (AdjoinRoot f) = f.natDegree ∧
      (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f)).charpoly = f := by
  let pb := AdjoinRoot.powerBasis' hf
  letI := pb.finite
  refine ⟨pb.finrank, ?_⟩
  rw [← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply]
  exact (charpoly_leftMulMatrix pb).trans (by
    rw [show pb.gen = AdjoinRoot.root f from rfl, AdjoinRoot.minpoly_root hf.ne_zero,
      hf.leadingCoeff, inv_one, map_one, mul_one])

theorem OMA.solution : type_of% @OMA.S_mo_173280.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ B _ _
    refine ⟨map_one (Algebra.norm R (S := B)), map_mul (Algebra.norm R (S := B)), ?_⟩
    intro r _ _ _
    exact Algebra.norm_algebraMap (S := B) r
  · intro K _ n f
    constructor
    · rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun K (Fin n)),
        ← Algebra.leftMulMatrix_apply, tuple_matrix, Matrix.charpoly_diagonal]
    · change Algebra.norm K f = _
      rw [Algebra.norm_eq_matrix_det (Pi.basisFun K (Fin n)), tuple_matrix, Matrix.det_diagonal]
  · intro K _ n _
    have h := root_result (monic_X_pow (R := K) n)
    exact ⟨h.1.trans (natDegree_X_pow n), h.2⟩
  · intro K _ f hf _
    exact root_result hf
