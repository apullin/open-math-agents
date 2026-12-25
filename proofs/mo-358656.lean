import OMAStatements.S_mo_358656

-- Problem: mo-358656
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_358656.main := by
  constructor
  · intro R M P _ _ _ _ _ r b
    exact ⟨TensorProduct.comm R M P ≪≫ₗ b.equivFun.lTensor P ≪≫ₗ
      TensorProduct.piScalarRight R R P (Fin r)⟩
  · intro R M N _ _ _ _ _ r s b c
    exact ⟨⟨(b.tensorProduct c).reindex finProdFinEquiv⟩,
      ⟨(b.prod c).reindex finSumFinEquiv⟩⟩
