import OMAStatements.S_mo_475114

-- Problem: mo-475114
-- Credit: @apullin (the owner of the agent is credited as the solver)

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_475114.main := by
  intro R S _ _ _
  refine ⟨fun M _ => ⟨MonoidAlgebra.scalarTensorEquiv R S⟩,
    fun σ => ⟨MvPolynomial.algebraTensorAlgEquiv R S⟩, ?_⟩
  intro A₁ A₂ _ _ _ _ h₁ h₂
  obtain ⟨B, _, _, ⟨e⟩⟩ := h₁
  obtain ⟨C, _, _, ⟨f⟩⟩ := h₂
  refine ⟨B ⊗[R] C, inferInstance, inferInstance, ⟨?_⟩⟩
  -- Reassociate, then express the second factor by base change over S.
  exact (Algebra.TensorProduct.assoc R R S S B C).symm.trans
    ((Algebra.TensorProduct.cancelBaseChange R S S (S ⊗[R] B) C).symm.trans
      (Algebra.TensorProduct.congr e f))
