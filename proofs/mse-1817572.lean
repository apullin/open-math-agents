import OMAStatements.S_mse_1817572

-- Problem: mse-1817572
-- Credit: @apullin

open Matrix

theorem symplectic_form_two {R : Type*} [CommRing R] (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    A * J (Fin 1) R * Aᵀ = A.det • J (Fin 1) R := by
  rw [← det_reindex_self finSumFinEquiv A, det_fin_two]
  change _ = (A (.inl 0) (.inl 0) * A (.inr 0) (.inr 0) -
    A (.inl 0) (.inr 0) * A (.inr 0) (.inl 0)) • _
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [mul_apply, J, Fintype.sum_sum_type, Subsingleton.elim i 0,
      Subsingleton.elim j 0] <;> ring

theorem symplectic_iff_det_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    A ∈ symplecticGroup (Fin 1) R ↔ A.det = 1 := by
  refine ⟨SymplecticGroup.det_eq_one, fun h => ?_⟩
  rw [SymplecticGroup.mem_iff, symplectic_form_two, h, one_smul]

theorem OMA.solution : type_of% @OMA.S_mse_1817572.main := by
  refine ⟨symplectic_iff_det_two, ?_⟩
  let e : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
  let f := reindexRingEquiv ℝ e
  let iso : symplecticGroup (Fin 1) ℝ ≃* SpecialLinearGroup (Fin 2) ℝ :=
    { toFun := fun g => ⟨f g.val, (det_reindex_self e g.val).trans
        ((symplectic_iff_det_two g.val).mp g.property)⟩
      invFun := fun g => ⟨f.symm g.val, (symplectic_iff_det_two _).mpr
        ((det_reindex_self e.symm g.val).trans g.property)⟩
      left_inv := fun g => Subtype.ext (f.symm_apply_apply g.val)
      right_inv := fun g => Subtype.ext (f.apply_symm_apply g.val)
      map_mul' := fun g h => Subtype.ext (map_mul f g.val h.val) }
  refine ⟨iso, fun g i j => ?_⟩
  change g.val (e.symm (e i)) (e.symm (e j)) = g.val i j
  simp
