import OMAStatements.S_mo_332197

-- Problem: mo-332197
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_332197.main := by
  constructor
  · intro A B _ _ e h
    let g := e A (RingHom.id A)
    let f := (e B).symm (RingHom.id B)
    have hf : e B f = RingHom.id B := (e B).apply_symm_apply _
    refine ⟨RingEquiv.ofRingHom f g ?_ ?_⟩
    · simpa only [RingHom.comp_id, hf] using h A B f (RingHom.id A)
    · apply (e A).injective
      rw [← h B A g f, hf, RingHom.comp_id]
  · intro R S _ _ _ _ φ _
    exact ⟨map_nonunit φ, IsLocalRing.ResidueField.map φ,
      IsLocalRing.ResidueField.map_residue φ⟩
