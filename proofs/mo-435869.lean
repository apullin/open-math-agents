import OMAStatements.S_mo_435869

-- Problem: mo-435869
-- Credit: @apullin

theorem OMA.quotientAction {K V G : Type} [Field K] [AddCommGroup V] [Module K V]
    [Monoid G] (ρ : G →* (V →ₗ[K] V)) (W : Submodule K V)
    (h : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W) :
    ∃ ρq : G →* ((V ⧸ W) →ₗ[K] (V ⧸ W)), ∀ (g : G) (v : V),
      ρq g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) := by
  refine ⟨{ toFun := fun g => W.mapQ W (ρ g) (fun {w} hw => h g w hw)
            map_one' := ?_
            map_mul' := ?_ }, fun _ _ => rfl⟩
  · apply W.quot_hom_ext
    intro v
    simp
  · intro g k
    apply W.quot_hom_ext
    intro v
    simp [Module.End.mul_apply]

theorem OMA.solution : type_of% @OMA.S_mo_435869.main := by
  constructor
  · intro K V G _ _ _ _ _ ρ W h h₀ h₁
    exact ⟨OMA.quotientAction ρ W h, (add_comm _ _).trans W.finrank_quotient_add_finrank,
      Submodule.one_le_finrank_iff.mpr h₀, Submodule.finrank_lt h₁⟩
  · intro R _ p q A B D
    exact Matrix.charpoly_fromBlocks_zero₂₁ A B D
