import OMAStatements.S_mo_470667

-- Problem: mo-470667
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_470667.main := by
  intro G H A _ _ _ q ρ hq
  constructor
  · intro h
    have hker : q.ker ≤ ρ.ker := fun {g} hg => h g hg
    let τ := q.liftOfSurjective hq ⟨ρ, hker⟩
    have hτ : ∀ g, τ (q g) = ρ g := by simp [τ, MonoidHom.liftOfSurjective]
    refine ⟨τ, hτ, ?_⟩
    intro σ hσ
    ext y
    obtain ⟨g, rfl⟩ := hq y
    exact (hσ g).trans (hτ g).symm
  · rintro ⟨τ, hτ, _⟩ g hg
    rw [← hτ g, hg, map_one]
