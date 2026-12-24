import OMAStatements.S_mo_368683

-- Problem: mo-368683
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_368683.main := by
  intro R M G _ _ _ _ _ ρ x
  let N := Submodule.span R (Set.range fun h => ρ h x)
  refine ⟨N, Submodule.fg_span (Set.finite_range _), ?_, ?_⟩
  · exact Submodule.subset_span ⟨1, by simp⟩
  · intro g
    have hle : N ≤ N.comap (ρ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by simp⟩
    exact fun _ hy => hle hy
