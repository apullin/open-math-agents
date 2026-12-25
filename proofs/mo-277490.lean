import OMAStatements.S_mo_277490

-- Problem: mo-277490
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_277490.main := by
  intro C _ Q X Y Z P a b l r square fill lift α
  constructor
  · obtain ⟨β, hβ⟩ := lift (α ≫ a)
    exact ⟨β, hβ.symm⟩
  · intro β
    refine ⟨fill Q α β, ?_⟩
    rintro ⟨γ, hl, hr⟩
    rw [← hl, ← hr, Category.assoc, Category.assoc, square]
