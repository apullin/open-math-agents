import OMAStatements.S_mo_416304

-- Problem: mo-416304
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_416304.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G R _ _ _
    dsimp only [Set.mem_setOf_eq]
    refine ⟨fun g => smul_zero g, fun g => smul_one g, ?_, ?_⟩
    · intro x hx y hy
      constructor <;> intro g
      · rw [smul_add, hx, hy]
      · rw [smul_mul', hx, hy]
    · intro x hx g
      rw [smul_neg, hx]
  · intro G F _ _ _ x _ hx g
    rw [smul_inv'', hx]
  · intro G R F _ _ _ _ _ ι hinj heq x
    constructor
    · intro hx g
      rw [← heq, hx]
    · intro hx g
      exact hinj ((heq g x).trans (hx g))
  · intro G K₀ R F _ _ _ _ _ _ α ι hinj hα heq hF
    ext x
    constructor
    · intro hx
      have hfix : ∀ g : G, g • ι x = ι x := by
        intro g
        rw [← heq, hx g]
      obtain ⟨c, hc⟩ := hF (ι x) hfix
      exact ⟨c, hinj hc⟩
    · rintro ⟨c, rfl⟩
      exact fun g => hα g c
