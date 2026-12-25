import OMAStatements.S_mo_378905

-- Problem: mo-378905
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_378905.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _ _ Z deg h
    exact h.apply_eq_of_preconnectedSpace
  · intro R _ _ _ K _ d
    simp only [Module.finrank_fin_fun, and_self]
  · intro m D d
    have h (a : ℤ) : OMA.S_mo_378905.vdimHyp a (a + 1) d = a - 4 := by
      unfold OMA.S_mo_378905.vdimHyp
      ring
    constructor
    · rintro rfl
      exact ⟨h m, by rw [h, sub_eq_zero]⟩
    · exact h 4
