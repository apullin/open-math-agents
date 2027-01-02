import OMAStatements.S_mo_419659

-- Problem: mo-419659
-- Credit: @apullin

private theorem attained_maximum (f : ℕ → ℕ) (h : ∃ C, ∀ d, f d ≤ C) :
    ∃ N, ∀ d, f d ≤ f N := by
  obtain ⟨C, hC⟩ := h
  have hb : BddAbove (Set.range f) := ⟨C, by rintro _ ⟨d, rfl⟩; exact hC d⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  refine ⟨N, fun d => ?_⟩
  rw [hN]
  exact le_csSup hb (Set.mem_range_self d)

theorem OMA.solution : type_of% @OMA.S_mo_419659.main := by
  constructor
  · intro f hf hb
    obtain ⟨N, hN⟩ := attained_maximum f hb
    exact ⟨N, fun d hd => le_antisymm (hN d) (hf hd)⟩
  · intro r
    simp only [tsub_le_iff_left]
