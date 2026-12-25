import OMAStatements.S_mo_119012

-- Problem: mo-119012
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_119012.main := by
  rintro A B C D _ _ _ _ i q r hi hq hr hB hC α hα l t h rfl
  have hz : r (q (i α)) = 0 := by simpa [eq_comm] using h
  obtain ⟨c, hc⟩ := (hr _).mp hz
  obtain ⟨b, hb⟩ := (hq _).mp (hc.trans (hC c))
  exact hα ((hi _).mp (hb.trans (hB b)))
