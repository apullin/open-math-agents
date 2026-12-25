import OMAStatements.S_mo_324293

-- Problem: mo-324293
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_324293.main := by
  intro K C _ _ s t x hx
  constructor
  · intro Φ P hP hcurve hdiag
    refine ⟨P, hP, ?_⟩
    rw [← hdiag]
    simpa only [hx] using hcurve x
  · intro _ _ hstable hunique
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (s x)).mpr
    intro σ
    obtain ⟨z, hs, ht⟩ := hstable σ x
    have hz : s z = t z := by rw [hs, ht, hx]
    exact hs.symm.trans (hunique z hz)
