import OMAStatements.S_mo_407264

-- Problem: mo-407264
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_407264

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  have flip (z : ℂ) : objective h (-l) z = objective h l (-z) := by
    simp only [objective, Complex.ofReal_neg, neg_sq, mul_neg, neg_mul]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨-z, (flip z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨-z, by simpa only [neg_neg] using flip (-z)⟩
