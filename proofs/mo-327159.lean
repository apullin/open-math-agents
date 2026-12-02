import OMAStatements.S_mo_327159

-- Problem: mo-327159
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_327159.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂
  simp only [Complex.ext_iff, sq, Complex.mul_re, Complex.mul_im]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
