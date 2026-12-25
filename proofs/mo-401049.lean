import OMAStatements.S_mo_401049

-- Problem: mo-401049
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_401049.main := by
  constructor
  · intro C P X f g
    constructor
    · rintro hf ⟨p, q, hpq⟩
      obtain ⟨a, rfl⟩ := hf p
      obtain ⟨b, rfl⟩ := hf q
      exact ⟨a, b, hpq⟩
    · rintro ⟨a, b, hab⟩ hg
      exact ⟨a, b, hg.ne hab⟩
  · intro d
    by_cases hd : d < 5
    · interval_cases d <;> decide
    · have h : 4 * 3 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
