import OMAStatements.S_mo_463174

-- Problem: mo-463174
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_463174.main := by
  intro G _ _ A _
  constructor
  · intro f
    constructor
    · intro hf
      exact ⟨f 1, fun x => by simpa using hf x 1⟩
    · rintro ⟨a, ha⟩ g x
      exact (ha (x * g)).trans (ha x).symm
  · intro c
    constructor
    · intro hc
      -- Evaluate the cocycle at the identity to recover its normalized primitive.
      refine ⟨fun x => c x 1, ?_, ?_, ?_⟩
      · simpa using hc 1 1 1
      · intro g x
        simp only [hc x g 1, one_mul, add_sub_cancel_left]
      · intro d hd x
        simp only [hd x 1, one_mul, sub_add_cancel]
    · rintro ⟨b, _, hb, _⟩ g h x
      rw [hb, hb, hb, mul_assoc]
      abel
