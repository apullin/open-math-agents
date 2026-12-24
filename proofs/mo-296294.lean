import OMAStatements.S_mo_296294

-- Problem: mo-296294
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_296294.main := by
  intro A _ d
  constructor
  · exact fun a => ⟨(a, 0), sub_zero a⟩
  · intro p
    change p.1 - p.2 = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · exact fun h => ⟨p.2, Prod.ext h rfl⟩
    · rintro ⟨a, rfl⟩
      rfl
