import OMAStatements.S_mo_321475

-- Problem: mo-321475
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_321475.main := by
  intro G A _ _
  -- Insert x as the first argument and evaluate at the identity.
  constructor
  · intro f hf
    refine ⟨fun x => f x 1, fun g x => ?_⟩
    simpa only [one_mul] using (eq_sub_iff_add_eq.mpr (hf x g 1).symm)
  · intro c hc
    refine ⟨fun h x => c x h 1, fun g h x => ?_⟩
    have e := hc x g h 1
    rw [one_mul] at e
    rw [← sub_eq_zero]
    convert e using 1
    abel
