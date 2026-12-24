import OMAStatements.S_mo_421021

-- Problem: mo-421021
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_421021.main := by
  intro M N _ _ f g
  constructor
  · rintro ⟨unit, fst, snd, comp⟩
    let h : M →* N :=
      { toFun := f
        map_one' := unit
        map_mul' := by intro x y; rw [comp, fst, snd] }
    refine ⟨h, ⟨fun _ => rfl, fun x y => Prod.ext (fst x y) (snd x y)⟩, ?_⟩
    intro k hk
    exact MonoidHom.ext fun x => (hk.1 x).symm
  · rintro ⟨h, ⟨hf, hg⟩, _⟩
    refine ⟨(hf 1).trans h.map_one, ?_, ?_, ?_⟩
    · intro x y
      rw [hg, hf]
    · intro x y
      rw [hg, hf]
    · intro x y
      rw [hf, hg, map_mul]
