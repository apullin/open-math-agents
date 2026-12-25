import OMAStatements.S_mo_352176

-- Problem: mo-352176
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_352176.main := by
  intro k A V _ _ _ _ ρ v hv hs
  choose c hc using fun a => hs (ρ a v)
  have act (a : A) (w : V) : ρ a w = c a • w := by
    obtain ⟨t, rfl⟩ := hs w
    rw [map_smul, ← hc, smul_comm t (c a)]
  have inj := smul_left_injective k hv
  let ε : A →+* k :=
    { toFun := c
      map_zero' := by
        apply inj
        simp only [hc, map_zero, LinearMap.zero_apply, zero_smul]
      map_one' := by
        apply inj
        simp only [hc, map_one, Module.End.one_apply, one_smul]
      map_add' := by
        intro a b
        apply inj
        simp only [hc, map_add, LinearMap.add_apply, add_smul]
      map_mul' := by
        intro a b
        apply inj
        simp only [hc, map_mul, Module.End.mul_apply, act a, mul_smul] }
  refine ⟨ε, act, ?_⟩
  intro δ hδ
  apply RingHom.ext
  intro a
  exact inj ((hδ a v).symm.trans (act a v))
