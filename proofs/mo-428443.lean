import OMAStatements.S_mo_428443

-- Problem: mo-428443
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_428443.main := by
  intro h k hh hk
  refine ⟨not_or.mpr ⟨hh.ne', hk.ne'⟩, ?_⟩
  intro N hN _ _ _
  -- In dimension two nilpotence alone forces the characteristic polynomial to be X².
  have hn : IsNilpotent N := ⟨4, hN⟩
  have hc := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
  have hs : N ^ 2 = 0 := by
    simpa [hc] using N.aeval_self_charpoly
  rw [pow_succ, hs, zero_mul]
