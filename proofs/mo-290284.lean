import OMAStatements.S_mo_290284

-- Problem: mo-290284
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_290284 Polynomial

-- Only the terms of degrees four and five differ from the binomial expansion.
private lemma chern_expansion (d : ℤ) :
    (1 + C d * X) * chernThreefoldPoly d =
      (1 + X) ^ 5 + C (chiThreefold d - 5) * X ^ 4 - X ^ 5 := by
  unfold chernThreefoldPoly chiThreefold c3Threefold
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_290284.main := by
  refine ⟨fun n => by omega, ?_, ?_, ?_⟩
  · intro d k hk
    rw [chern_expansion, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega), add_zero, sub_zero]
  · norm_num [chiThreefold, c3Threefold]
  · norm_num [chiThreefold, c3Threefold]
