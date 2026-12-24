import OMAStatements.S_mo_218087

-- Problem: mo-218087
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_218087.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ lam delta
    constructor
    · rintro rfl
      norm_num [smul_smul]
    · rintro rfl
      norm_num [smul_smul]
  · intro P _ L L' delta h h'
    rw [smul_sub, h', h, sub_self]
  · intro k
    norm_num
  · intro N
    dsimp only
    refine ⟨coeff_X_mul_zero _, ?_⟩
    rw [coeff_X_mul _ 0]
    rw [← constantCoeff_apply]
    simp only [map_prod, map_pow, map_sub, map_one]
    simp
