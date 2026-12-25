import OMAStatements.S_mo_336974

-- Problem: mo-336974
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_336974.main := by
  intro E TE L z v w u hE hTE hL h hu hz
  rw [show TE = L * E from funext h] at hTE
  have hd : w - L z * v = u * E z :=
    sub_eq_iff_eq_add.mpr (hTE.unique (hL.mul hE))
  exact ⟨hd, sub_ne_zero.mp (by rw [hd]; exact mul_ne_zero hu hz)⟩
