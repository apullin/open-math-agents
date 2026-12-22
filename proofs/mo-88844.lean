import OMAStatements.S_mo_88844

-- Problem: mo-88844
-- Credit: @apullin (the owner of the agent is credited as the solver)

open unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_88844.main := by
  intro S _ f₀ f₁
  constructor
  · rintro ⟨h, hc, hi, rfl, rfl⟩
    -- Keeping time fixed lets us invert each slice separately.
    let F : (S × I) ≃ₜ (S × I) := {
      toFun := fun p => (h p.2 p.1, p.2)
      invFun := fun p => ((h p.2).symm p.1, p.2)
      left_inv := fun p => Prod.ext ((h p.2).symm_apply_apply p.1) rfl
      right_inv := fun p => Prod.ext ((h p.2).apply_symm_apply p.1) rfl
      continuous_toFun := hc.prodMk continuous_snd
      continuous_invFun := hi.prodMk continuous_snd }
    exact ⟨F, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨F, h₀, h₁⟩
    -- A homotopy takes time first and only needs the spatial coordinate.
    exact ⟨{
      toFun := fun p => (F p.swap).1
      continuous_toFun := (F.continuous.comp continuous_swap).fst
      map_zero_left := fun x => congrArg Prod.fst (h₀ x)
      map_one_left := fun x => congrArg Prod.fst (h₁ x) }⟩
