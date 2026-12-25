import OMAStatements.S_mo_283025

-- Problem: mo-283025
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_283025.main := by
  refine ⟨⟨inferInstance, ⟨AddEquiv.refl _⟩, ?_⟩, ?_, ?_⟩
  · -- Left shift undoes right shift, but forgets the coefficient at zero.
    let r : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ) := Finsupp.mapDomain.addMonoidHom Nat.succ
    let l := (Finsupp.lcomapDomain (R := ℤ) (M := ℤ) Nat.succ Nat.succ_injective).toAddMonoidHom
    have h : Function.LeftInverse l r :=
      Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℤ) Nat.succ Nat.succ_injective
    have hn : ¬ Function.Injective l := by
      intro hi
      have he : l (Finsupp.single 0 1) = l 0 := by
        ext n
        change (Finsupp.single 0 (1 : ℤ) : ℕ →₀ ℤ) n.succ = 0
        simp
      simpa using hi he
    exact ⟨⟨r, h.injective, fun hs => hn (h.rightInverse_of_surjective hs).injective⟩,
      ⟨l, h.surjective, hn⟩⟩
  · refine ⟨AddMonoidHom.mulLeft 2, ?_, ?_⟩
    · intro x y h
      change 2 * x = 2 * y at h
      omega
    · intro hs
      obtain ⟨x, hx⟩ := hs 1
      change 2 * x = 1 at hx
      omega
  · intro A B _ _ _ e μ hs
    have hi := IsNoetherian.injective_of_surjective_endomorphism
      (e.symm.toAddMonoidHom.comp μ).toIntLinearMap (e.symm.surjective.comp hs)
    exact ⟨fun _ _ h => hi (congrArg e.symm h), hs⟩
