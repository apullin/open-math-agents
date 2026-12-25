import OMAStatements.S_mo_368397

-- Problem: mo-368397
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_368397

section
variable {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    {F G : DirectSystem I} (η : DirectHom F G)

private theorem stalk_injective (hi : LocallyInjective η) :
    Function.Injective (Stalk.map η) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain ⟨k, hik, hjk, e⟩ := Quotient.exact h
  have eq : η.app k (F.map hik x) = η.app k (F.map hjk y) :=
    (η.naturality hik x).trans (e.trans (η.naturality hjk y).symm)
  obtain ⟨l, hkl, el⟩ := hi k _ _ eq
  apply Quotient.sound
  refine ⟨l, hik.trans hkl, hjk.trans hkl, ?_⟩
  exact (F.map_comp hik hkl x).symm.trans (el.trans (F.map_comp hjk hkl y))

private theorem stalk_surjective (hs : LocallySurjective η) :
    Function.Surjective (Stalk.map η) := by
  intro a
  refine Quotient.inductionOn a ?_
  rintro ⟨i, y⟩
  obtain ⟨k, hik, x, hx⟩ := hs i y
  refine ⟨Quotient.mk (stalkSetoid F) ⟨k, x⟩, ?_⟩
  apply Quotient.sound
  exact ⟨k, le_rfl, hik, (G.map_id k (η.app k x)).trans hx⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_368397.main := by
  refine ⟨fun _ _ _ _ _ η hi hs => ⟨stalk_injective η hi, stalk_surjective η hs⟩, ?_, ?_⟩
  · intro I _ _ F G η h
    constructor
    · apply stalk_injective η
      intro i x y e
      exact ⟨i, le_rfl, congrArg (F.map (le_refl i)) ((h i).1 e)⟩
    · apply stalk_surjective η
      intro i y
      obtain ⟨x, hx⟩ := (h i).2 y
      exact ⟨i, le_rfl, x, hx.trans (G.map_id i y).symm⟩
  · intro I _ _ F idH h a
    refine Quotient.inductionOn a ?_
    rintro ⟨i, x⟩
    exact congrArg (fun y => Quotient.mk (stalkSetoid F) ⟨i, y⟩) (h i x)
