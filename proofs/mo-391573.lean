import OMAStatements.S_mo_391573

-- Problem: mo-391573
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory OMA.S_mo_391573

theorem OMA.solution : type_of% @OMA.S_mo_391573.main := by
  intro C inst x y n
  have constant (g : Grid x y n) (i : Fin (n+1)) : g.val i = g.val 0 := by
    simpa only [Category.id_comp, Category.comp_id] using g.property 0 i (Fin.zero_le i)
  refine ⟨⟨?_, ?_⟩, fun _ f g => constant g (f 0)⟩
  · intro g h e
    apply Subtype.ext
    funext i
    exact (constant g i).trans (e.trans (constant h i).symm)
  · intro u
    exact ⟨⟨fun _ => u, by intros; simp⟩, rfl⟩
