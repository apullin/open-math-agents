import OMAStatements.S_mo_370172

-- Problem: mo-370172
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory

namespace OMA.MO370172

variable {C D : Type*} [Category* C] [Category* D]
  {W : MorphismProperty C} {L : C ⥤ D} {A B T : C}

lemma cospanIso (h : W.IsInvertedBy L) (f : A ⟶ T) (g : B ⟶ T)
    (hf : W f) (hg : W g) :
    ∃ e : L.obj A ≅ L.obj B, e.hom ≫ L.map g = L.map f ∧ e.inv ≫ L.map f = L.map g := by
  haveI := h f hf
  haveI := h g hg
  exact ⟨asIso (L.map f) ≪≫ (asIso (L.map g)).symm, by simp, by simp⟩

lemma twoStepIso (h : W.IsInvertedBy L) (f : A ⟶ T) (g : T ⟶ B)
    (hf : W f) (hg : W g) : Nonempty (L.obj A ≅ L.obj B) := by
  haveI := h f hf
  haveI := h g hg
  exact ⟨asIso (L.map f) ≪≫ asIso (L.map g)⟩

end OMA.MO370172

open OMA.MO370172

theorem OMA.solution : type_of% @OMA.S_mo_370172.main := by
  intro C _ D _ W L h
  refine ⟨fun f g hf hg => cospanIso h f g hf hg, ?_, ?_, ?_⟩
  · intro F G η hη h₂ h₁ α X Y Z
    -- Change the inner operation first, since only F is known to preserve W.
    obtain ⟨left⟩ := twoStepIso h ((F.map (η X Y)).app Z) (η ((G.obj X).obj Y) Z)
      (h₁ _ Z (hη X Y)) (hη _ _)
    obtain ⟨right⟩ := twoStepIso h ((F.obj X).map (η Y Z)) (η X ((G.obj Y).obj Z))
      (h₂ X _ (hη Y Z)) (hη _ _)
    exact ⟨left ≪≫ L.mapIso (α X Y Z) ≪≫ right.symm⟩
  · intro F H adj
    exact adj.leftAdjoint_preservesColimits
  · intro A B T f g hf hg
    exact ⟨hg, hf, ⟨g.op⟩, ⟨f.op⟩⟩
