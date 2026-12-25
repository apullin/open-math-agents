import OMAStatements.S_mo_512336

-- Problem: mo-512336
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory OMA.S_mo_512336

universe v u

private theorem pd_naturality {C : Type u} [Category.{v} C]
    (H : C ⥤ AddCommGrpCat.{v}) (Coh : C → AddCommGrpCat.{v})
    (pd : ∀ X, Coh X ≅ H.obj X) {X Y : C} (f : X ⟶ Y) :
    gysin H Coh pd f ≫ (pd Y).hom = (pd X).hom ≫ H.map f := by
  simp [gysin]

private def pdIso {C : Type u} [Category.{v} C]
    (H : C ⥤ AddCommGrpCat.{v}) (Coh : C → AddCommGrpCat.{v})
    (pd : ∀ X, Coh X ≅ H.obj X) : gysinFunctor H Coh pd ≅ H :=
  NatIso.ofComponents pd (pd_naturality H Coh pd)

theorem OMA.solution : type_of% @OMA.S_mo_512336.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ H Coh pd
    exact ⟨(gysinFunctor H Coh pd).map_id, (gysinFunctor H Coh pd).map_comp⟩
  · intro C _ H₁ H₂ Coh₁ Coh₂ pd₁ pd₂
    exact ⟨Iso.homCongr (pdIso H₁ Coh₁ pd₁).symm (pdIso H₂ Coh₂ pd₂).symm,
      fun _ _ => rfl⟩
  · rintro C _ K G F ⟨rep⟩
    exact ⟨(Iso.homCongr rep.symm (Iso.refl F)).trans yonedaEquiv⟩
  · intro n m dX dY
    omega
