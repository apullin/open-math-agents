import OMAStatements.S_mo_432276

-- Problem: mo-432276
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory MonoidalCategory OMA.S_mo_432276

namespace TensorModels

theorem self_braiding {k D S : Type} [CommRing k] [Category.{0} D] [Preadditive D]
    [Linear k D] {A : StrictCommAlgebra k D} [Category.{0} S] [MonoidalCategory S]
    [SymmetricCategory S] (E : SymmetricEmbedding A S) (X : S) :
    (β_ X X).hom = 𝟙 (X ⊗ X) := by
  letI := E.faithful
  apply E.functor.map_injective
  rw [E.functor.map_id, ← cancel_epi (E.μ X X).hom, E.symm]
  simp

-- Tensor expressions keep the object type small, even for an infinite ring.
inductive Word where
  | unit
  | plane
  | tensor (left right : Word)

noncomputable section
variable (k : Type) [CommRing k]

@[local simp] def eval : Word → ModuleCat.{0} k
  | .unit => 𝟙_ (ModuleCat k)
  | .plane => ModuleCat.of k (k × k)
  | .tensor X Y => eval X ⊗ eval Y

abbrev Words := InducedCategory (ModuleCat k) (eval k)

instance : MonoidalCategoryStruct (Words k) where
  tensorObj X Y := Word.tensor X Y
  whiskerLeft X _ _ f := InducedCategory.homMk (eval k X ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ eval k Y)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := Word.unit
  associator X Y Z := InducedCategory.isoMk (α_ (eval k X) (eval k Y) (eval k Z))
  leftUnitor X := InducedCategory.isoMk (λ_ (eval k X))
  rightUnitor X := InducedCategory.isoMk (ρ_ (eval k X))

@[local simp] theorem tensor_def (X Y : Words k) : X ⊗ Y = Word.tensor X Y := rfl
@[local simp] theorem unit_def : 𝟙_ (Words k) = Word.unit := rfl

instance : MonoidalCategory (Words k) :=
  Monoidal.induced (inducedFunctor (eval k))
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _ }

instance : (inducedFunctor (eval k)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

instance : MonoidalPreadditive (Words k) :=
  monoidalPreadditive_of_faithful (inducedFunctor (eval k))

instance : MonoidalLinear k (Words k) :=
  .ofFaithful k (inducedFunctor (eval k))

instance : BraidedCategory (Words k) :=
  .ofFaithful (inducedFunctor (eval k)) fun X Y =>
    InducedCategory.isoMk (β_ (eval k X) (eval k Y))

instance : (inducedFunctor (eval k)).Braided where

instance : SymmetricCategory (Words k) :=
  .ofFaithful (inducedFunctor (eval k))

end

open scoped TensorProduct

theorem plane_flip (k : Type) [CommRing k] (h : (2 : k) ≠ 0) :
    let V := ModuleCat.of k (k × k)
    (β_ V V).hom ≠ 𝟙 (V ⊗ V) := by
  intro V he
  let x : k × k := (1, 0)
  let y : k × k := (0, 1)
  have he' : y ⊗ₜ[k] x = x ⊗ₜ[k] y :=
    ConcreteCategory.congr_hom he (x ⊗ₜ[k] y)
  -- The first coordinate times the second distinguishes the two pure tensors.
  have hc := congrArg (TensorProduct.map (LinearMap.fst k k k) (LinearMap.snd k k k)) he'
  have hz := congrArg (TensorProduct.lid k k) hc
  haveI : Nontrivial k := ⟨2, 0, h⟩
  simp [x, y] at hz

theorem no_embedding (k : Type) [CommRing k] (h : (2 : k) ≠ 0)
    (D : Type) [Category.{0} D] [Preadditive D] [Linear k D] (A : StrictCommAlgebra k D) :
    IsEmpty (SymmetricEmbedding A (Words k)) := by
  refine ⟨fun E => plane_flip k h ?_⟩
  exact congrArg (fun f => (inducedFunctor (eval k)).map f)
    (self_braiding E (show Words k from Word.plane))

section
variable {C : Type 1} [Category.{0} C] (W : MorphismProperty C)
  [W.IsMultiplicative] [W.HasTwoOutOfThreeProperty] (P : ObjectProperty C)

theorem flat_localization (R : C ⥤ C) (ρ : R ⟶ 𝟭 C) (hp : ∀ X, P (R.obj X))
    (hw : ∀ X, W (ρ.app X)) : (P.ι ⋙ W.Q).IsLocalization (W.inverseImage P.ι) := by
  -- On opposite categories, replacement gives a functorial right resolution.
  let Φ : LocalizerMorphism (W.inverseImage P.ι).op W.op := ⟨P.ι.op, le_rfl⟩
  haveI : Φ.functor.Full := inferInstanceAs P.ι.op.Full
  haveI : Φ.functor.Faithful := inferInstanceAs P.ι.op.Faithful
  haveI : Φ.IsLocalizedEquivalence :=
    Φ.isLocalizedEquivalence_of_functorial_right_resolutions
      (ρ := (P.lift R hp).op) (NatTrans.op ρ) (fun X => hw X.unop) rfl
  exact (Functor.IsLocalization.op_iff _ _).mp
    (LocalizerMorphism.IsLocalizedEquivalence.isLocalization Φ W.Q.op)

end

section
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
  (W : MorphismProperty C) [W.IsMultiplicative] [W.RespectsIso]
  (P : ObjectProperty C) [P.IsMonoidal]

theorem flat_monoidal (h : ∀ X Y Z : C, P X → P Y → P Z → ∀ f : Y ⟶ Z, W f → W (X ◁ f)) :
    (W.inverseImage P.ι).IsMonoidal where
  whiskerLeft X Y Z f hf := h _ _ _ X.2 Y.2 Z.2 f.hom hf
  whiskerRight {Y Z} f hf X := by
    change W (f.hom ▷ X.obj)
    rw [← W.cancel_right_of_respectsIso _ (β_ Z.obj X.obj).hom,
      BraidedCategory.braiding_naturality_left]
    exact MorphismProperty.RespectsIso.precomp _ _ _ (h _ _ _ X.2 Y.2 Z.2 f.hom hf)

end

section
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
  (P : ObjectProperty C) [P.IsMonoidal]

theorem flat_monoid (A : C) (hA : P A) [MonObj A] [IsCommMonObj A] :
    ∃ _ : MonObj (⟨A, hA⟩ : P.FullSubcategory), IsCommMonObj (⟨A, hA⟩ : P.FullSubcategory) := by
  let B : P.FullSubcategory := ⟨A, hA⟩
  letI : MonObj B :=
    { one := ObjectProperty.homMk (MonObj.one (X := A))
      mul := ObjectProperty.homMk (MonObj.mul (X := A))
      one_mul := P.ι.map_injective (MonObj.one_mul A)
      mul_one := P.ι.map_injective (MonObj.mul_one A)
      mul_assoc := P.ι.map_injective (MonObj.mul_assoc A) }
  exact ⟨this, ⟨P.ι.map_injective (IsCommMonObj.mul_comm A)⟩⟩

end

noncomputable section

theorem symmetric_localization {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [SymmetricCategory C] (L : C ⥤ D) (W : MorphismProperty C)
    [W.IsMonoidal] [L.IsLocalization W] :
    ∃ (_ : MonoidalCategory D) (_ : SymmetricCategory D), Nonempty L.Braided := by
  let e := Iso.refl (L.obj (𝟙_ C))
  exact ⟨inferInstanceAs (MonoidalCategory (LocalizedMonoidal L W e)),
    inferInstanceAs (SymmetricCategory (LocalizedMonoidal L W e)),
    ⟨inferInstanceAs (Localization.Monoidal.toMonoidalCategory L W e).Braided⟩⟩

end

end TensorModels

open TensorModels

theorem OMA.solution : type_of% @OMA.S_mo_432276.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k D S _ _ _ _ A _ _ _ E X
    exact self_braiding E X
  · intro k _ h
    exact ⟨Words k, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, no_embedding k h⟩
  · intro C _ _ _ W _ _ _ P _ h R ρ hp hw
    haveI := flat_monoidal W P h
    haveI := flat_localization W P R ρ hp hw
    obtain ⟨M, S, ⟨B⟩⟩ := symmetric_localization (P.ι ⋙ W.Q) (W.inverseImage P.ι)
    refine ⟨M, S, B, ?_, ?_⟩
    · intro X Y
      let e (Z : C) := (Localization.isoOfHom W.Q W (ρ.app Z) (hw Z)).symm
      exact ⟨tensorIso (e X) (e Y) ≪≫ Functor.Monoidal.μIso (P.ι ⋙ W.Q)
        ⟨R.obj X, hp X⟩ ⟨R.obj Y, hp Y⟩⟩
    · intro A hA _ _
      obtain ⟨m, c⟩ := flat_monoid P A hA
      exact ⟨Functor.monObjObj (F := P.ι ⋙ W.Q) (⟨A, hA⟩ : P.FullSubcategory),
        Functor.isCommMonObj_obj (F := P.ι ⋙ W.Q) (M := (⟨A, hA⟩ : P.FullSubcategory))⟩
