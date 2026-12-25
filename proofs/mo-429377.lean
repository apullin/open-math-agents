import OMAStatements.S_mo_429377

-- Problem: mo-429377
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory Limits Functor Opposite OMA.S_mo_429377

universe u w v z

noncomputable section
namespace Assembly

variable {A : Type u} [SmallCategory A] {B : Type z} [Category.{u} B]
  {E : Type w} [Category.{u} E] {C : Type v} [Category.{u} C]

-- Restrict the presheaf extension to B. Full faithfulness identifies the two
-- comma categories computing each pointwise Kan extension.
lemma restrictKan (i : A ⥤ B) (N : B ⥤ Aᵒᵖ ⥤ Type u) [N.Full] [N.Faithful]
    (e : i ⋙ N ≅ uliftYoneda.{u}) (F : A ⥤ E) [HasColimitsOfSize.{u,u} E] :
    ∃ T : B ⥤ E, (∀ (J : Type u) [SmallCategory J] [IsFiltered J],
      PreservesColimitsOfShape J N → PreservesColimitsOfShape J T) ∧
      ∃ a : F ≅ i ⋙ T, T.IsLeftKanExtension a.hom := by
  let U := uliftYoneda.{u} (C := A)
  let K := U.leftKanExtension F
  let a : F ≅ i ⋙ N ⋙ K := (Presheaf.isExtensionAlongULiftYoneda.{u} F).symm ≪≫
    isoWhiskerRight e.symm K ≪≫ associator i N K
  refine ⟨N ⋙ K, fun J _ _ _ => ?_, a, ?_⟩
  · unfold K U
    infer_instance
  · apply LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
      (E := LeftExtension.mk _ a.hom)
    intro X
    let W := (CostructuredArrow.post i N X).asEquivalence.trans
      (CostructuredArrow.mapNatIso e)
    let h := U.isPointwiseLeftKanExtensionLeftKanExtensionUnit F (N.obj X)
    exact IsColimit.ofIsoColimit (IsColimit.whiskerEquivalence h W)
      (Cocone.ext (Iso.refl _) (by
        intro j
        change ((U.leftKanExtensionUnit F).app j.left ≫
          K.map (e.inv.app j.left ≫ N.map j.hom)) ≫ 𝟙 _ =
          ((U.leftKanExtensionUnit F).app j.left ≫
            K.map (e.inv.app j.left) ≫ 𝟙 _) ≫ K.map (N.map j.hom)
        simp))

-- A comparison preserving filtered colimits on both sides is detected on generators.
lemma onInd {T p : Ind A ⥤ C} [PreservesFilteredColimits T] [PreservesFilteredColimits p]
    (f : T ⟶ p) (h : ∀ X, IsIso (f.app (Ind.yoneda.obj X))) : IsIso f := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro X
  let K := X.presentation.F ⋙ Ind.yoneda
  haveI : IsIso (whiskerLeft K f) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    exact fun j => h _
  exact isIso_app_coconePt_of_preservesColimit K f _
    (IsColimit.extendIso X.colimitPresentationCompYoneda.hom (colimit.isColimit K))

-- Extend only the restriction of p ⋙ R to A. After applying L, the counit
-- makes the comparison invertible on A, hence on every ind-object.
lemma liftInd [HasColimitsOfSize.{u,u} E] (L : E ⥤ C) (R : C ⥤ E)
    (adj : L ⊣ R) [R.Full] [R.Faithful] (p : Ind A ⥤ C) [PreservesFilteredColimits p] :
    ∃ T : Ind A ⥤ E, PreservesFilteredColimits T ∧ Nonempty (T ⋙ L ≅ p) := by
  haveI := adj.isLeftAdjoint
  obtain ⟨T, hT, a, ha⟩ := restrictKan Ind.yoneda (Ind.inclusion A)
    (Ind.yonedaCompInclusion ≪≫ uliftYonedaIsoYoneda.{u,u}.symm) (Ind.yoneda ⋙ p ⋙ R)
  haveI : PreservesFilteredColimits T := ⟨fun J _ _ => hT J inferInstance⟩
  let d := T.descOfIsLeftKanExtension a.hom (p ⋙ R) (𝟙 _)
  have hd : IsIso (whiskerLeft Ind.yoneda d) := by
    have he : a.hom ≫ whiskerLeft Ind.yoneda d = 𝟙 _ :=
      T.descOfIsLeftKanExtension_fac a.hom (p ⋙ R) (𝟙 _)
    haveI : IsIso (a.hom ≫ whiskerLeft Ind.yoneda d) := he.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left a.hom _
  let f : T ⋙ L ⟶ p := whiskerRight d L ≫ (associator p R L).hom ≫
    whiskerLeft p adj.counit ≫ p.rightUnitor.hom
  haveI : IsIso f := by
    apply onInd
    intro X
    haveI : IsIso (d.app (Ind.yoneda.obj X)) :=
      inferInstanceAs (IsIso ((whiskerLeft Ind.yoneda d).app X))
    dsimp [f]
    infer_instance
  exact ⟨T, inferInstance, ⟨asIso f⟩⟩

lemma criterion [HasColimitsOfSize.{u,u} E] (L : E ⥤ C) (R : C ⥤ E)
    (adj : L ⊣ R) [R.Full] [R.Faithful] (hE : CompactlyAssembled E) :
    CompactlyAssembled C ↔ ∃ s : C ⥤ E, PreservesFilteredColimits s ∧ Nonempty (s ⋙ L ≅ 𝟭 C) := by
  haveI := adj.isLeftAdjoint
  constructor
  · rintro ⟨A, _, j, p, hj, hp, ⟨e⟩⟩
    obtain ⟨T, hT, ⟨t⟩⟩ := liftInd L R adj p
    exact ⟨j ⋙ T, inferInstance, ⟨Functor.associator _ _ _ ≪≫ isoWhiskerLeft j t ≪≫ e⟩⟩
  · rintro ⟨s, hs, ⟨t⟩⟩
    obtain ⟨A, _, j, p, hj, hp, ⟨e⟩⟩ := hE
    exact ⟨A, inferInstance, s ⋙ j, p ⋙ L, inferInstance, inferInstance,
      ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (Functor.associator _ _ _ ≪≫
        isoWhiskerLeft s e ≪≫ s.rightUnitor) L ≪≫ t⟩⟩

lemma nerveIso (i : A ⥤ E) [i.Full] [i.Faithful] :
    Nonempty (i ⋙ Presheaf.restrictedULiftYoneda.{u} i ≅ yoneda) := by
  let ff := FullyFaithful.ofFullyFaithful i
  let e (X : A) : yoneda.obj X ≅ (Presheaf.restrictedULiftYoneda.{u} i).obj (i.obj X) :=
    NatIso.ofComponents (fun Y => (ff.homEquiv.trans Equiv.ulift.symm).toIso) (by
      intro Y Z f
      ext g
      exact congrArg ULift.up (i.map_comp f.unop g))
  exact ⟨(NatIso.ofComponents e (by
    intro X Y f
    ext Z g
    exact congrArg ULift.up (i.map_comp g f))).symm⟩

lemma nervePres (i : A ⥤ E) (hi : ∀ X, IsFinitelyPresentable.{u} (i.obj X)) :
    PreservesFilteredColimits (Presheaf.restrictedULiftYoneda.{u} i) := by
  constructor
  intro J _ _
  apply preservesColimitsOfShape_of_evaluation
  intro X
  haveI := hi X.unop
  exact preservesColimitsOfShape_of_natIso
    (F := coyoneda.obj (op (i.obj X.unop)))
    (NatIso.ofComponents (fun Y => Equiv.ulift.symm.toIso))

-- Density gives an invertible counit for realization and the restricted nerve.
-- Filteredness lets the nerve factor through the category of ind-objects.
lemma fromDense [HasColimitsOfSize.{u,u} E] (i : A ⥤ E) [i.Full] [i.Faithful] [i.IsDense]
    (hi : ∀ X, IsFinitelyPresentable.{u} (i.obj X))
    (hf : ∀ X, IsFiltered (CostructuredArrow i X)) : CompactlyAssembled E := by
  let N := Presheaf.restrictedULiftYoneda.{u} i
  let K := uliftYoneda.{u}.leftKanExtension i
  have adj : K ⊣ N := Presheaf.uliftYonedaAdjunction.{u} _ (uliftYoneda.leftKanExtensionUnit i)
  obtain ⟨e⟩ := nerveIso i
  haveI : PreservesFilteredColimits N := nervePres i hi
  have hN (X : E) : IsIndObject (N.obj X) := by
    haveI : IsFiltered (CostructuredArrow yoneda (N.obj X)) :=
      IsFiltered.of_equivalence ((CostructuredArrow.post i N X).asEquivalence.trans
        (CostructuredArrow.mapNatIso e))
    haveI : FinallySmall.{u} (CostructuredArrow yoneda (N.obj X)) :=
      finallySmall_of_final_of_essentiallySmall
        (CategoryOfElements.costructuredArrowYonedaEquivalence (N.obj X)).functor
    exact isIndObject_of_isFiltered_of_finallySmall _
  let j := ObjectProperty.lift _ N hN ⋙ (Ind.equivalence A).inverse
  let t : j ⋙ Ind.inclusion A ≅ N := isoWhiskerLeft (ObjectProperty.lift _ N hN)
    (isoWhiskerRight (Ind.equivalence A).counitIso (ObjectProperty.ι _))
  have hj : PreservesFilteredColimits j := by
    constructor
    intro J _ _
    haveI : PreservesColimitsOfShape J (j ⋙ Ind.inclusion A) :=
      preservesColimitsOfShape_of_natIso t.symm
    exact preservesColimitsOfShape_of_reflects_of_preserves j (Ind.inclusion A)
  haveI := adj.isLeftAdjoint
  refine ⟨A, inferInstance, j, Ind.inclusion A ⋙ K, hj, ?_,
    ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight t K ≪≫ asIso adj.counit⟩⟩
  constructor
  intro J _ _
  infer_instance

lemma locally (E : Type w) [Category.{u} E] [IsLocallyFinitelyPresentable.{u} E] :
    CompactlyAssembled E := by
  let P := ObjectProperty.isFinitelyPresentable.{u} E
  let M := (equivSmallModel.{u} P.FullSubcategory).inverse
  apply fromDense (M ⋙ P.ι)
  · exact fun X => (M.obj X).property
  · intro X
    exact IsFiltered.of_equivalence (CostructuredArrow.pre M P.ι X).asEquivalence.symm

lemma extra (L : E ⥤ C) (R : C ⥤ E) (adj : L ⊣ R) [R.Full] [R.Faithful]
    [L.IsRightAdjoint] : ∃ s : C ⥤ E, PreservesFilteredColimits s ∧
      Nonempty (s ⋙ L ≅ 𝟭 C) := by
  let a := Adjunction.ofIsRightAdjoint L
  let ff := (Adjunction.Triple.mk a adj).fullyFaithfulEquiv.symm
    (FullyFaithful.ofFullyFaithful R)
  haveI := ff.full
  haveI := ff.faithful
  exact ⟨L.leftAdjoint, inferInstance, ⟨(asIso a.unit).symm⟩⟩

abbrev Psh := Iᵒᵖ ⥤ Type

-- A map to the representable at y exists precisely when y bounds the support.
def height (P : Psh) : I := ⨆ x : I, ⨆ _ : P.obj (op x), x

lemma below (P : Psh) (x : I) (p : P.obj (op x)) : x ≤ height P :=
  le_iSup_of_le x (le_iSup_of_le p le_rfl)

def realize : Psh ⥤ I where
  obj := height
  map {P Q} f := homOfLE (iSup_le fun x => iSup_le fun t => below Q x (f.app _ t))

local instance (y : I) (t : Iᵒᵖ) : Subsingleton ((yoneda.obj y).obj t) :=
  inferInstanceAs (Subsingleton (t.unop ⟶ y))

def represent (P : Psh) (y : I) (h : height P ⟶ y) : P ⟶ yoneda.obj y where
  app X := ↾fun p => homOfLE ((below P X.unop p).trans (leOfHom h))
  naturality := by intros; ext; apply Subsingleton.elim

lemma repUnique {P : Psh} {y : I} (f g : P ⟶ yoneda.obj y) : f = g := by
  ext
  apply Subsingleton.elim

def localization : realize ⊣ yoneda :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun P y => by
      letI : Subsingleton (P ⟶ yoneda.obj y) := ⟨repUnique⟩
      exact equivOfSubsingletonOfSubsingleton (represent P y)
        (fun f => homOfLE (iSup_le fun x => iSup_le fun p => leOfHom (f.app _ p)))
    homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
    homEquiv_naturality_right := by intros; apply repUnique }

-- The section uses strict cuts, so membership can be witnessed at a finite stage
-- of a filtered diagram.
def cutAt (x : I) : Psh where
  obj t := PLift (t.unop < x)
  map f := ↾fun p => ⟨lt_of_le_of_lt (leOfHom f.unop) p.down⟩
  map_id := by intros; ext; apply Subsingleton.elim
  map_comp := by intros; ext; apply Subsingleton.elim

local instance (y : I) (t : Iᵒᵖ) : Subsingleton ((cutAt y).obj t) :=
  inferInstanceAs (Subsingleton (PLift (t.unop < y)))

def cut : I ⥤ Psh where
  obj := cutAt
  map f := {
    app := fun _ => ↾fun p => ⟨lt_of_lt_of_le p.down (leOfHom f)⟩
    naturality := by intros; ext; apply Subsingleton.elim }
  map_id := by intros; ext; apply Subsingleton.elim
  map_comp := by intros; ext; apply Subsingleton.elim

lemma cut_height (x : I) : height (cutAt x) = x := by
  apply le_antisymm
  · exact iSup_le fun y => iSup_le fun p => p.down.le
  · by_contra! h
    obtain ⟨y, hy, hy'⟩ := exists_between h
    exact hy.not_ge (below (cutAt x) y ⟨hy'⟩)

def bound {J : Type} [SmallCategory J] (F : J ⥤ I) (x : I)
    (h : ∀ j, F.obj j ≤ x) : Cocone F where
  pt := x
  ι := { app := fun j => homOfLE (h j) }

lemma cut_preserves : PreservesFilteredColimits cut := by
  constructor
  intro J _ _
  apply preservesColimitsOfShape_of_evaluation
  intro t
  constructor
  intro F
  constructor
  intro c hc
  constructor
  apply Types.FilteredColimit.isColimitOf
  · intro p
    have hp : t.unop < c.pt := p.down
    have h : ∃ j, t.unop < F.obj j := by
      by_contra! h
      exact hp.not_ge (leOfHom (hc.desc (bound F _ h)))
    obtain ⟨j, hj⟩ := h
    exact ⟨j, ⟨hj⟩, rfl⟩
  · intro j k x y _
    exact ⟨IsFiltered.max j k, IsFiltered.leftToMax j k,
      IsFiltered.rightToMax j k, rfl⟩

-- Every positive x is a filtered colimit of points strictly below x.
-- Its identity cannot factor through any of them.
lemma only_zero (x : I) (hx : IsFinitelyPresentable.{0} x) : x = 0 := by
  by_contra h
  have hbot : (⊥ : I) < x := bot_lt_iff_ne_bot.mpr h
  haveI : Nonempty (Set.Iio x) := ⟨⟨⊥, hbot⟩⟩
  let F : Set.Iio x ⥤ I := (show Monotone (fun i : Set.Iio x => i.val) from
    fun _ _ h => h).functor
  let c := bound F x (fun j => le_of_lt j.property)
  have hc : IsColimit c := by
    apply IsColimit.ofExistsUnique
    intro s
    have hle : x ≤ s.pt := by
      by_contra! hs
      obtain ⟨y, hy, hy'⟩ := exists_between hs
      exact hy.not_ge (leOfHom (s.ι.app ⟨y, hy'⟩))
    exact ⟨homOfLE hle, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨j, f, _⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 x)
  exact (not_le_of_gt j.property) (leOfHom f)

lemma inaccessible : ¬ IsFinitelyAccessibleCategory.{0} I := by
  intro h
  haveI := Cardinal.fact_isRegular_aleph0.{0}
  obtain ⟨J, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable I Cardinal.aleph0.{0}).exists_colimitsOfShape
      (⊤ : I)
  have hle : (⊤ : I) ≤ ⊥ := leOfHom (p.isColimit.desc
    (bound p.diag ⊥ (fun j => le_of_eq (only_zero _ (p.prop_diag_obj j)))))
  exact top_ne_bot (le_antisymm hle le_top)

end Assembly
end

open Assembly

theorem OMA.solution : type_of% @OMA.S_mo_429377.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ C _ L R adj _ _ hE
    exact criterion L R adj hE
  · exact locally
  · intro D _ C _ L R adj _ _
    have e := criterion L R adj (locally _)
    refine ⟨e, fun h => e.mpr (extra L R adj), fun h => ?_⟩
    exact e.mpr ⟨R, h, ⟨asIso adj.counit⟩⟩
  · refine ⟨⟨I, inferInstance, realize, yoneda, localization, inferInstance, inferInstance⟩,
      ?_, only_zero, inaccessible⟩
    apply (criterion realize yoneda localization (locally _)).mpr
    exact ⟨cut, cut_preserves, ⟨NatIso.ofComponents (fun x => eqToIso (cut_height x))⟩⟩
