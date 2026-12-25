import OMAStatements.S_mo_450749

-- Problem: mo-450749
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace Nearby

variable {B : Type 1} [Category.{0} B] [Abelian B] [HasDerivedCategory.{1} B]

lemma triangleStep {T U : Triangle (DerivedCategory B)} (u : T ⟶ U)
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _) (q : ℤ)
    (hp : IsIso ((homologyFunctor B q).map u.hom₂))
    (hk : IsIso ((homologyFunctor B (q + 1)).map u.hom₁))
    (hp' : IsIso ((homologyFunctor B (q + 1)).map u.hom₂)) :
    Epi ((homologyFunctor B q).map u.hom₃) ∧
      (Epi ((homologyFunctor B q).map u.hom₁) → Mono ((homologyFunctor B q).map u.hom₃)) := by
  let H := homologyFunctor B 0
  have eT := H.homologySequenceComposableArrows₅_exact T hT q (q + 1) rfl
  have eU := H.homologySequenceComposableArrows₅_exact U hU q (q + 1) rfl
  -- The six terms are the three vertices in degree q, then again in degree q + 1.
  let φ : H.homologySequenceComposableArrows₅ T q (q + 1) rfl ⟶
      H.homologySequenceComposableArrows₅ U q (q + 1) rfl :=
    ComposableArrows.homMk₅
      ((H.shift q).map u.hom₁) ((H.shift q).map u.hom₂) ((H.shift q).map u.hom₃)
      ((H.shift (q + 1)).map u.hom₁) ((H.shift (q + 1)).map u.hom₂) ((H.shift (q + 1)).map u.hom₃)
      (by simpa only [Functor.map_comp] using! congrArg (H.shift q).map u.comm₁)
      (by simpa only [Functor.map_comp] using! congrArg (H.shift q).map u.comm₂)
      (H.homologySequenceδ_naturality T U u q (q + 1) rfl).symm
      (by simpa only [Functor.map_comp] using! congrArg (H.shift (q + 1)).map u.comm₁)
      (by simpa only [Functor.map_comp] using! congrArg (H.shift (q + 1)).map u.comm₂)
  haveI : IsIso (ComposableArrows.app' φ 1) := hp
  haveI : IsIso (ComposableArrows.app' φ 3) := hk
  haveI : IsIso (ComposableArrows.app' φ 4) := hp'
  -- Overlapping four-term windows: 1–4 for epi and 0–3 for mono.
  constructor
  · exact Abelian.epi_of_epi_of_epi_of_mono'' (k := 1) (by decide) eT eU φ
      1 2 3 4 rfl rfl rfl rfl inferInstance inferInstance inferInstance
  · intro h
    exact Abelian.mono_of_epi_of_mono_of_mono'' (k := 0) (by decide) eT eU φ
      0 1 2 3 rfl rfl rfl rfl h inferInstance inferInstance

variable {Λ : Type} [CommRing Λ] [HasDerivedCategory.{1} (ModuleCat.{0} Λ)]
  {F G : DerivedCategory (ModuleCat.{0} Λ) ⥤ DerivedCategory B}
  [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]
  (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

lemma cover (M : ModuleCat.{0} Λ) :
    ∃ p : ModuleCat.of Λ (M →₀ Λ) ⟶ M, Epi p := by
  refine ⟨ModuleCat.ofHom (Finsupp.linearCombination Λ (id : M → M)), ?_⟩
  rw [ModuleCat.epi_iff_surjective]
  intro x
  refine ⟨Finsupp.single x 1, ?_⟩
  change Finsupp.linearCombination Λ (id : M → M) (Finsupp.single x 1) = x
  simp

lemma freeIso
    (hF : ∀ I : Type, PreservesColimitsOfShape (Discrete I)
      (singleFunctor (ModuleCat.{0} Λ) 0 ⋙ F))
    (hG : ∀ I : Type, PreservesColimitsOfShape (Discrete I)
      (singleFunctor (ModuleCat.{0} Λ) 0 ⋙ G))
    (h : IsIso (τ.app ((singleFunctor _ 0).obj (ModuleCat.of Λ Λ)))) (I : Type) :
    IsIso (τ.app ((singleFunctor _ 0).obj (ModuleCat.of Λ (I →₀ Λ)))) := by
  let K := Discrete.functor (fun _ : I => ModuleCat.of Λ Λ)
  let α := Functor.whiskerLeft (singleFunctor _ 0) τ
  haveI : ∀ i, IsIso ((Functor.whiskerLeft K α).app i) := fun _ => h
  haveI : IsIso (Functor.whiskerLeft K α) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit K α _ (ModuleCat.finsuppCoconeIsColimit Λ Λ I)

noncomputable def comparison (T : Triangle (DerivedCategory (ModuleCat.{0} Λ))) :
    F.mapTriangle.obj T ⟶ G.mapTriangle.obj T where
  hom₁ := τ.app _
  hom₂ := τ.app _
  hom₃ := τ.app _
  comm₁ := τ.naturality _
  comm₂ := τ.naturality _
  comm₃ := by
    change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
      (τ.app T.obj₁)⟦(1 : ℤ)⟧' = τ.app T.obj₃ ≫ G.map T.mor₃ ≫
        (G.commShiftIso (1 : ℤ)).hom.app T.obj₁
    rw [Category.assoc, NatTrans.shift_app_comm, NatTrans.naturality_assoc]

lemma descend
    (free : ∀ I : Type, IsIso (τ.app ((singleFunctor _ 0).obj (ModuleCat.of Λ (I →₀ Λ)))))
    (q : ℤ)
    (ih : ∀ M : ModuleCat.{0} Λ, IsIso ((homologyFunctor B (q + 1)).map
      (τ.app ((singleFunctor _ 0).obj M)))) :
    ∀ M : ModuleCat.{0} Λ, IsIso ((homologyFunctor B q).map
      (τ.app ((singleFunctor _ 0).obj M))) := by
  let a := fun M : ModuleCat.{0} Λ =>
    (homologyFunctor B q).map (τ.app ((singleFunctor _ 0).obj M))
  have step (M : ModuleCat.{0} Λ) :
      Epi (a M) ∧ ((∀ K, Epi (a K)) → Mono (a M)) := by
    obtain ⟨p, hp⟩ := cover M
    have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel p }
    have t := triangleStep (comparison τ hs.singleTriangle)
      (F.map_distinguished _ hs.singleTriangle_distinguished)
      (G.map_distinguished _ hs.singleTriangle_distinguished) q
      ((DerivedCategory.isIso_iff B _).mp (free M) q) (ih (kernel p)) (ih _)
    exact ⟨t.1, fun h => t.2 (h (kernel p))⟩
  -- First get epimorphisms simultaneously, so we can apply this to each kernel.
  have surj (M) : Epi (a M) := (step M).1
  intro M
  haveI : Mono (a M) := (step M).2 surj
  exact isIso_of_mono_of_epi (a M)

end Nearby

theorem OMA.solution : type_of% @OMA.S_mo_450749.main := by
  intro Λ instΛ B catB abB derΛ derB F G cf tf cg tg τ ct d hF hG zF zG h
  let P := fun q : ℤ => ∀ M : ModuleCat.{0} Λ,
    IsIso ((homologyFunctor B q).map (τ.app ((singleFunctor _ 0).obj M)))
  have above (q : ℤ) (hq : d < q) : P q :=
    fun M => (zF M q hq).isIso (zG M q hq) _
  have allDegrees (q : ℤ) : P q := by
    by_cases hq : d < q
    · exact above q hq
    refine Int.le_induction_down (m := d + 1) (motive := fun n _ => P n)
      (above _ (by omega)) ?_ q (by omega)
    intro n _ ih
    apply Nearby.descend τ (Nearby.freeIso τ hF hG h)
    rw [sub_add_cancel]
    exact ih
  have iso (M : ModuleCat.{0} Λ) : IsIso (τ.app ((singleFunctor _ 0).obj M)) :=
    (DerivedCategory.isIso_iff B _).mpr (fun q => allDegrees q M)
  refine ⟨iso, ?_⟩
  intro M q hz
  exact hz.of_iso ((homologyFunctor B q).mapIso (asIso (τ.app ((singleFunctor _ 0).obj M))))
