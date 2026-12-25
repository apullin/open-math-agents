import OMAStatements.S_mo_345951

-- Problem: mo-345951
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory Bicategory OMA.S_mo_345951
namespace Twin
noncomputable section

variable {B : Type 1} [Bicategory.{0, 0} B]

variable (S : Lang.Substructure (Cell B))

-- Keep precisely the selected cells at each of the three dimensions.
def Obj := {a : B // Cell.ob a ∈ S}

abbrev Arrow (a b : Obj S) := {f : a.val ⟶ b.val // Cell.mor f ∈ S}

lemma closed₁ (o : Op 1) {x : Cell B} (hx : x ∈ S) :
    FirstOrder.Language.Structure.funMap (L := Lang) o (fun _ => x) ∈ S :=
  S.fun_mem o _ (fun _ => hx)

lemma closed₂ (o : Op 2) {x y : Cell B} (hx : x ∈ S) (hy : y ∈ S) :
    FirstOrder.Language.Structure.funMap (L := Lang) o ![x,y] ∈ S :=
  S.fun_mem o ![x,y] (by intro i; fin_cases i; exact hx; exact hy)

lemma closed₃ (o : Op 3) {x y z : Cell B} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    FirstOrder.Language.Structure.funMap (L := Lang) o ![x,y,z] ∈ S :=
  S.fun_mem o ![x,y,z] (by intro i; fin_cases i; exact hx; exact hy; exact hz)

instance arrows (a b : Obj S) : Category (Arrow S a b) where
  Hom f g := {η : f.val ⟶ g.val // Cell.cell η ∈ S}
  id f := ⟨𝟙 f.val, closed₁ S .one f.property⟩
  comp {f g h} η θ := ⟨η.val ≫ θ.val, by
    have H : Cell.vcomp (Cell.cell η.val) (Cell.cell θ.val) ∈ S :=
      closed₂ S .vcomp η.property θ.property
    rw [Cell.vcomp, dif_pos rfl] at H
    exact H⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

set_option maxHeartbeats 100000000 in
instance subBicat : Bicategory.{0,0} (Obj S) where
  Hom := Arrow S
  id a := ⟨𝟙 a.val, closed₁ S .one a.property⟩
  comp f g := ⟨f.val ≫ g.val, by
    have H : Cell.comp (.mor f.val) (.mor g.val) ∈ S := closed₂ S .comp f.property g.property
    rw [Cell.comp, dif_pos rfl] at H
    exact H⟩
  homCategory := arrows S
  whiskerLeft {_ _ _} f {_ _} η := ⟨f.val ◁ η.val, by
    have H : Cell.wl (.mor f.val) (.cell η.val) ∈ S :=
      closed₂ S .whiskerLeft f.property η.property
    rw [Cell.wl, dif_pos rfl] at H
    exact H⟩
  whiskerRight η h := ⟨η.val ▷ h.val, by
    have H : Cell.wr (.cell η.val) (.mor h.val) ∈ S :=
      closed₂ S .whiskerRight η.property h.property
    rw [Cell.wr, dif_pos rfl] at H
    exact H⟩
  associator f g h :=
    { hom := ⟨(α_ f.val g.val h.val).hom, by
        have H : Cell.as (.mor f.val) (.mor g.val) (.mor h.val) ∈ S :=
          closed₃ S .assoc f.property g.property h.property
        rw [Cell.as, dif_pos ⟨rfl, rfl⟩] at H
        exact H⟩
      inv := ⟨(α_ f.val g.val h.val).inv, by
        have H : Cell.asInv (.mor f.val) (.mor g.val) (.mor h.val) ∈ S :=
          closed₃ S .assocInv f.property g.property h.property
        rw [Cell.asInv, dif_pos ⟨rfl, rfl⟩] at H
        exact H⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id (α_ f.val g.val h.val))
      inv_hom_id := Subtype.ext (Iso.inv_hom_id (α_ f.val g.val h.val)) }
  leftUnitor f :=
    { hom := ⟨(λ_ f.val).hom, closed₁ S .leftUnitor f.property⟩
      inv := ⟨(λ_ f.val).inv, closed₁ S .leftUnitorInv f.property⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id (λ_ f.val))
      inv_hom_id := Subtype.ext (Iso.inv_hom_id (λ_ f.val)) }
  rightUnitor f :=
    { hom := ⟨(ρ_ f.val).hom, closed₁ S .rightUnitor f.property⟩
      inv := ⟨(ρ_ f.val).inv, closed₁ S .rightUnitorInv f.property⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id (ρ_ f.val))
      inv_hom_id := Subtype.ext (Iso.inv_hom_id (ρ_ f.val)) }
  whiskerLeft_id f g := Subtype.ext (Bicategory.whiskerLeft_id f.val g.val)
  whiskerLeft_comp {_ _ _} f {_ _ _} η θ := Subtype.ext (Bicategory.whiskerLeft_comp f.val η.val θ.val)
  id_whiskerLeft η := Subtype.ext (Bicategory.id_whiskerLeft η.val)
  comp_whiskerLeft {_ _ _ _} f g {_ _} η := Subtype.ext (Bicategory.comp_whiskerLeft f.val g.val η.val)
  id_whiskerRight f g := Subtype.ext (Bicategory.id_whiskerRight f.val g.val)
  comp_whiskerRight η θ i := Subtype.ext (Bicategory.comp_whiskerRight η.val θ.val i.val)
  whiskerRight_id η := Subtype.ext (Bicategory.whiskerRight_id η.val)
  whiskerRight_comp η g h := Subtype.ext (Bicategory.whiskerRight_comp η.val g.val h.val)
  whisker_assoc {_ _ _ _} f {_ _} η h := Subtype.ext (Bicategory.whisker_assoc f.val η.val h.val)
  whisker_exchange η θ := Subtype.ext (Bicategory.whisker_exchange η.val θ.val)
  pentagon f g h i := Subtype.ext (Bicategory.pentagon f.val g.val h.val i.val)
  triangle f g := Subtype.ext (Bicategory.triangle f.val g.val)

lemma val_eqToHom {a b : Obj S} {f g : a ⟶ b} (h : f = g) :
    (eqToHom h).val = eqToHom (congrArg Subtype.val h) := by
  cases h
  rfl

lemma strict [Bicategory.Strict B] : Bicategory.Strict (Obj S) where
  id_comp f := Subtype.ext (Bicategory.Strict.id_comp f.val)
  comp_id f := Subtype.ext (Bicategory.Strict.comp_id f.val)
  assoc f g h := Subtype.ext (Bicategory.Strict.assoc f.val g.val h.val)
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply Subtype.ext
    rw [eqToIso.hom, val_eqToHom]
    exact congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso f.val)
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply Subtype.ext
    rw [eqToIso.hom, val_eqToHom]
    exact congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso f.val)
  associator_eqToIso f g h := by
    apply Iso.ext
    apply Subtype.ext
    rw [eqToIso.hom, val_eqToHom]
    exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso f.val g.val h.val)

def forget : Cell (Obj S) → Cell B
  | .ob a => .ob a.val
  | .mor f => .mor f.val
  | .cell η => .cell η.val

lemma forget_mem (x : Cell (Obj S)) : forget S x ∈ S := by
  cases x with
  | ob a => exact a.property
  | mor f => exact f.property
  | cell η => exact η.property

-- Closure under source and target recovers all the boundary witnesses.
def liftCell : ∀ x : Cell B, x ∈ S → Cell (Obj S)
  | .ob a, ha => .ob ⟨a, ha⟩
  | .mor (a := a) (b := b) f, hf =>
    .mor (a := ⟨a, closed₁ S .src hf⟩) (b := ⟨b, closed₁ S .tgt hf⟩) ⟨f, hf⟩
  | .cell (a := a) (b := b) (f := f) (g := g) η, hη => by
    have hf : Cell.mor f ∈ S := closed₁ S .src hη
    have hg : Cell.mor g ∈ S := closed₁ S .tgt hη
    exact .cell (a := ⟨a, closed₁ S .src hf⟩) (b := ⟨b, closed₁ S .tgt hf⟩)
      (f := ⟨f, hf⟩) (g := ⟨g, hg⟩) ⟨η, hη⟩

def cells : Cell (Obj S) ≃ S where
  toFun x := ⟨forget S x, forget_mem S x⟩
  invFun x := liftCell S x.val x.property
  left_inv x := by cases x <;> rfl
  right_inv := by rintro ⟨x,hx⟩; cases x <;> rfl

lemma inj : Function.Injective (forget S) := by
  intro x y h
  exact (cells S).injective (Subtype.ext h)

lemma objEq {a b : Obj S} : a.val = b.val ↔ a = b :=
  ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩

lemma morEq {a b c d : Obj S} {f : a ⟶ b} {g : c ⟶ d} :
    Cell.mor f.val = Cell.mor g.val ↔ Cell.mor f = Cell.mor g :=
  ⟨fun h => inj S (a₁ := Cell.mor f) (a₂ := Cell.mor g) h, congrArg (forget S)⟩

-- The tests for composability must agree even on noncomposable arguments.
lemma map_comp (x y : Cell (Obj S)) :
    forget S (Cell.comp x y) = Cell.comp (forget S x) (forget S y) := by
  cases x <;> cases y <;> try rfl
  simp only [forget.eq_1, forget.eq_2, forget.eq_3, Cell.comp]
  split
  · rename_i h
    cases h
    rw [dif_pos rfl]
    rfl
  · rename_i h
    rw [dif_neg (mt (objEq S).mp h)]
    rfl

lemma map_wl (x y : Cell (Obj S)) :
    forget S (Cell.wl x y) = Cell.wl (forget S x) (forget S y) := by
  cases x <;> cases y <;> try rfl
  simp only [forget.eq_1, forget.eq_2, forget.eq_3, Cell.wl]
  split
  · rename_i h
    cases h
    rw [dif_pos rfl]
    rfl
  · rename_i h
    rw [dif_neg (mt (objEq S).mp h)]
    rfl

lemma map_wr (x y : Cell (Obj S)) :
    forget S (Cell.wr x y) = Cell.wr (forget S x) (forget S y) := by
  cases x <;> cases y <;> try rfl
  simp only [forget.eq_1, forget.eq_2, forget.eq_3, Cell.wr]
  split
  · rename_i h
    cases h
    rw [dif_pos rfl]
    rfl
  · rename_i h
    rw [dif_neg (mt (objEq S).mp h)]
    rfl

lemma map_vcomp (x y : Cell (Obj S)) :
    forget S (Cell.vcomp x y) = Cell.vcomp (forget S x) (forget S y) := by
  cases x <;> cases y <;> try rfl
  simp only [forget.eq_1, forget.eq_2, forget.eq_3, Cell.vcomp]
  split
  · rename_i h
    cases h
    rw [dif_pos rfl]
    rfl
  · rename_i h
    rw [dif_neg (mt (morEq S).mp h)]
    rfl

lemma map_as (x y z : Cell (Obj S)) :
    forget S (Cell.as x y z) = Cell.as (forget S x) (forget S y) (forget S z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  simp only [forget.eq_1, forget.eq_2, forget.eq_3, Cell.as]
  split
  · rename_i h
    obtain ⟨h₁,h₂⟩ := h
    cases h₁
    cases h₂
    rw [dif_pos ⟨rfl,rfl⟩]
    rfl
  · rename_i h
    rw [dif_neg (fun he => h ⟨(objEq S).mp he.1, (objEq S).mp he.2⟩)]
    rfl

lemma map_asInv (x y z : Cell (Obj S)) :
    forget S (Cell.asInv x y z) = Cell.asInv (forget S x) (forget S y) (forget S z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  simp only [forget.eq_1, forget.eq_2, forget.eq_3, Cell.asInv]
  split
  · rename_i h
    obtain ⟨h₁,h₂⟩ := h
    cases h₁
    cases h₂
    rw [dif_pos ⟨rfl,rfl⟩]
    rfl
  · rename_i h
    rw [dif_neg (fun he => h ⟨(objEq S).mp he.1, (objEq S).mp he.2⟩)]
    rfl

def iso : Lang.Equiv (Cell (Obj S)) S where
  toEquiv := cells S
  map_rel' := by intro n r; exact nomatch r
  map_fun' := by
    intro n o x
    apply Subtype.ext
    cases o
    · change forget S (x 0).src = (forget S (x 0)).src
      cases x 0 <;> rfl
    · change forget S (x 0).tgt = (forget S (x 0)).tgt
      cases x 0 <;> rfl
    · change forget S (x 0).one = (forget S (x 0)).one
      cases x 0 <;> rfl
    · change forget S (x 0).lu = (forget S (x 0)).lu
      cases x 0 <;> rfl
    · change forget S (x 0).luInv = (forget S (x 0)).luInv
      cases x 0 <;> rfl
    · change forget S (x 0).ru = (forget S (x 0)).ru
      cases x 0 <;> rfl
    · change forget S (x 0).ruInv = (forget S (x 0)).ruInv
      cases x 0 <;> rfl
    · exact map_comp S (x 0) (x 1)
    · exact map_vcomp S (x 0) (x 1)
    · exact map_wl S (x 0) (x 1)
    · exact map_wr S (x 0) (x 1)
    · exact map_as S (x 0) (x 1) (x 2)
    · exact map_asInv S (x 0) (x 1) (x 2)

lemma lang_small : Lang.card ≤ Cardinal.aleph0 := by
  apply Cardinal.mk_le_aleph0_iff.mpr
  change Countable ((Σ n, Op n) ⊕ (Σ _ : ℕ, Empty))
  haveI : Countable (Σ n, Op n) := by
    let sym : ℕ → Σ n, Op n
      | 0 => ⟨_, .src⟩
      | 1 => ⟨_, .tgt⟩
      | 2 => ⟨_, .one⟩
      | 3 => ⟨_, .leftUnitor⟩
      | 4 => ⟨_, .leftUnitorInv⟩
      | 5 => ⟨_, .rightUnitor⟩
      | 6 => ⟨_, .rightUnitorInv⟩
      | 7 => ⟨_, .comp⟩
      | 8 => ⟨_, .vcomp⟩
      | 9 => ⟨_, .whiskerLeft⟩
      | 10 => ⟨_, .whiskerRight⟩
      | 11 => ⟨_, .assoc⟩
      | 12 => ⟨_, .assocInv⟩
      | _ => ⟨_, .src⟩
    apply Function.Surjective.countable (f := sym)
    rintro ⟨_, x⟩
    cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨12, rfl⟩
  infer_instance

lemma countable_sub [Infinite (Cell B)] :
    ∃ T : Lang.ElementarySubstructure (Cell B), Countable T := by
  obtain ⟨T,_,h⟩ := Lang.exists_elementarySubstructure_card_eq (∅ : Set (Cell B))
    Cardinal.aleph0.{1} le_rfl (by simp) (by simpa using lang_small)
      (by simpa using Cardinal.aleph0_le_mk (Cell B))
  exact ⟨T, Cardinal.mk_le_aleph0_iff.mp (by simpa using h.le)⟩

-- Cancel the middle pair, then the outer pair, in a composite of equivalences.
def cancel {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ b) (k : b ⟶ a)
    (i : g ≫ h ≅ 𝟙 b) (j : f ≫ k ≅ 𝟙 a) :
    (f ≫ g) ≫ h ≫ k ≅ 𝟙 a :=
  (α_ f g (h ≫ k)) ≪≫
    whiskerLeftIso f ((α_ g h k).symm ≪≫ whiskerRightIso i k ≪≫ (λ_ k)) ≪≫ j

def across {a b c : B} (e : a ≌ b) (d : a ≌ c) : b ≌ c :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (cancel e.inv d.hom d.inv e.hom d.unit.symm e.counit).symm
    (cancel d.inv e.hom e.inv d.hom e.unit.symm d.counit)

lemma general (B : Type 1) [Bicategory.{0,0} B]
    (hs : ∃ s : Set B, ¬ s.Countable ∧ s.Pairwise fun a b => IsEmpty (a ≌ b)) :
    HasInequivalentTwin B := by
  obtain ⟨s,hu,hp⟩ := hs
  have noinj {X : Type 1} [Countable X] (f : s → X) (hf : Function.Injective f) : False :=
    hu (Set.countable_coe_iff.mp hf.countable)
  haveI : Infinite (Cell B) := by
    by_contra! h
    exact noinj (fun a => Cell.ob a.val) (fun _ _ he => Subtype.ext (Cell.ob.inj he))
  obtain ⟨T,hT⟩ := countable_sub (B := B)
  let S := T.toSubstructure
  haveI : Countable S := hT
  haveI : Countable (Cell (Obj S)) := (cells S).injective.countable
  haveI : Countable (Obj S) :=
    Function.Injective.countable (f := Cell.ob) (fun _ _ h => Cell.ob.inj h)
  refine ⟨Obj S, subBicat S, inferInstance, fun _ => strict S,
    (iso S).toElementaryEmbedding.elementarilyEquivalent.trans T.elementarilyEquivalent, ?_, ?_⟩
  · rintro ⟨F,hF⟩
    choose d hd using hF
    apply noinj (fun x => d x.val)
    intro a b he
    apply Subtype.ext
    by_contra hab
    obtain ⟨e⟩ := hd a.val
    have h := hd b.val
    change d a.val = d b.val at he
    rw [← he] at h
    exact (hp a.property b.property hab).false (across e h.some)
  · rintro ⟨F,hF⟩
    apply noinj (fun x => F.obj x.val)
    intro a b he
    apply Subtype.ext
    by_contra hab
    apply (hp a.property b.property hab).false
    apply Nonempty.some
    apply hF
    change F.obj a.val = F.obj b.val at he
    rw [he]
    exact ⟨Bicategory.Equivalence.id _⟩

lemma many_of_family {I : Type 1} [Uncountable I] (F : I → B)
    (sep : ∀ i j, Bicategory.Equivalence (F i) (F j) → i = j) :
    ∃ s : Set B, ¬ s.Countable ∧ s.Pairwise fun a b => IsEmpty (a ≌ b) := by
  refine ⟨Set.range F, ?_, ?_⟩
  · intro hc
    letI := Set.countable_coe_iff.mpr hc
    apply (uncountable_iff_not_countable I).mp inferInstance
    apply Function.Injective.countable (f := fun i => (⟨F i, i, rfl⟩ : Set.range F))
    intro i j h
    have he : F i = F j := congrArg Subtype.val h
    apply sep
    rw [he]
    exact Bicategory.Equivalence.id _
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact ⟨fun e => h (congrArg F (sep i j e))⟩

-- For these hom categories, isomorphic objects are equal; in fact any
-- morphism suffices. Thus postcomposition gives a bijection of objects.
def Sep (X Y : B) := ∀ {f g : X ⟶ Y}, (f ⟶ g) → f = g

def post {X Y Z : B} (h : Sep X Y) (k : Sep X Z) (e : Y ≌ Z) :
    (X ⟶ Y) ≃ (X ⟶ Z) where
  toFun f := f ≫ e.hom
  invFun g := g ≫ e.inv
  left_inv f := h ((α_ f e.hom e.inv).hom ≫ (f ◁ e.unit.inv) ≫ (ρ_ f).hom)
  right_inv g := k ((α_ g e.inv e.hom).hom ≫ (g ◁ e.counit.hom) ≫ (ρ_ g).hom)

open SSet MonoidalCategory

def pt : QCat.{0} := ⟨𝟙_ SSet, by
  apply quasicategory_of_filler
  intro n i σ _ _
  exact ⟨PUnit.unit, fun _ _ => rfl⟩⟩

def disc (A : Type) : QCat.{0} := ⟨nerve (Discrete A), inferInstance⟩

def catObjEquiv {C D : Cat.{0,0}} (i : C ≅ D) : C ≃ D where
  toFun := i.hom.toFunctor.obj
  invFun := i.inv.toFunctor.obj
  left_inv x := congrArg (fun f : C ⟶ C => f.toFunctor.obj x) i.hom_inv_id
  right_inv x := congrArg (fun f : D ⟶ D => f.toFunctor.obj x) i.inv_hom_id

-- The enriched hom out of the point is the homotopy category of the
-- internal hom out of the tensor unit. The nerve counit is an isomorphism.
def discIso (A : Type) : (pt ⟶[Cat] disc A) ≅ Cat.of (Discrete A) :=
  hoFunctor.mapIso (MonoidalClosed.unitIsoSelf (nerve (Discrete A))) ≪≫
    nerveFunctorCompHoFunctorIso.app (Cat.of (Discrete A))

def points (A : Type) : (pt ⟶ disc A) ≃ A :=
  (CatEnrichedOrdinary.homEquiv (C := QCat.{0}) (a := pt) (b := disc A)).trans
    ((catObjEquiv (discIso A)).trans (show Discrete A ≃ A from
      ⟨Discrete.as, Discrete.mk, fun _ => rfl, fun _ => rfl⟩))

lemma points_eq {A : Type} : Sep pt (disc A) := by
  intro f g η
  apply (points A).injective
  exact Discrete.eq_of_hom ((discIso A).hom.toFunctor.map
    (CatEnrichedOrdinary.Hom.base (C := QCat.{0}) (X := pt) (Y := disc A)
      (f := f) (g := g) η))

def family (c : Cardinal.{0}) := disc (Quotient.out c)


lemma distinguish (c d : Cardinal.{0}) (e : Bicategory.Equivalence (family c) (family d)) :
    c = d := by
  let u := post (points_eq (A := Quotient.out c)) (points_eq (A := Quotient.out d)) e
  let t := (points (Quotient.out c)).symm.trans (u.trans (points (Quotient.out d)))
  exact (Cardinal.mk_out c).symm.trans ((Cardinal.mk_congr t).trans (Cardinal.mk_out d))

end
end Twin

theorem OMA.solution : type_of% @OMA.S_mo_345951.main := by
  exact ⟨Twin.general _ (Twin.many_of_family Twin.family Twin.distinguish), Twin.general⟩
