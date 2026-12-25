import OMAStatements.S_mo_284023

-- Problem: mo-284023
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory OMA.S_mo_284023

noncomputable section
namespace SerreTransport

variable {k : Type*} [Field k] {C D : Type*} [Category C] [Category D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  (s : Serre k C) (t : Serre k D) (F : C ⥤ D)
  [F.IsEquivalence] [F.Additive] [F.Linear k]

def onHom (k : Type*) [Field k] [Linear k C] [Linear k D] (G : C ⥤ D)
    [G.IsEquivalence] [G.Additive] [G.Linear k] (X Y : C) :
    (X ⟶ Y) ≃ₗ[k] (G.obj X ⟶ G.obj Y) :=
  LinearEquiv.ofBijective (G.mapLinearMap k) ⟨G.map_injective, G.map_surjective⟩

-- Turn the Serre pairing around, using reflexivity of the finite Hom space.
def flipPair (X Y : C) : (Y ⟶ s.S.obj X) ≃ₗ[k] Module.Dual k (X ⟶ Y) :=
  letI := s.finite Y (s.S.obj X)
  (Module.evalEquiv k _).trans (s.dual X Y).dualMap

def testPair (X Y : C) :
    (F.obj Y ⟶ t.S.obj (F.obj X)) ≃ₗ[k] Module.Dual k (X ⟶ Y) :=
  (flipPair t (F.obj X) (F.obj Y)).trans (onHom k F X Y).dualMap

def compareHom (X Y : C) :
    (Y ⟶ s.S.obj X) ≃ₗ[k] (F.obj Y ⟶ t.S.obj (F.obj X)) :=
  (flipPair s X Y).trans (testPair t F X Y).symm

lemma pair_compare {X Y : C} (g : X ⟶ Y) (h : Y ⟶ s.S.obj X) :
    t.dual _ _ (F.map g) (compareHom s t F X Y h) = s.dual X Y g h := by
  change testPair t F X Y (compareHom s t F X Y h) g = flipPair s X Y h g
  simp only [compareHom, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

lemma test_ext {X Y : C} {u v : F.obj Y ⟶ t.S.obj (F.obj X)}
    (h : ∀ g : X ⟶ Y, t.dual _ _ (F.map g) u = t.dual _ _ (F.map g) v) : u = v :=
  (testPair t F X Y).injective (LinearMap.ext h)

-- Evaluate the comparison at the identity of S X to obtain the representing arrow.
def component (X : C) : F.obj (s.S.obj X) ⟶ t.S.obj (F.obj X) :=
  compareHom s t F X _ (𝟙 _)

lemma comp_component {X Y : C} (h : Y ⟶ s.S.obj X) :
    F.map h ≫ component s t F X = compareHom s t F X Y h := by
  apply test_ext t F
  intro g
  rw [← t.right, ← F.map_comp, component, pair_compare, pair_compare, s.right, Category.comp_id]

lemma natural {X Y : C} (f : X ⟶ Y) :
    F.map (s.S.map f) ≫ component s t F Y =
      component s t F X ≫ t.S.map (F.map f) := by
  rw [comp_component]
  apply test_ext t F
  intro g
  rw [← t.left, ← F.map_comp, component, pair_compare, pair_compare, s.left, Category.id_comp]

lemma component_iso (X : C) : IsIso (component s t F X) := by
  let e := F.objObjPreimageIso (t.S.obj (F.obj X))
  obtain ⟨h, hh⟩ := (compareHom s t F X _).surjective e.hom
  let r := e.inv ≫ F.map h
  have hr : r ≫ component s t F X = 𝟙 _ := by
    unfold r
    rw [Category.assoc, comp_component, hh, e.inv_hom_id]
  refine ⟨r, ?_, hr⟩
  obtain ⟨u, hu⟩ := F.map_surjective (component s t F X ≫ r)
  have he : u = 𝟙 _ := by
    apply (compareHom s t F X _).injective
    rw [← comp_component, hu, Category.assoc, hr, Category.comp_id]
    rfl
  rw [← hu, he, F.map_id]

def serreIso : s.S ⋙ F ≅ F ⋙ t.S :=
  letI := component_iso s t F
  NatIso.ofComponents (fun X => asIso (component s t F X)) (fun f => natural s t F f)

def twistIso [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ] (n : ℤ) :
    s.twist n ⋙ F ≅ F ⋙ t.twist n :=
  Functor.isoWhiskerLeft s.S (F.commShiftIso (-n)) ≪≫
    Functor.isoWhiskerRight (serreIso s t F) (shiftFunctor D (-n))

section Powers

variable {A B : Type*} [Category A] [Category B]
  {T : A ⥤ A} {U : B ⥤ B} {G : A ⥤ B} (e : T ⋙ G ≅ G ⋙ U)

def iter (X : A) : ∀ m : ℕ, G.obj ((pow T m).obj X) ≅ (pow U m).obj (G.obj X)
  | 0 => Iso.refl _
  | m + 1 => e.app ((pow T m).obj X) ≪≫ U.mapIso (iter X m)

lemma iter_nat {X Y : A} (f : X ⟶ Y) (a : ℕ) :
    G.map ((pow T a).map f) ≫ (iter e Y a).hom =
      (iter e X a).hom ≫ (pow U a).map (G.map f) := by
  induction a with
  | zero => simp [iter, pow]
  | succ a ih =>
    simp only [iter, pow, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    have h := e.hom.naturality ((pow T a).map f)
    simp only [Functor.comp_map] at h
    erw [← Category.assoc, h, Category.assoc, ← U.map_comp, ih, U.map_comp]
    rfl

-- Compatibility with the specific reassociation used by both products.
lemma iter_add (X : A) (b a : ℕ) :
    (iter e X (b + a)).hom ≫ (powAdd U b (G.obj X) a).hom =
      G.map (powAdd T b X a).hom ≫ (iter e ((pow T b).obj X) a).hom ≫
        (pow U a).map (iter e X b).hom := by
  induction a with
  | zero => simp [powAdd, iter, pow]
  | succ a ih =>
    simp only [iter, powAdd, pow, Functor.comp_map, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc]
    have h := e.hom.naturality (powAdd T b X a).hom
    simp only [Functor.comp_map] at h
    erw [← U.map_comp, ih, U.map_comp, U.map_comp, ← Category.assoc, ← h, Category.assoc]
    rfl

end Powers

section

variable {T : C ⥤ C} {U : D ⥤ D} {G : C ⥤ D} (e : T ⋙ G ≅ G ⋙ U)
  {L : C} {a b : ℕ}

lemma anti_product (x : (pow T a).obj L ⟶ L) (y : (pow T b).obj L ⟶ L) :
    (iter e L (b + a)).inv ≫ G.map (antiMul T x y) =
      antiMul U ((iter e L a).inv ≫ G.map x) ((iter e L b).inv ≫ G.map y) := by
  apply (iter e L (b + a)).inv_comp_eq.mpr
  unfold antiMul
  rw [← Category.assoc (iter e L (b + a)).hom, iter_add, Category.assoc, Category.assoc,
    ← Category.assoc ((pow U a).map (iter e L b).hom), ← Functor.map_comp,
    Iso.hom_inv_id_assoc, ← Category.assoc (iter e ((pow T b).obj L) a).hom,
    ← iter_nat, Category.assoc, Iso.hom_inv_id_assoc, G.map_comp, G.map_comp]

lemma can_product (x : L ⟶ (pow T a).obj L) (y : L ⟶ (pow T b).obj L) :
    G.map (canMul T x y) ≫ (iter e L (b + a)).hom =
      canMul U (G.map x ≫ (iter e L a).hom) (G.map y ≫ (iter e L b).hom) := by
  apply (cancel_mono (powAdd U b (G.obj L) a).hom).mp
  unfold canMul
  rw [Category.assoc, iter_add, ← G.map_comp_assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, G.map_comp, Category.assoc, ← Category.assoc
      (G.map ((pow T a).map y)), iter_nat, Category.assoc, ← Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

end SerreTransport
end

open SerreTransport

theorem OMA.solution : type_of% @OMA.S_mo_284023.main := by
  intro k _ C D _ _ _ _ _ _ _ _ s t F _ _ _ _
  refine ⟨⟨serreIso s t F⟩, ?_⟩
  intro n L
  let e := twistIso s t F n
  constructor
  · refine ⟨fun m => (onHom k F _ L).trans
      (Linear.homCongr k (iter e L m) (Iso.refl _)), ?_, ?_⟩
    · change (𝟙 (F.obj L) ≫ F.map (𝟙 L)) ≫ 𝟙 (F.obj L) = 𝟙 (F.obj L)
      simp
    · intro a b x y
      simp only [LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
      exact anti_product e x y
  · refine ⟨fun m => (onHom k F L _).trans
      (Linear.homCongr k (Iso.refl _) (iter e L m)), ?_, ?_⟩
    · change (𝟙 (F.obj L) ≫ F.map (𝟙 L)) ≫ 𝟙 (F.obj L) = 𝟙 (F.obj L)
      simp
    · intro a b x y
      simp only [LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
      exact can_product e x y
