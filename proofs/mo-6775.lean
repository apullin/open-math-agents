import OMAStatements.S_mo_6775

-- Problem: mo-6775
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Square-zero example from the comment to MathOverflow 6775 cited in the statement.
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalLeftAction ZeroObject TensorProduct

noncomputable section
namespace Truncated
variable {k : Type} [Field k]
abbrev Space (k : Type) [Field k] := FGModuleCat.{0} k
abbrev Gr (k : Type) [Field k] := Discrete Bool ⥤ Space k

abbrev low (X : Gr k) := X.obj ⟨false⟩
abbrev high (X : Gr k) := X.obj ⟨true⟩
abbrev Vec (X : Gr k) := Prod (low X) (high X)

abbrev pair (A B : Space k) : Gr k := Discrete.functor (fun b => cond b B A)

variable {X Y Z W : Gr k}

def mor (f : low X →ₗ[k] low Y) (g : high X →ₗ[k] high Y) : X ⟶ Y :=
  Discrete.natTrans fun i => match i with
    | ⟨false⟩ => FGModuleCat.ofHom f
    | ⟨true⟩ => FGModuleCat.ofHom g

def iso (f : low X ≃ₗ[k] low Y) (g : high X ≃ₗ[k] high Y) : X ≅ Y :=
  Discrete.natIso fun i => match i with
    | ⟨false⟩ => f.toFGModuleCatIso
    | ⟨true⟩ => g.toFGModuleCatIso

def run (f : X ⟶ Y) : Vec X →ₗ[k] Vec Y :=
  (f.app ⟨false⟩).hom.hom.prodMap (f.app ⟨true⟩).hom.hom

lemma run_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Vec X) :
    run (f ≫ g) x = run g (run f x) := rfl
lemma run_id (x : Vec X) : run (𝟙 X) x = x := rfl

lemma extV {f g : X ⟶ Y} (h : ∀ x : Vec X, run f x = run g x) : f = g := by
  apply NatTrans.ext
  funext ⟨b⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  cases b
  · exact fun x => congrArg Prod.fst (h (x, 0))
  · exact fun x => congrArg Prod.snd (h (0, x))

abbrev T (X Y : Gr k) : Gr k := pair (FGModuleCat.of k (low X ⊗[k] low Y))
  (FGModuleCat.of k ((high X ⊗[k] low Y) × (low X ⊗[k] high Y)))

def pureT (x : Vec X) (y : Vec Y) : Vec (T X Y) :=
  (x.1 ⊗ₜ[k] y.1, x.2 ⊗ₜ[k] y.1, x.1 ⊗ₜ[k] y.2)

lemma pure_add (x : Vec X) (y z : Vec Y) :
    pureT x (y + z) = pureT x y + pureT x z := by
  simp [pureT, TensorProduct.tmul_add]
lemma add_pure (x z : Vec X) (y : Vec Y) :
    pureT (x + z) y = pureT x y + pureT z y := by
  simp [pureT, TensorProduct.add_tmul]

lemma inductionT {P : Vec (T X Y) → Prop} (v : Vec (T X Y))
    (pt : ∀ x : Vec X, ∀ y : Vec Y, P (pureT x y))
    (plus : ∀ a b, P a → P b → P (a+b)) : P v := by
  have h0 : P (0, 0, 0) := by
    simpa [pureT] using pt (0,0) (0,0)
  obtain ⟨a,b,c⟩ := v
  have ha : P (a,0,0) := by
    induction a using TensorProduct.induction_on with
    | zero => exact h0
    | tmul x y => simpa [pureT] using pt (x,0) (y,0)
    | add u w h j => simpa [Prod.mk_add_mk] using plus _ _ h j
  have hb : P (0,b,0) := by
    induction b using TensorProduct.induction_on with
    | zero => exact h0
    | tmul x y => simpa [pureT] using pt (0,x) (y,0)
    | add u w h j => simpa [Prod.mk_add_mk] using plus _ _ h j
  have hc : P (0,0,c) := by
    induction c using TensorProduct.induction_on with
    | zero => exact h0
    | tmul x y => simpa [pureT] using pt (x,0) (0,y)
    | add u w h j => simpa [Prod.mk_add_mk] using plus _ _ h j
  simpa [Prod.mk_add_mk] using plus _ _ ha (plus _ _ hb hc)

def tmap (f : X ⟶ Y) (g : Z ⟶ W) : T X Z ⟶ T Y W :=
  mor (TensorProduct.map (f.app ⟨false⟩).hom.hom (g.app ⟨false⟩).hom.hom)
    ((TensorProduct.map (f.app ⟨true⟩).hom.hom (g.app ⟨false⟩).hom.hom).prodMap
      (TensorProduct.map (f.app ⟨false⟩).hom.hom (g.app ⟨true⟩).hom.hom))

lemma run_map (f : X ⟶ Y) (g : Z ⟶ W) (x : Vec X) (z : Vec Z) :
    run (tmap f g) (pureT x z) = pureT (run f x) (run g z) := rfl

def assoc (X Y Z : Gr k) : T (T X Y) Z ≅ T X (T Y Z) :=
  iso (TensorProduct.assoc k (low X) (low Y) (low Z))
    (((TensorProduct.prodLeft k k (high X ⊗[k] low Y) (low X ⊗[k] high Y) (low Z)).prodCongr
      (TensorProduct.assoc k (low X) (low Y) (high Z))) ≪≫ₗ
      LinearEquiv.prodAssoc k _ _ _ ≪≫ₗ
      (TensorProduct.assoc k (high X) (low Y) (low Z)).prodCongr
        (((TensorProduct.assoc k (low X) (high Y) (low Z)).prodCongr
          (LinearEquiv.refl k _)) ≪≫ₗ
          (TensorProduct.prodRight k k (low X) (high Y ⊗[k] low Z) (low Y ⊗[k] high Z)).symm))

lemma run_assoc (x : Vec X) (y : Vec Y) (z : Vec Z) :
    run (assoc X Y Z).hom (pureT (pureT x y) z) = pureT x (pureT y z) := by
  exact Prod.ext rfl (Prod.ext rfl (TensorProduct.prodRight_symm_tmul k k _ _ _
    x.1 (y.2 ⊗ₜ[k] z.1) (y.1 ⊗ₜ[k] z.2)))

lemma run_inv (x : Vec X) (y : Vec Y) (z : Vec Z) :
    run (assoc X Y Z).inv (pureT x (pureT y z)) = pureT (pureT x y) z := by
  rw [← run_assoc, ← run_comp, Iso.hom_inv_id, run_id]

def swap (X Y : Gr k) : T X Y ≅ T Y X :=
  iso (TensorProduct.comm k (low X) (low Y))
    (((TensorProduct.comm k (high X) (low Y)).prodCongr
      (TensorProduct.comm k (low X) (high Y))) ≪≫ₗ LinearEquiv.prodComm k _ _)

lemma run_swap (x : Vec X) (y : Vec Y) :
    run (swap X Y).hom (pureT x y) = pureT y x := rfl

abbrev O (k : Type) [Field k] : Space k := FGModuleCat.of k PUnit
abbrev K (k : Type) [Field k] : Space k := FGModuleCat.of k k
abbrev U (k : Type) [Field k] := pair (K k) (O k)
abbrev D (k : Type) [Field k] := pair (O k) (K k)

def left (X : Gr k) : T (U k) X ≅ X :=
  iso (TensorProduct.lid k (low X))
    (LinearEquiv.prodComm k (PUnit ⊗[k] low X) (k ⊗[k] high X) ≪≫ₗ
      LinearEquiv.prodUnique ≪≫ₗ TensorProduct.lid k (high X))
def right (X : Gr k) : T X (U k) ≅ X :=
  iso (TensorProduct.rid k (low X))
    (LinearEquiv.prodUnique (M₂ := low X ⊗[k] PUnit) ≪≫ₗ TensorProduct.rid k (high X))
lemma run_left (u : Vec (U k)) (x : Vec X) :
    run (left X).hom (pureT u x) = (u.1 : k) • x := rfl
lemma run_right (x : Vec X) (u : Vec (U k)) :
    run (right X).hom (pureT x u) = (u.1 : k) • x := rfl

lemma extT {f g : T X Y ⟶ Z}
    (h : ∀ x : Vec X, ∀ y : Vec Y, run f (pureT x y) = run g (pureT x y)) : f = g := by
  apply extV
  intro v
  induction v using inductionT with
  | pt x y => exact h x y
  | plus a b i j => rw [map_add, map_add, i, j]

lemma balance (x : Vec X) (a : k) (y : Vec Y) :
    pureT (a • x) y = pureT x (a • y) := by
  simp [pureT, TensorProduct.smul_tmul]

abbrev structureT (k : Type) [Field k] : MonoidalCategoryStruct (Gr k) where
  tensorObj := T
  tensorUnit := U k
  tensorHom := tmap
  whiskerLeft X _ _ g := tmap (𝟙 X) g
  whiskerRight f Y := tmap f (𝟙 Y)
  associator := assoc
  leftUnitor := left
  rightUnitor := right

lemma pent (W X Y Z : Gr k) :
    tmap (assoc W X Y).hom (𝟙 Z) ≫ (assoc W (T X Y) Z).hom ≫
      tmap (𝟙 W) (assoc X Y Z).hom =
    (assoc (T W X) Y Z).hom ≫ (assoc W X (T Y Z)).hom := by
  apply extT
  intro v z
  induction v using inductionT with
  | plus a b i j => simp only [add_pure, map_add, i, j]
  | pt u y =>
    induction u using inductionT with
    | plus a b i j => simp only [add_pure, map_add, i, j]
    | pt w x => simp only [run_comp, run_map, run_assoc, run_id]

lemma extL {f g : T (T X Y) Z ⟶ W}
    (h : ∀ x : Vec X, ∀ y : Vec Y, ∀ z : Vec Z,
      run f (pureT (pureT x y) z) = run g (pureT (pureT x y) z)) : f = g := by
  apply extT
  intro v z
  induction v using inductionT with
  | plus a b i j => simp only [add_pure, map_add, i, j]
  | pt x y => exact h x y z

lemma extR {f g : T X (T Y Z) ⟶ W}
    (h : ∀ x : Vec X, ∀ y : Vec Y, ∀ z : Vec Z,
      run f (pureT x (pureT y z)) = run g (pureT x (pureT y z))) : f = g := by
  apply extT
  intro x v
  induction v using inductionT with
  | plus a b i j => simp only [pure_add, map_add, i, j]
  | pt y z => exact h x y z

set_option maxHeartbeats 1600000 in
local instance mon : MonoidalCategory (Gr k) where
  toMonoidalCategoryStruct := structureT k
  tensorHom_def := by intros; apply extT; intros; rfl
  id_tensorHom_id := by intros; apply extT; intros; rfl
  tensorHom_comp_tensorHom := by intros; apply extT; intros; rfl
  whiskerLeft_id := by intros; apply extT; intros; rfl
  id_whiskerRight := by intros; apply extT; intros; rfl
  associator_naturality := by
    intros
    dsimp only [tensorHom, MonoidalCategory.associator, tensorObj, tensorUnit, structureT]
    apply extL
    intros
    simp only [run_comp, run_map, run_assoc]
  leftUnitor_naturality := by
    intros
    dsimp only [whiskerLeft, leftUnitor, tensorObj, tensorUnit, structureT]
    apply extT
    intros
    simp only [run_comp, run_map, run_left, run_id, map_smul]
  rightUnitor_naturality := by
    intros
    dsimp only [whiskerRight, rightUnitor, tensorObj, tensorUnit, structureT]
    apply extT
    intros
    simp only [run_comp, run_map, run_right, run_id, map_smul]
  pentagon := pent
  triangle := by
    intros
    dsimp only [MonoidalCategory.associator, whiskerLeft, whiskerRight, leftUnitor, rightUnitor, tensorObj, tensorUnit, structureT]
    apply extL
    intros
    simp only [run_comp, run_assoc, run_map, run_id, run_left, run_right, balance]

set_option maxHeartbeats 1000000 in
local instance sym : SymmetricCategory (Gr k) where
  braiding := swap
  braiding_naturality_left := by intros; apply extT; intros; rfl
  braiding_naturality_right := by intros; apply extT; intros; rfl
  symmetry := by intros; apply extT; intros; rfl
  hexagon_forward := by
    intros
    dsimp only [MonoidalCategory.associator, whiskerLeft, whiskerRight, tensorObj, mon, structureT]
    apply extL
    intros
    simp only [run_comp, run_assoc, run_map, run_swap, run_id]
  hexagon_reverse := by
    intros
    dsimp only [MonoidalCategory.associator, whiskerLeft, whiskerRight, tensorObj, mon, structureT]
    apply extR
    intros
    simp only [run_comp, run_inv, run_map, run_swap, run_id]

open MonoidalLeftAction in
set_option maxHeartbeats 1600000 in
local instance act : MonoidalLeftAction (Gr k) (Space k) where
  actionObj X M := low X ⊗ M
  actionHom f g := f.app ⟨false⟩ ⊗ₘ g
  actionHomLeft f M := f.app ⟨false⟩ ▷ M
  actionHomRight X _ _ g := low X ◁ g
  actionAssocIso X Y M := α_ (low X) (low Y) M
  actionUnitIso M := λ_ M
  actionHom_def f g := tensorHom_def (f.app ⟨false⟩) g
  actionHomRight_id X M := whiskerLeft_id (low X) M
  id_actionHomLeft X M := id_whiskerRight (low X) M
  actionHom_comp f g h i := (tensorHom_comp_tensorHom (f.app ⟨false⟩) h (g.app ⟨false⟩) i).symm
  actionAssocIso_hom_naturality f g h := associator_naturality (f.app ⟨false⟩) (g.app ⟨false⟩) h
  actionUnitIso_hom_naturality f := (leftUnitor_naturality f).symm
  whiskerLeft_actionHomLeft X _ _ f M := whiskerLeft_actionHomLeft (low X) (f.app ⟨false⟩) M
  whiskerRight_actionHomLeft Z f M := whiskerRight_actionHomLeft (low Z) (f.app ⟨false⟩) M
  associator_actionHom X Y Z M := pentagon (low X) (low Y) (low Z) M
  leftUnitor_actionHom X M := leftUnitor_actionHom (low X) M
  rightUnitor_actionHom X M := rightUnitor_actionHom (low X) M

open Module
local instance bipSp : HasFiniteBiproducts (Space k) := Abelian.hasFiniteBiproducts
local instance bipGr : HasFiniteBiproducts (Gr k) := Abelian.hasFiniteBiproducts

lemma dim_sum {J : Type} [Fintype J] (f : J → Space k) :
    finrank k (biproduct f : Space k) = ∑ j, finrank k (f j) := by
  let F := forget₂ (Space k) (ModuleCat k)
  let e := F.mapBiproduct f ≪≫ ModuleCat.biproductIsoPi (F.obj ∘ f)
  exact e.toLinearEquiv.finrank_eq.trans (finrank_pi_fintype k (M := fun j => (f j : Type)))

lemma dim_gr {J : Type} [Fintype J] (f : J → Gr k) (b : Bool) :
    finrank k ((biproduct f).obj ⟨b⟩) = ∑ j, finrank k ((f j).obj ⟨b⟩) := by
  let F := (evaluation (Discrete Bool) (Space k)).obj ⟨b⟩
  exact (FGModuleCat.isoToLinearEquiv (F.mapBiproduct f)).finrank_eq.trans (dim_sum (F.obj ∘ f))

lemma decomp (V : Gr k) : ∃ m n : ℕ,
    Nonempty (V ≅ biproduct (Sum.elim (fun _ : Fin m => U k) (fun _ : Fin n => D k))) := by
  let m := finrank k (low V)
  let n := finrank k (high V)
  let f := Sum.elim (fun _ : Fin m => U k) (fun _ : Fin n => D k)
  refine ⟨m,n,⟨iso (LinearEquiv.ofFinrankEq _ _ ?_) (LinearEquiv.ofFinrankEq _ _ ?_)⟩⟩
  · refine Eq.trans ?_ (dim_gr f false).symm
    rw [Fintype.sum_sum_type]
    change m = (∑ _ : Fin m, finrank k k) + ∑ _ : Fin n, finrank k PUnit
    simp [finrank_zero_of_subsingleton]
  · refine Eq.trans ?_ (dim_gr f true).symm
    rw [Fintype.sum_sum_type]
    change n = (∑ _ : Fin m, finrank k PUnit) + ∑ _ : Fin n, finrank k k
    simp [finrank_zero_of_subsingleton]

lemma decompM (V : Space k) : ∃ n : ℕ,
    Nonempty (V ≅ biproduct (fun _ : Fin n => K k)) := by
  let n := finrank k V
  let f := fun _ : Fin n => K k
  have h : finrank k V = finrank k (biproduct f : Space k) := by
    rw [dim_sum]
    change n = ∑ _ : Fin n, finrank k k
    simp
  exact ⟨n, ⟨(LinearEquiv.ofFinrankEq _ _ h).toFGModuleCatIso⟩⟩

lemma simpleK (k : Type) [Field k] : Simple (K k) := by
  let F := forget₂ (Space k) (ModuleCat k)
  haveI : Simple (F.obj (K k)) := inferInstanceAs (Simple (ModuleCat.of k k))
  exact F.simple_of_simple_obj (K k)

lemma zeroSp (V : Space k) [Subsingleton V] : IsZero V := by
  rw [IsZero.iff_id_eq_zero]
  apply FGModuleCat.hom_ext
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

lemma simpleGr (X : Gr k) (i : Discrete Bool) [Simple (X.obj i)]
    (h : ∀ j, j ≠ i → IsZero (X.obj j)) : Simple X := by
  constructor
  intro Y f hf
  have hn : f ≠ 0 ↔ f.app i ≠ 0 := by
    constructor
    · intro H he
      apply H
      apply NatTrans.ext
      funext j
      by_cases hj : j = i
      · subst j; exact he
      · exact (h j hj).eq_of_tgt _ _
    · intro H he
      subst f; exact H rfl
  rw [hn, NatTrans.isIso_iff_isIso_app, ← Simple.mono_isIso_iff_nonzero]
  refine ⟨fun g => g i, fun g j => ?_⟩
  by_cases hj : j = i
  · subst j; exact g
  have a := h j hj
  have b := IsZero.of_mono (f.app j) a
  exact ⟨⟨0, b.eq_of_src _ _, a.eq_of_src _ _⟩⟩

lemma sU (k : Type) [Field k] : Simple (U k) := by
  haveI : Simple ((U k).obj ⟨false⟩) := simpleK k
  apply simpleGr _ ⟨false⟩
  rintro ⟨_|_⟩ h
  · exact (h rfl).elim
  · exact zeroSp (O k)

lemma sD (k : Type) [Field k] : Simple (D k) := by
  haveI : Simple ((D k).obj ⟨true⟩) := simpleK k
  apply simpleGr _ ⟨true⟩
  rintro ⟨_|_⟩ h
  · exact zeroSp (O k)
  · exact (h rfl).elim

local instance st : MonoidalCategoryStruct (Gr k) := structureT k

lemma run_zero (x : Vec X) : run (0 : X ⟶ Y) x = 0 := rfl

lemma wL (X Y : Gr k) : X ◁ (0 : Y ⟶ Y) = 0 := by
  change tmap (𝟙 X) (0 : Y ⟶ Y) = 0
  apply extT
  intro x y
  rw [run_map, run_zero, run_zero]
  simp [pureT]

lemma wR (X Y Z : Gr k) : (0 : X ⟶ Y) ▷ Z = 0 := by
  change tmap (0 : X ⟶ Y) (𝟙 Z) = 0
  apply extT
  intro x y
  rw [run_map, run_zero, run_zero]
  simp [pureT]

lemma fromU (Y : Gr k) [Subsingleton (low Y)] (f : U k ⟶ Y) : f = 0 := by
  apply NatTrans.ext
  funext ⟨b⟩
  cases b
  · exact (zeroSp (low Y)).eq_of_tgt _ _
  · exact (zeroSp (O k)).eq_of_src _ _

lemma lowSub (Y : Gr k) (h : IsZero (T (D k) Y)) : Subsingleton (low Y) := by
  rw [IsZero.iff_id_eq_zero] at h
  have e (v : low Y) : v = 0 := by
    have q := congrArg (fun f : T (D k) Y ⟶ T (D k) Y =>
      run f (0, (1 : k) ⊗ₜ[k] v, 0)) h
    rw [run_id, run_zero] at q
    have r := congrArg (fun x : Vec (T (D k) Y) => TensorProduct.lid k (low Y) x.2.1) q
    simpa using r
  exact ⟨fun x y => (e x).trans (e y).symm⟩

lemma anti (Y : Gr k) : Subsingleton (low (T (D k) Y)) :=
  inferInstanceAs (Subsingleton (PUnit ⊗[k] low Y))

lemma sq (k : Type) [Field k] : IsZero (D k ⊗ D k) := by
  haveI := anti (D k)
  haveI : Subsingleton (high (T (D k) (D k))) :=
    inferInstanceAs (Subsingleton ((k ⊗[k] PUnit) × (PUnit ⊗[k] k)))
  change IsZero (T (D k) (D k))
  rw [IsZero.iff_id_eq_zero]
  apply extV
  intro v
  rw [run_id, run_zero]
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

lemma kill (V : Space k) : IsZero (D k ⊙ₗ V) := by
  haveI : Subsingleton (D k ⊙ₗ V : Space k) :=
    inferInstanceAs (Subsingleton (PUnit ⊗[k] V))
  exact zeroSp _
open scoped MonObj ModObj

section Obstruction
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {M : Type 1} [Category.{0} M] [HasZeroMorphisms M]

lemma reflect (w : ∀ X Y : C, X ◁ (0 : Y ⟶ Y) = 0)
    {A : C} [MonObj A] (E : Mod C A ≌ M) (N : Mod C A)
    (h : IsZero (E.functor.obj N)) : IsZero N.X := by
  let z : N ⟶ N := Mod.Hom.mk' 0 (by
    change _ ≫ (0 : N.X ⟶ N.X) = A ◁ (0 : N.X ⟶ N.X) ≫ _
    rw [w, comp_zero, zero_comp])
  have eq : 𝟙 N = z := E.functor.map_injective (h.eq_of_src _ _)
  exact (IsZero.iff_id_eq_zero _).mpr (congrArg (fun f : N ⟶ N => f.hom) eq)

lemma collapse (w : ∀ X Y Z : C, (0 : X ⟶ Y) ▷ Z = 0)
    {A : C} [MonObj A] (h : (η[A]) = 0) (N : Mod C A) : IsZero N.X := by
  have e := ModObj.one_smul_self A N.X
  rw [h, w, zero_comp] at e
  rw [IsZero.iff_id_eq_zero]
  rw [← (λ_ N.X).inv_hom_id, ← e, comp_zero]

lemma absurdEquiv {A : C} [MonObj A] (E : Mod C A ≌ M)
    (h : ∀ N : Mod C A, IsZero N.X) (m : M) [Simple m] : False := by
  apply Simple.not_isZero m
  rw [IsZero.iff_id_eq_zero]
  apply E.inverse.map_injective
  apply Mod.hom_ext
  exact (h _).eq_of_src _ _

lemma noPair (w : ∀ X Y Z : C, (0 : X ⟶ Y) ▷ Z = 0)
    (X : C) (hn : ¬IsZero X) (h : ∀ Y : C, ∀ f : 𝟙_ C ⟶ X ⊗ Y, f = 0) :
    ¬ ∃ Y : C, Nonempty (ExactPairing X Y) := by
  rintro ⟨Y, ⟨p⟩⟩
  have e := ExactPairing.evaluation_coevaluation X Y
  rw [h Y (η_ X Y), w, zero_comp] at e
  apply hn
  rw [IsZero.iff_id_eq_zero]
  calc
    𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
    _ = 0 := by rw [← e, zero_comp, comp_zero]

lemma obstruct [MonoidalLeftAction C M] (w : ∀ X Y : C, X ◁ (0 : Y ⟶ Y) = 0)
    (v : ∀ X Y Z : C, (0 : X ⟶ Y) ▷ Z = 0)
    (x : C) (kill : ∀ m : M, IsZero (x ⊙ₗ m))
    (test : ∀ A : C, IsZero (x ⊗ A) → ∀ f : 𝟙_ C ⟶ A, f = 0)
    (m : M) [Simple m] (A : C) [MonObj A] (act : MonoidalLeftAction C (Mod C A))
    (under : ∀ (V : C) (N : Mod C A), Nonempty ((act.actionObj V N).X ≅ V ⊗ N.X)) :
    ¬ ∃ E : Mod C A ≌ M, ∀ (V : C) (N : Mod C A),
      Nonempty (E.functor.obj (act.actionObj V N) ≅ V ⊙ₗ E.functor.obj N) := by
  rintro ⟨E, compat⟩
  let R := Mod.regular A
  obtain ⟨i⟩ := compat x R
  obtain ⟨j⟩ := under x R
  have h := reflect w E _ ((kill _).of_iso i)
  have hx : IsZero (x ⊗ A) := h.of_iso j.symm
  exact absurdEquiv E (collapse v (test A hx η[A])) m

end Obstruction

lemma distinct (k : Type) [Field k] : IsEmpty (U k ≅ D k) := by
  haveI := sU k
  haveI : Subsingleton (low (D k)) := inferInstanceAs (Subsingleton PUnit)
  constructor
  intro i
  apply Simple.not_isZero (U k)
  rw [IsZero.iff_id_eq_zero, ← i.hom_inv_id, fromU _ i.hom, zero_comp]

lemma noDual (k : Type) [Field k] : ¬ ∃ y : Gr k, Nonempty (ExactPairing (D k) y) := by
  haveI := sD k
  apply noPair wR _ (Simple.not_isZero _)
  intro Y
  haveI := anti Y
  exact fromU (T (D k) Y)

lemma test (A : Gr k) (h : IsZero (D k ⊗ A)) : ∀ f : 𝟙_ (Gr k) ⟶ A, f = 0 := by
  haveI := lowSub A h
  exact fromU _

end Truncated

open Truncated

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_6775.main := by
  intro k _
  letI : MonoidalCategory (Gr k) := Truncated.mon
  letI : MonoidalCategoryStruct (Gr k) := Truncated.st
  letI : MonoidalLeftAction (Gr k) (Space k) := Truncated.act
  letI : HasFiniteBiproducts (Space k) := bipSp
  letI : HasFiniteBiproducts (Gr k) := bipGr
  haveI := simpleK k
  refine ⟨Gr k, inferInstance, Truncated.mon, Truncated.sym, inferInstance, inferInstance, bipGr, U k, D k,
    Space k, inferInstance, inferInstance, inferInstance, bipSp, Truncated.act, K k,
    ⟨Iso.refl _⟩, sU k, sD k, distinct k, decomp, sq k, noDual k,
    simpleK k, decompM, kill, ?_⟩
  exact obstruct wL wR (D k) kill test (K k)
