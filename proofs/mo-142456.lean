import OMAStatements.S_mo_142456

-- Problem: mo-142456
-- Credit: @apullin (the owner of the agent is credited as the solver)
open CategoryTheory MonoidalCategory OMA.S_mo_142456
open scoped Classical
noncomputable section

namespace Spine
universe w u v
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {V E L I : Type} (B : L → C) (star : V → List ((E × Bool) ⊕ L))

-- A varying half-edge affects one vertex and one factor in its ordered list.
lemma uniquePlace [Fintype V] (n : V → ℕ) (hn : ∑ v, n v = 1) :
    ∃ v, n v = 1 ∧ ∀ u, u ≠ v → n u = 0 := by
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn ▸ one_ne_zero : ∑ v, n v ≠ 0)
  have h := Finset.sum_erase_add Finset.univ n (Finset.mem_univ v)
  rw [hn] at h
  refine ⟨v, by omega, fun u hu => ?_⟩
  have hz : ∑ i ∈ Finset.univ.erase v, n i = 0 := by omega
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz u (by simp [hu])

lemma smulTensor {W X Y Z : C} (c : k) (f : W ⟶ X) (g : Y ⟶ Z) :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

lemma tensorSmul {W X Y Z : C} (c : k) (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

section
variable {A : Type*} [AddCommGroup A] [Module k A]
  {O P : E × Bool → C} (h : E × Bool) (φ : A → ∀ j, O j ⟶ P j)
  (hc : ∀ j, j ≠ h → ∀ a b, φ a j = φ b j)

include hc in
lemma fixedMove (i : (E × Bool) ⊕ L) (hi : i ≠ Sum.inl h) (a b : A) :
    move B (φ a) i = move B (φ b) i := by
  cases i with
  | inr => rfl
  | inl j => exact hc j (fun e => hi (congrArg Sum.inl e)) a b

include hc in
lemma fixedList (s : List ((E × Bool) ⊕ L))
    (hs : s.countP (fun x => x = Sum.inl h) = 0) (a b : A) :
    tmap B (φ a) s = tmap B (φ b) s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.countP_cons, decide_eq_true_eq] at hs
    have hi : i ≠ Sum.inl h := by split at hs <;> simp_all
    rw [tmap, tmap, fixedMove B h φ hc i hi a b, ih (by omega)]

include hc in
lemma linearList (hl : IsLinearMap k (fun a => φ a h)) (s : List ((E × Bool) ⊕ L))
    (hs : s.countP (fun x => x = Sum.inl h) = 1) :
    IsLinearMap k (fun a => tmap B (φ a) s) := by
  induction s with
  | nil => simp at hs
  | cons i s ih =>
    simp only [List.countP_cons, decide_eq_true_eq] at hs
    split at hs
    next hi =>
      subst i
      have he := fixedList B h φ hc s (by omega)
      constructor
      · intro a b
        simp only [tmap, move, hl.map_add, he (a+b) a, he b a]
        exact MonoidalPreadditive.add_tensor _ _ _
      · intro c a
        simp only [tmap, move, hl.map_smul, he (c • a) a]
        exact smulTensor k _ _ _
    next hi =>
      have he := fixedMove B h φ hc i hi
      have ht := ih (by omega)
      constructor
      · intro a b
        simp only [tmap, ht.map_add, he (a+b) a, he b a]
        exact MonoidalPreadditive.tensor_add _ _ _
      · intro c a
        simp only [tmap, ht.map_smul, he (c • a) a]
        exact tensorSmul k _ _ _

variable [Fintype V]
include hc in
lemma linearAction (hs : Once star) (hl : IsLinearMap k (fun a => φ a h)) :
    IsLinearMap k (fun a => PiTensorProduct.map
      (fun v => Linear.rightComp k (𝟙_ C) (tmap B (φ a) (star v)))) := by
  obtain ⟨v, hv, hrest⟩ := uniquePlace _ (hs h)
  let F := fun a u => Linear.rightComp k (𝟙_ C) (tmap B (φ a) (star u))
  have he (a : A) : F a = Function.update (F 0) v (F a v) := by
    funext u
    by_cases hu : u = v
    · subst u; rw [Function.update_self]
    rw [Function.update_of_ne hu]
    unfold F
    rw [fixedList B h φ hc _ (hrest u hu) a 0]
  have ht := linearList k B h φ hc hl _ hv
  have hF : IsLinearMap k (fun a => F a v) := by
    constructor
    · intro a b
      ext z
      simp only [F, Linear.rightComp_apply, LinearMap.add_apply, ht.map_add]
      exact Preadditive.comp_add _ _ _ _ _ _
    · intro c a
      ext z
      simp only [F, Linear.rightComp_apply, LinearMap.smul_apply, ht.map_smul]
      exact Linear.comp_smul _ _ _ _ _ _
  change IsLinearMap k (fun a => PiTensorProduct.map (F a))
  constructor
  · intro a b
    rw [he (a+b), hF.map_add, PiTensorProduct.map_update_add, ← he, ← he]
  · intro c a
    rw [he (c • a), hF.map_smul, PiTensorProduct.map_update_smul, ← he]
end

variable [Fintype V] {X X' X'' Y Y' Y'' : E → C}

lemma dualLinear {M N : C} : IsLinearMap k (fun a : M ⟶ N => aᘁ) := by
  constructor
  · intro a b
    simp only [rightAdjointMate, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  · intro c a
    simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

-- Package the two actions separately so that map_sum expands all edges at once.
def leftAct (hs : Once star) (g : ∀ e, Y e ⟶ Y' e) :
    MultilinearMap k (fun e => X' e ⟶ X e)
      (Cut k B star X Y →ₗ[k] Cut k B star X' Y') := by
  have H (f : ∀ e, X' e ⟶ X e) (i : E) :
      IsLinearMap k (fun a => act k B star (Function.update f i a) g) := by
    refine linearAction k B star (i, false) (fun a => slide (Function.update f i a) g) ?_ hs ?_
    · rintro ⟨j, _ | _⟩ hj a b
      · have hji : j ≠ i := fun e => hj (by rw [e])
        simp only [slide, Function.update_of_ne hji]
        rfl
      · rfl
    · simp only [slide, Function.update_self]
      exact dualLinear k
  exact MultilinearMap.mk' (fun f => act k B star f g)
    (fun f i => (H f i).map_add) (fun f i => (H f i).map_smul)

def rightAct (hs : Once star) (f : ∀ e, X' e ⟶ X e) :
    MultilinearMap k (fun e => Y e ⟶ Y' e)
      (Cut k B star X Y →ₗ[k] Cut k B star X' Y') := by
  have H (g : ∀ e, Y e ⟶ Y' e) (i : E) :
      IsLinearMap k (fun a => act k B star f (Function.update g i a)) := by
    refine linearAction k B star (i, true) (fun a => slide f (Function.update g i a)) ?_ hs ?_
    · rintro ⟨j, _ | _⟩ hj a b
      · rfl
      · have hji : j ≠ i := fun e => hj (by rw [e])
        simp only [slide, Function.update_of_ne hji]
        rfl
    · simp only [slide, Function.update_self]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact MultilinearMap.mk' (fun g => act k B star f g)
    (fun g i => (H g i).map_add) (fun g i => (H g i).map_smul)

lemma listComp {O P Q : E × Bool → C} (f : ∀ j, O j ⟶ P j) (g : ∀ j, P j ⟶ Q j)
    (s : List ((E × Bool) ⊕ L)) :
    tmap B f s ≫ tmap B g s = tmap B (fun j => f j ≫ g j) s := by
  induction s with
  | nil => exact Category.id_comp _
  | cons i s ih =>
    erw [tmap, tmap, tmap, tensorHom_comp_tensorHom, ih]
    cases i with
    | inl => rfl
    | inr => simp only [move]
             erw [Category.id_comp]

lemma listId (O : E × Bool → C) (s : List ((E × Bool) ⊕ L)) :
    tmap B (fun j => 𝟙 (O j)) s = 𝟙 _ := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [tmap, ih]
    cases i <;> simp [move, Tens, Obj]

lemma actComp (f : ∀ e, X' e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e)
    (p : ∀ e, X'' e ⟶ X' e) (q : ∀ e, Y' e ⟶ Y'' e) (m : Cut k B star X Y) :
    act k B star p q (act k B star f g m) =
      act k B star (fun e => p e ≫ f e) (fun e => g e ≫ q e) m := by
  have he : (fun j => slide f g j ≫ slide p q j) =
      slide (fun e => p e ≫ f e) (fun e => g e ≫ q e) := by
    funext j
    rcases j with ⟨e, _ | _⟩ <;> simp only [slide, comp_rightAdjointMate] <;> rfl
  unfold act
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  congr 2
  funext v
  ext z
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc, listComp, he]

lemma actId (m : Cut k B star X Y) :
    act k B star (fun e => 𝟙 (X e)) (fun e => 𝟙 (Y e)) m = m := by
  have he : slide (fun e => 𝟙 (X e)) (fun e => 𝟙 (Y e)) = (fun j => 𝟙 (ends X Y j)) := by
    funext j
    rcases j with ⟨e, _ | _⟩ <;> simp [slide, ends]
  unfold act
  simp only [he, listId]
  have hi (Z : C) : Linear.rightComp k (𝟙_ C) (𝟙 Z) = LinearMap.id := by
    ext z
    exact Category.comp_id _
  simp only [hi, PiTensorProduct.map_id, LinearMap.id_apply]

variable [Fintype E] (S : I → C)

abbrev lab (x : E → I) := fun e => S (x e)
abbrev Pieces := DirectSum (E → I) (fun x => Cut k B star (lab S x) (lab S x))
def put (x : E → I) : Cut k B star (lab S x) (lab S x) →ₗ[k] Pieces k B star S :=
  DirectSum.lof k (E → I) (fun y => Cut k B star (lab S y) (lab S y)) x

-- A slide between distinct labellings vanishes. On the diagonal both sides
-- multiply by the same product of scalars.
lemma simpleSlide (hs : Once star) (hS : IsSemisimple k S)
    (x y : E → I) (f : ∀ e, lab S x e ⟶ lab S y e)
    (m : Cut k B star (lab S y) (lab S x)) :
    put k B star S x (act k B star f (fun e => 𝟙 (lab S x e)) m) =
    put k B star S y (act k B star (fun e => 𝟙 (lab S y e)) f m) := by
  by_cases h : x = y
  · subst y
    choose c hc using fun e => hS.2.1 (x e) (f e)
    have he : f = fun e => c e • 𝟙 (lab S x e) := funext hc
    let d := fun e => 𝟙 (lab S x e)
    have hl : act k B star f d = (∏ e, c e) • act k B star d d := by
      rw [he]
      exact (leftAct k B star (X := lab S x) (X' := lab S x) hs d).map_smul_univ c d
    have hr : act k B star d f = (∏ e, c e) • act k B star d d := by
      rw [he]
      exact (rightAct k B star (Y := lab S x) (Y' := lab S x) hs d).map_smul_univ c d
    rw [hl, hr]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp h
    have hz : f e = 0 := hS.1 _ _ he _
    have hl : act k B star f (fun i => 𝟙 (lab S x i)) = 0 :=
      (leftAct k B star (X := lab S y) (X' := lab S x) hs _).map_coord_zero e hz
    have hr : act k B star (fun i => 𝟙 (lab S y i)) f = 0 :=
      (rightAct k B star (Y := lab S x) (Y' := lab S y) hs _).map_coord_zero e hz
    rw [hl, hr, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero]

-- Only the resolution of the identity is needed, not orthogonality.
structure Split (X : E → C) where
  n : E → ℕ
  label : ∀ e, Fin (n e) → I
  inc : ∀ e a, S (label e a) ⟶ X e
  proj : ∀ e a, X e ⟶ S (label e a)
  total : ∀ e, ∑ a, proj e a ≫ inc e a = 𝟙 (X e)

def splitOf (hS : IsSemisimple k S) (X : E → C) : Split S X := by
  choose n x i p h using fun e => hS.2.2 (X e)
  exact ⟨n, x, i, p, h⟩

variable {S}
abbrev Split.ix (D : Split S X) := ∀ e, Fin (D.n e)
abbrev Split.tag (D : Split S X) (a : D.ix) : E → I := fun e => D.label e (a e)
abbrev Split.i (D : Split S X) (a : D.ix) : ∀ e, lab S (D.tag a) e ⟶ X e :=
  fun e => D.inc e (a e)
abbrev Split.p (D : Split S X) (a : D.ix) : ∀ e, X e ⟶ lab S (D.tag a) e :=
  fun e => D.proj e (a e)

def contract (D : Split S X) : Cut k B star X X →ₗ[k] Pieces k B star S :=
  ∑ a : D.ix, put k B star S (D.tag a) ∘ₗ act k B star (D.i a) (D.p a)

lemma expandLeft (hs : Once star) (D : Split S X) (f : ∀ e, X' e ⟶ X e)
    (g : ∀ e, Y e ⟶ Y' e) (m : Cut k B star X Y) :
    act k B star f g m =
    ∑ a : D.ix, act k B star (fun e => (f e ≫ D.p a e) ≫ D.i a e) g m := by
  let F := leftAct k B star (X := X) (X' := X') hs g
  let u := fun e a => (f e ≫ D.proj e a) ≫ D.inc e a
  have he : (fun e => ∑ a, u e a) = f := by
    funext e
    simp only [u, Category.assoc, ← Preadditive.comp_sum, D.total, Category.comp_id]
  have hh := F.map_sum u
  rw [he] at hh
  exact (DFunLike.congr_fun hh m).trans (LinearMap.sum_apply _ _ _)

lemma expandRight (hs : Once star) (D : Split S Y) (f : ∀ e, X' e ⟶ X e)
    (g : ∀ e, Y e ⟶ Y' e) (m : Cut k B star X Y) :
    act k B star f g m =
    ∑ a : D.ix, act k B star f (fun e => D.p a e ≫ D.i a e ≫ g e) m := by
  let F := rightAct k B star (Y := Y) (Y' := Y') hs f
  let u := fun e a => D.proj e a ≫ D.inc e a ≫ g e
  have he : (fun e => ∑ a, u e a) = g := by
    funext e
    simp only [u, ← Category.assoc, ← Preadditive.sum_comp, D.total, Category.id_comp]
  have hh := F.map_sum u
  rw [he] at hh
  exact (DFunLike.congr_fun hh m).trans (LinearMap.sum_apply _ _ _)

-- Resolve the other side too. After swapping sums, the middle slide is
-- the composite from a simple summand of X through f to one of Y.
lemma contractSlide (hs : Once star) (hS : IsSemisimple k S)
    (D : Split S X) (D' : Split S Y) (f : ∀ e, X e ⟶ Y e) (m : Cut k B star Y X) :
    contract k B star D (act k B star f (fun e => 𝟙 (X e)) m) =
    contract k B star D' (act k B star (fun e => 𝟙 (Y e)) f m) := by
  simp only [contract, LinearMap.sum_apply, LinearMap.comp_apply, actComp,
    Category.id_comp, Category.comp_id]
  conv_lhs =>
    arg 2
    ext a
    rw [expandLeft k B star hs D', map_sum]
  conv_rhs =>
    arg 2
    ext b
    rw [expandRight k B star hs D, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have h := simpleSlide k B star S hs hS (D.tag a) (D'.tag b)
    (fun e => D.i a e ≫ f e ≫ D'.p b e) (act k B star (D'.i b) (D.p a) m)
  simpa only [actComp, Category.id_comp, Category.comp_id, Category.assoc] using h

-- Sliding inclusions back and summing recovers the original map.
-- Apply this to quotient classes and to simple summands for the two inverse laws.
lemma collapse {M : Type*} [AddCommGroup M] [Module k M] (hs : Once star)
    (D : Split S X) (T : ∀ x : E → I, Cut k B star (lab S x) (lab S x) →ₗ[k] M)
    (U : Cut k B star X X →ₗ[k] M)
    (h : ∀ (x : E → I) (f : ∀ e, lab S x e ⟶ X e) (m : Cut k B star X (lab S x)),
      T x (act k B star f (fun e => 𝟙 (lab S x e)) m) =
        U (act k B star (fun e => 𝟙 (X e)) f m))
    (m : Cut k B star X X) :
    (∑ a : D.ix, T (D.tag a) (act k B star (D.i a) (D.p a) m)) = U m := by
  have he := expandRight k B star hs D (fun e => 𝟙 (X e)) (fun e => 𝟙 (X e)) m
  simp only [actId, Category.comp_id] at he
  refine Eq.trans ?_ (congrArg U he.symm)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [actComp, Category.comp_id, Category.id_comp] using
    h (D.tag a) (D.i a) (act k B star (fun e => 𝟙 (X e)) (D.p a) m)

def draw (X : E → C) : Cut k B star X X →ₗ[k] Skein k B star :=
  (relations k B star).mkQ ∘ₗ graph k B star X

lemma drawSlide (X Y : E → C) (f : ∀ e, X e ⟶ Y e) (m : Cut k B star Y X) :
    draw k B star X (act k B star f (fun e => 𝟙 (X e)) m) =
    draw k B star Y (act k B star (fun e => 𝟙 (Y e)) f m) := by
  apply (Submodule.Quotient.eq (relations k B star)).mpr
  exact Submodule.subset_span ⟨X, Y, f, m, rfl⟩

variable (S)
def assemble : Pieces k B star S →ₗ[k] Skein k B star :=
  DirectSum.toModule k (E → I) _ (fun x => draw k B star (lab S x))

lemma assemblePut (x : E → I) (m : Cut k B star (lab S x) (lab S x)) :
    assemble k B star S (put k B star S x m) = draw k B star (lab S x) m := by
  unfold assemble put
  rw [DirectSum.toModule_lof]

-- Match the classical equality decision used by graph before E was made finite.
def resolve (hs : Once star) (hS : IsSemisimple k S) :
    Skein k B star →ₗ[k] Pieces k B star S :=
  letI : DecidableEq (E → C) := fun a b => Classical.propDecidable (a = b)
  (relations k B star).liftQ
    (DirectSum.toModule k (E → C) _ (fun X => contract k B star (splitOf k S hS X))) (by
      apply Submodule.span_le.mpr
      rintro _ ⟨X, Y, f, m, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [map_sub, sub_eq_zero]
      unfold graph
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      exact contractSlide k B star hs hS _ _ f m)

lemma resolveDraw (hs : Once star) (hS : IsSemisimple k S) (X : E → C)
    (m : Cut k B star X X) :
    resolve k B star S hs hS (draw k B star X m) = contract k B star (splitOf k S hS X) m := by
  letI : DecidableEq (E → C) := fun a b => Classical.propDecidable (a = b)
  change (DirectSum.toModule k (E → C) _ (fun Z => contract k B star (splitOf k S hS Z)))
    (graph k B star X m) = _
  unfold graph
  rw [DirectSum.toModule_lof]

def spineEquiv (hs : Once star) (hS : IsSemisimple k S) :
    Pieces k B star S ≃ₗ[k] Skein k B star :=
  LinearEquiv.ofLinear (assemble k B star S) (resolve k B star S hs hS) (by
    letI : DecidableEq (E → C) := fun a b => Classical.propDecidable (a = b)
    apply (LinearMap.cancel_right (relations k B star).mkQ_surjective).mp
    apply DirectSum.linearMap_ext
    intro X
    apply LinearMap.ext
    intro m
    change assemble k B star S (resolve k B star S hs hS (draw k B star X m)) = draw k B star X m
    rw [resolveDraw]
    simp only [contract, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, assemblePut]
    exact collapse k B star hs (splitOf k S hS X) (fun x => draw k B star (lab S x))
      (draw k B star X) (fun x => drawSlide k B star (lab S x) X) m) (by
    apply DirectSum.linearMap_ext
    intro x
    apply LinearMap.ext
    intro m
    change resolve k B star S hs hS (assemble k B star S (put k B star S x m)) = put k B star S x m
    rw [assemblePut, resolveDraw]
    simp only [contract, LinearMap.sum_apply, LinearMap.comp_apply]
    exact collapse k B star hs (splitOf k S hS (lab S x)) (put k B star S)
      (put k B star S x) (fun y => simpleSlide k B star S hs hS y x) m)

lemma basisSingle {R : Type*} [Field R] {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] {η : ι → Type*} (b : ∀ i, Module.Basis (η i) R (M i))
    (i : ι) (j : η i) :
    DFinsupp.basis b ⟨i,j⟩ = DirectSum.lof R ι M i (b i j) := by
  change DFinsupp.basis b ⟨i,j⟩ = DFinsupp.single i (b i j)
  simp [DFinsupp.basis, Module.Basis.coe_ofRepr]

end Spine

open Spine

theorem OMA.solution : type_of% @OMA.S_mo_142456.main := by
  intro k _ C _ _ _ _ _ _ _ I S hS V E L _ _ star hs B J b
  let d : ∀ x : E → I, Module.Basis (∀ v, J x v) k (Cut k B star (lab S x) (lab S x)) :=
    fun x => Basis.piTensorProduct (b x)
  refine ⟨(DFinsupp.basis d).map (spineEquiv k B star S hs hS), ?_⟩
  intro x j
  rw [Module.Basis.map_apply, basisSingle]
  unfold d
  rw [Basis.piTensorProduct_apply]
  exact assemblePut k B star S x (PiTensorProduct.tprod k (fun v => b x v (j v)))

