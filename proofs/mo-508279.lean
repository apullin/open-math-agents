import OMAStatements.S_mo_508279

-- Problem: mo-508279
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory Opposite OMA.S_mo_508279
open CategoryTheory.Presheaf
namespace Council
noncomputable section

-- A left adjoint extending F preserves colimits, so it is the same Kan
-- extension as the canonical one. Compare their right adjoints.
theorem localization (D : Type) [SmallCategory D] (F : D ⥤ Cat.{0, 0}) [F.Full] [F.Faithful] :
    F.IsDense ↔ ∃ (L : (Dᵒᵖ ⥤ Type) ⥤ Cat.{0, 0}) (R : Cat.{0, 0} ⥤ (Dᵒᵖ ⥤ Type)) (_ : L ⊣ R),
        R.Full ∧ R.Faithful ∧ Nonempty (yoneda ⋙ L ≅ F) := by
  constructor
  · intro h
    let L := uliftYoneda.{0}.leftKanExtension F
    exact ⟨L, restrictedULiftYoneda.{0} F,
      uliftYonedaAdjunction.{0} L (uliftYoneda.leftKanExtensionUnit F),
      inferInstance, inferInstance,
      ⟨Functor.isoWhiskerRight uliftYonedaIsoYoneda.{0,0}.symm L ≪≫
        isExtensionAlongULiftYoneda.{0} F⟩⟩
  · rintro ⟨L, R, adj, hf, hi, ⟨e⟩⟩
    let i := e.symm ≪≫ Functor.isoWhiskerRight uliftYonedaIsoYoneda.{0,0}.symm L
    letI := adj.leftAdjoint_preservesColimits.{0,0}
    letI := isLeftKanExtension_of_preservesColimits.{0} L i
    exact Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda
      ((Functor.FullyFaithful.ofFullyFaithful R).ofIso
        (adj.rightAdjointUniq (uliftYonedaAdjunction.{0} L i.hom)))

lemma fin_ext {n : ℕ} {F G : Fin n ⥤ Fin n} (h : ∀ i, F.obj i = G.obj i) : F = G :=
  CategoryTheory.Functor.ext h (by intros; apply Subsingleton.elim)

def truncRetract (n : ℕ) (h : n ≤ 2) : Retract (ord n) (ord 2) where
  i := (Fin.castLEOrderEmb (Nat.succ_le_succ h)).monotone.functor.toCatHom
  r := (show Monotone (fun i : Fin 3 => Fin.clamp i.val n) from by
    intro i j hij
    exact min_le_min_right n (show i.val ≤ j.val from hij)).functor.toCatHom
  retract := by
    apply Cat.Hom.ext
    refine fin_ext (fun i => ?_)
    exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

def squareRetract : Retract (ord 2) square where
  i := (show Fin 3 ⥤ Fin 2 × Fin 2 from {
    obj i := (Fin.clamp i.val 1, Fin.clamp (i.val - 1) 1)
    map {i j} f := by
      have h : i.val ≤ j.val := leOfHom f
      exact (homOfLE (min_le_min_right 1 h), homOfLE (min_le_min_right 1 (Nat.sub_le_sub_right h 1)))
    map_id _ := by apply Prod.ext <;> apply Subsingleton.elim
    map_comp _ _ := by apply Prod.ext <;> apply Subsingleton.elim }).toCatHom
  r := (show Fin 2 × Fin 2 ⥤ Fin 3 from {
    obj p := Fin.clamp (p.1.val + p.2.val) 2
    map {p q} f := by
      have h : p.1.val ≤ q.1.val := leOfHom f.1
      have k : p.2.val ≤ q.2.val := leOfHom f.2
      exact homOfLE (min_le_min_right 2 (Nat.add_le_add h k)) }).toCatHom
  retract := by
    apply Cat.Hom.ext
    refine fin_ext ?_
    change ∀ i : Fin 3, Fin.clamp ((Fin.clamp i.val 1).val + (Fin.clamp (i.val - 1) 1).val) 2 = i
    decide

variable {P Q : ObjectProperty Cat.{0,0}} {X Y : Cat.{0,0}}

-- Work pointwise with the transformations of the restricted nerve.
abbrev Trans (P : ObjectProperty Cat.{0,0}) (X Y : Cat.{0,0}) :=
  (nerveOf P).obj X ⟶ (nerveOf P).obj Y

def act (t : Trans P X Y) {A : Cat.{0,0}} (a : P A) (x : A ⟶ X) : A ⟶ Y :=
  (t.app (op ⟨A,a⟩) (ULift.up x)).down

lemma compat (t : Trans P X Y) {A B : Cat.{0,0}} (a : P A) (b : P B)
    (u : A ⟶ B) (x : B ⟶ X) :
    act t a (u ≫ x) = u ≫ act t b x := by
  let f : (⟨A,a⟩ : P.FullSubcategory) ⟶ ⟨B,b⟩ := ObjectProperty.homMk u
  exact congrArg ULift.down (t.naturality_apply (CD := fun X => X) f.op (ULift.up x))

lemma trans_ext {t s : Trans P X Y}
    (h : ∀ (A : Cat.{0,0}) (a : P A) (x : A ⟶ X), act t a x = act s a x) : t = s := by
  apply NatTrans.ext
  funext A
  ext x
  exact ULift.down_injective (h _ A.unop.property x.down)

lemma detect [P.ι.IsDense] {f g : X ⟶ Y}
    (h : ∀ (A : Cat.{0,0}) (_ : P A) (x : A ⟶ X), x ≫ f = x ≫ g) : f = g :=
  (nerveOf P).map_injective (trans_ext h)

def create (v : ∀ A : Cat.{0,0}, P A → (A ⟶ X) → (A ⟶ Y))
    (h : ∀ (A B : Cat.{0,0}) (a : P A) (b : P B) (u : A ⟶ B) (x : B ⟶ X),
      v A a (u ≫ x) = u ≫ v B b x) : Trans P X Y where
  app A := ↾fun x => ULift.up (v _ A.unop.property x.down)
  naturality A B f := by
    ext x
    exact ULift.down_injective (h _ _ B.unop.property A.unop.property f.unop.hom x.down)

-- Separation and realization of compatible families give faithfulness and fullness.
lemma dense_of_tests
    (sep : ∀ {X Y : Cat.{0,0}} (f g : X ⟶ Y),
      (∀ (A : Cat.{0,0}) (_ : P A) (x : A ⟶ X), x ≫ f = x ≫ g) → f = g)
    (lift : ∀ {X Y : Cat.{0,0}} (t : Trans P X Y),
      ∃ f : X ⟶ Y, ∀ (A : Cat.{0,0}) (a : P A) (x : A ⟶ X), x ≫ f = act t a x) :
    P.ι.IsDense := by
  letI : (nerveOf P).Full := ⟨fun t => by
    obtain ⟨f, h⟩ := lift t
    exact ⟨f, trans_ext h⟩⟩
  letI : (nerveOf P).Faithful := ⟨fun {X Y f g} h => sep f g
    (fun A a x => congrArg (fun t : Trans P X Y => act t a x) h)⟩
  exact Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda
    (Functor.FullyFaithful.ofFullyFaithful (nerveOf P))

theorem larger (P Q : ObjectProperty Cat.{0,0}) (pq : P ≤ Q) (hp : P.ι.IsDense) :
    Q.ι.IsDense := by
  apply dense_of_tests
  · exact fun _ _ h => detect (P := P) fun A a => h A (pq _ a)
  intro X Y t
  let s : Trans P X Y := create (fun A a => act t (pq A a))
    (fun _ _ a b => compat t (pq _ a) (pq _ b))
  obtain ⟨f, hf⟩ := (nerveOf P).map_surjective s
  refine ⟨f, fun A a x => detect (P := P) fun B b u => ?_⟩
  rw [← Category.assoc, ← compat t (pq B b) a]
  exact congrArg (fun v : Trans P X Y => act v b (u ≫ x)) hf

open Nerve

abbrev Simplex := SimplexCategory.Truncated 2
abbrev probe (A : Simplex) := ord A.obj.len

lemma edge_ext {f g : X ⟶ Y} (h : ∀ (A : Simplex) (x : probe A ⟶ X), x ≫ f = x ≫ g) :
    f = g := by
  apply nerveFunctor₂.{0,0}.map_injective
  apply NatTrans.ext
  funext A
  ext x
  exact congrArg Cat.Hom.toFunctor (h A.unop (Functor.toCatHom x))

variable {C : Cat.{0,0}} (c : P C) (r : Retract (ord 2) C)

def test (r : Retract (ord 2) C) (A : Simplex) : Retract (probe A) C :=
  (truncRetract A.obj.len A.property).trans r

-- Extend the family to each truncated simplex using its chosen splitting.
-- Naturality follows by lifting a map of simplices to an endomorphism of C.
def onSimplex (t : Trans P X Y) (A : Simplex) (x : probe A ⟶ X) : probe A ⟶ Y :=
  (test r A).i ≫ act t c ((test r A).r ≫ x)

lemma simple_nat (t : Trans P X Y) (A B : Simplex) (u : probe A ⟶ probe B) (x : probe B ⟶ X) :
    onSimplex c r t A (u ≫ x) = u ≫ onSimplex c r t B x := by
  have e := compat t c c ((test r A).r ≫ u ≫ (test r B).i) ((test r B).r ≫ x)
  simp only [Category.assoc, Retract.retract_assoc] at e
  simp only [onSimplex, e, Category.assoc, Retract.retract_assoc]

def onNerve (t : Trans P X Y) : nerveFunctor₂.obj X ⟶ nerveFunctor₂.obj Y where
  app A := ↾fun x => (onSimplex c r t A.unop (Functor.toCatHom x)).toFunctor
  naturality A B f := by
    ext x
    exact congrArg Cat.Hom.toFunctor
      (simple_nat c r t B.unop A.unop (SimplexCategory.toCat.map f.unop.hom) (Functor.toCatHom x))

theorem contains_retract (P : ObjectProperty Cat.{0,0})
    (h : ∃ C, P C ∧ Nonempty (Retract (ord 2) C)) : P.ι.IsDense := by
  obtain ⟨C, c, ⟨r⟩⟩ := h
  apply dense_of_tests
  · intro X Y f g e
    apply edge_ext
    intro A x
    simpa using congrArg (fun z => (test r A).i ≫ z) (e C c ((test r A).r ≫ x))
  intro X Y t
  -- Fullness reconstructs the functor; edge_ext checks it on every probe.
  obtain ⟨f, hf⟩ := nerveFunctor₂.map_surjective (onNerve c r t)
  have agree (A : Simplex) (x : probe A ⟶ X) : x ≫ f = onSimplex c r t A x := by
    apply Cat.Hom.ext
    exact ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app hf (op A)) x.toFunctor
  refine ⟨f, fun B b y => edge_ext fun A x => ?_⟩
  rw [← Category.assoc, agree, onSimplex, ← Category.assoc (test r A).r,
    compat t c b, Category.assoc (test r A).r, Retract.retract_assoc]

theorem contains_square (P : ObjectProperty Cat.{0,0}) (h : P (ord 2) ∨ P square) :
    P.ι.IsDense := by
  apply contains_retract
  rcases h with h | h
  · exact ⟨_, h, ⟨Retract.refl _⟩⟩
  · exact ⟨_, h, ⟨squareRetract⟩⟩

lemma short_chain (n : ℕ) (hn : n ≤ 1) : NoChain (ord n) := by
  intro x y z f g
  change Fin (n+1) at x y z
  have h : x ≤ y := leOfHom f
  have k : y ≤ z := leOfHom g
  change (x = y ∨ y = z)
  omega

-- Only the long edge gets weight one. On a NoChain source at least one
-- step in each composable pair has weight zero and repeats a vertex.
def weight (i j : Fin 3) : Multiplicative ℕ :=
  Multiplicative.ofAdd (if i = 0 ∧ j = 2 then 1 else 0)

lemma weight_self (i : Fin 3) : weight i i = 1 := by
  fin_cases i <;> rfl

def label {A : Cat.{0,0}} (a : NoChain A) (x : A ⟶ ord 2) : A ⟶ natCat :=
  let F : A ⥤ Fin 3 := x.toFunctor
  (show A ⥤ SingleObj (Multiplicative ℕ) from {
    obj _ := SingleObj.star _
    map {i j} _ := weight (F.obj i) (F.obj j)
    map_id i := weight_self _
    map_comp {i j k} f g := by
      change weight _ _ = weight _ _ * weight _ _
      rcases a i j k f g with rfl | rfl
      · rw [weight_self, mul_one]
      · rw [weight_self, one_mul] }).toCatHom

def obstruction (h : ∀ A, P A → NoChain A) : Trans P (ord 2) natCat :=
  create (fun A a => label (h A a)) (fun _ _ _ _ _ _ => rfl)

def edge (i j : Fin 3) (h : i ≤ j) : ord 1 ⟶ ord 2 :=
  (ComposableArrows.mk₁ (homOfLE h)).toCatHom

lemma impossible (f : ord 2 ⟶ natCat)
    (hf : ∀ x : ord 1 ⟶ ord 2, x ≫ f = label (short_chain 1 le_rfl) x) : False := by
  let F : Fin 3 ⥤ SingleObj (Multiplicative ℕ) := f.toFunctor
  have e (i j : Fin 3) (h : i ≤ j) :
      F.map (homOfLE h) = weight i j := by
    exact congrArg (fun k : ord 1 ⟶ natCat =>
      ((show Fin 2 ⥤ SingleObj (Multiplicative ℕ) from k.toFunctor).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) : Multiplicative ℕ))
        (hf (edge i j h))
  have he := F.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  rw [homOfLE_comp, e, e, e] at he
  exact (by decide : weight 0 2 ≠ weight 1 2 * weight 0 1) he

theorem no_chain (P : ObjectProperty Cat.{0,0}) (h : ∀ A, P A → NoChain A) :
    (P (ord 1) → ¬ Function.Surjective (fun f : ord 2 ⟶ natCat => (nerveOf P).map f)) ∧
      ¬ P.ι.IsDense := by
  constructor
  · intro p surj
    obtain ⟨f, hf⟩ := surj (obstruction h)
    exact impossible f fun x =>
      congrArg (fun t : Trans P (ord 2) natCat => act t p x) hf
  · intro dense
    obtain ⟨f, hf⟩ := (nerveOf P).map_surjective (obstruction h)
    apply impossible f
    intro x
    -- Even without the interval as a probe, density would detect equality
    -- of functors out of it after precomposition by all probes.
    apply detect (P := P)
    intro A a u
    rw [← Category.assoc]
    exact congrArg (fun t : Trans P (ord 2) natCat => act t a (u ≫ x)) hf

end
end Council

open Council

theorem OMA.solution : type_of% @OMA.S_mo_508279.main := by
  refine ⟨localization, contains_retract, contains_square, larger, no_chain, ?_⟩
  apply (no_chain _ ?_).2
  rintro C (rfl | rfl)
  · exact short_chain 0 (by decide)
  · exact short_chain 1 le_rfl

