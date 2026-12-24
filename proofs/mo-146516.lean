import OMAStatements.S_mo_146516

-- Problem: mo-146516
-- Credit: @apullin

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
  SimplicialObject.Truncated SimplexCategory.Truncated
open SSet SSet.Truncated

namespace Council
noncomputable section

-- Only the point none has a restriction on its open neighborhoods.
open Cardinal in
abbrev probeTopology (B : Type) [Infinite B] : TopologicalSpace (Option (Set B)) where
  IsOpen s := none ∈ s → #(sᶜ : Set (Option (Set B))) ≤ #B
  isOpen_univ := by simp
  isOpen_inter s t hs ht h := by
    rw [Set.compl_inter]
    exact (mk_union_le _ _).trans ((add_le_add (hs h.1) (ht h.2)).trans
      (add_eq_self (aleph0_le_mk B)).le)
  isOpen_sUnion S hS h := by
    obtain ⟨s, hs, hn⟩ := Set.mem_sUnion.mp h
    exact (mk_le_mk_of_subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hs))).trans
      (hS s hs hn)

open Cardinal in
lemma noProbes (P : ObjectProperty TopCat.{0}) [ObjectProperty.Small.{0} P]
    (hP : P.IsStrongGenerator) : False := by
  -- Bound all the generators by one infinite type B.
  let e := (equivShrink.{0} (Subtype P)).symm
  let B := ℕ ⊕ (Σ i, (e i).val)
  have bound (G : TopCat.{0}) (hg : P G) : #G ≤ #B := by
    suffices ∀ i, #((e i).val) ≤ #B by simpa using this (e.symm ⟨G, hg⟩)
    intro i
    exact mk_le_of_injective (f := fun x => (Sum.inr (Sigma.mk i x) : B))
      (fun x y h => by simpa using (Sum.inr.inj h))
  let A := Option (Set B)
  let D := @TopCat.of A ⊥
  let T := @TopCat.of A (probeTopology B)
  let m : D ⟶ T := @TopCat.ofHom A A ⊥ (probeTopology B) (
    @ContinuousMap.mk A A ⊥ (probeTopology B) id
      ((@continuous_def A A ⊥ (probeTopology B) id).mpr fun _ _ => trivial))
  haveI : Mono m := (TopCat.mono_iff_injective m).mpr (fun _ _ h => h)
  haveI : IsIso m := hP.isIso_of_mono m (by
    intro G hg f
    refine ⟨@TopCat.ofHom G A G.str ⊥ (
      @ContinuousMap.mk G A G.str ⊥ f ((@continuous_def G A G.str ⊥ f).mpr ?_)), rfl⟩
    intro s _
    let U : Set T := s ∪ (Set.range f)ᶜ
    have hu : @IsOpen A (probeTopology B) U := by
      intro _
      exact (mk_le_mk_of_subset (show Uᶜ ⊆ Set.range f by simp [U])).trans
        (mk_range_le.trans (bound G hg))
    have eq : f ⁻¹' U = f ⁻¹' s := by ext x; simp [U]
    rw [← eq]
    exact @IsOpen.preimage G A G.str (probeTopology B) f (@ContinuousMap.continuous_toFun G A G.str (probeTopology B) f.hom) U hu)
  have hu := @Homeomorph.isOpenMap D T D.str T.str (TopCat.homeoOfIso (asIso m)) ({none} : Set D) trivial
  specialize hu ⟨none, rfl, rfl⟩
  change #((id '' ({none} : Set A))ᶜ : Set A) ≤ #B at hu
  rw [Set.image_id] at hu
  have h : #(Set B) ≤ #B := le_trans (mk_le_of_injective
    (f := fun x : Set B => (⟨some x, by simp⟩ : ↥(({none} : Set A)ᶜ)))
    (fun x y h => Option.some.inj (congrArg Subtype.val h))) hu
  rw [mk_set] at h
  exact (cantor _).not_ge h

lemma notPresentable : ¬ IsLocallyPresentable.{0} TopCat.{0} := by
  intro h
  obtain ⟨κ, _, hk⟩ := h.exists_cardinal
  obtain ⟨P, _, hp, _⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator TopCat κ).mp hk
  exact noProbes P hp

open Nerve

abbrev Two := SSet.Truncated.{0} 2

section Colimit

variable {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ Two)

lemma step {i j : J} (f : i ⟶ j) {a : (SimplexCategory.Truncated 2)ᵒᵖ}
    (x : (F.obj i).obj a) :
    (colimit.ι F j).app a ((F.map f).app a x) = (colimit.ι F i).app a x := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w F f) a) x

-- Equality of the specified faces holds at some common stage of a filtered diagram.
lemma liftPair {a b : (SimplexCategory.Truncated 2)ᵒᵖ} (p q : a ⟶ b)
    (x y : (colimit F).obj a) (h : (colimit F).map p x = (colimit F).map q y) :
    ∃ (i : J) (u v : (F.obj i).obj a), (colimit.ι F i).app a u = x ∧
      (colimit.ι F i).app a v = y ∧ (F.obj i).map p u = (F.obj i).map q v := by
  have hc := fun c => isColimitOfPreserves ((evaluation _ (Type 0)).obj c) (colimit.isColimit F)
  obtain ⟨i, u, rfl⟩ := Types.jointly_surjective_of_isColimit (hc a) x
  obtain ⟨j, v, rfl⟩ := Types.jointly_surjective_of_isColimit (hc a) y
  change (colimit F).map p ((colimit.ι F i).app a u) =
    (colimit F).map q ((colimit.ι F j).app a v) at h
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h
  obtain ⟨k, f, g, he⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (hc b)
    (i := i) (j := j) (xi := (F.obj i).map p u) (xj := (F.obj j).map q v)).mp h
  refine ⟨k, (F.map f).app a u, (F.map g).app a v, step F f u, step F g v, ?_⟩
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact he

end Colimit

abbrev src (X : Two) := X.map (δ₂ (n := 0) 1).op
abbrev tgt (X : Two) := X.map (δ₂ (n := 0) 0).op
abbrev face (X : Two) (i : Fin 3) := X.map (δ₂ (n := 1) i).op

-- The first two laws give a unique triangle for each composable pair.
-- For three arrows, the square law completes the two adjacent triangles
-- to the other two faces of a tetrahedron with a common long diagonal.
structure Laws (X : Two) : Prop where
  fill (a b : X _⦋1⦌₂) (h : tgt X a = src X b) :
    ∃ t : X _⦋2⦌₂, face X 2 t = a ∧ face X 0 t = b
  unique (x y : X _⦋2⦌₂) (h : face X 2 x = face X 2 y)
    (h' : face X 0 x = face X 0 y) : x = y
  square (x y : X _⦋2⦌₂) (h : face X 0 x = face X 2 y) :
    ∃ u v : X _⦋2⦌₂, face X 2 u = face X 1 x ∧ face X 0 u = face X 0 y ∧
      face X 2 v = face X 2 x ∧ face X 0 v = face X 1 y ∧ face X 1 u = face X 1 v

open ComposableArrows in
lemma mkEq {C : Type} [SmallCategory C] {a b c d : C} {f : a ⟶ b} {g : c ⟶ d}
    (h : mk₁ f = mk₁ g) : a = c ∧ b = d ∧ HEq f g := by
  obtain ⟨rfl, rfl, h'⟩ := (Arrow.mk_eq_mk_iff f g).mp (congrArg arrowEquiv h)
  simp at h'
  subst g
  exact ⟨rfl,rfl,HEq.rfl⟩

open ComposableArrows in
lemma nerveLaws (C : Cat.{0,0}) : Laws (nerveFunctor₂.obj C) where
  fill a b h := by
    obtain ⟨A,B,f,rfl⟩ := mk₁_surjective a
    obtain ⟨B',D,g,rfl⟩ := mk₁_surjective b
    have e : B = B' := Functor.congr_obj h 0
    subst B'
    exact ⟨mk₂ f g, nerve.δ₂_mk₂_eq f g, nerve.δ₀_mk₂_eq f g⟩
  unique x y h h' := by
    apply Truncated.IsStrictSegal.ext
    intro i
    fin_cases i
    · simpa only [Fin.zero_eta, SimplexCategory.mkOfSucc_zero_eq_δ] using h
    · simp only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, SimplexCategory.mkOfSucc_one_eq_δ]
      exact h'
  square x y h := by
    obtain ⟨A,B,D,f,g,rfl⟩ := mk₂_surjective x
    obtain ⟨B',D',E,g',k,rfl⟩ := mk₂_surjective y
    have e : mk₁ g = mk₁ g' :=
      (nerve.δ₀_mk₂_eq f g).symm.trans (h.trans (nerve.δ₂_mk₂_eq g' k))
    obtain ⟨rfl,rfl,he⟩ := mkEq e
    have := eq_of_heq he
    subst g'
    refine ⟨mk₂ (f ≫ g) k, mk₂ f (g ≫ k), ?_, ?_, ?_, ?_, ?_⟩
    · exact (nerve.δ₂_mk₂_eq _ _).trans (nerve.δ₁_mk₂_eq _ _).symm
    · exact (nerve.δ₀_mk₂_eq _ _).trans (nerve.δ₀_mk₂_eq _ _).symm
    · exact (nerve.δ₂_mk₂_eq _ _).trans (nerve.δ₂_mk₂_eq _ _).symm
    · exact (nerve.δ₀_mk₂_eq _ _).trans (nerve.δ₁_mk₂_eq _ _).symm
    · exact (nerve.δ₁_mk₂_eq (f ≫ g) k).trans
        ((congrArg mk₁ (Category.assoc f g k)).trans (nerve.δ₁_mk₂_eq f (g ≫ k)).symm)

lemma colimitLaws {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ Two)
    (hf : ∀ j, Laws (F.obj j)) : Laws (colimit F) where
  fill a b h := by
    obtain ⟨i,u,v,rfl,rfl,e⟩ := liftPair F (δ₂ 0).op (δ₂ 1).op a b h
    obtain ⟨t,ht,ht'⟩ := (hf i).fill u v e
    exact ⟨(colimit.ι F i).app _ t, by simp [face, ← NatTrans.naturality_apply, ← ht],
      by simp [face, ← NatTrans.naturality_apply, ← ht']⟩
  unique x y h h' := by
    obtain ⟨i,u,v,rfl,rfl,e⟩ := liftPair F (δ₂ 2).op (δ₂ 2).op x y h
    unfold face at h'
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h'
    -- The first edges already agree. Move on until the second edges agree as well.
    have hc := isColimitOfPreserves ((evaluation _ (Type 0)).obj (op ⦋1⦌₂)) (colimit.isColimit F)
    obtain ⟨j,f,he⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := i)
      (face (F.obj i) 0 u) (face (F.obj i) 0 v)).mp h'
    rw [← step F f u, ← step F f v]
    congr 1
    apply (hf j).unique
    · unfold face
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, e]
    · unfold face
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      exact he
  square x y h := by
    obtain ⟨i,a,b,rfl,rfl,e⟩ := liftPair F (δ₂ 0).op (δ₂ 2).op x y h
    obtain ⟨u,v,h₁,h₂,h₃,h₄,h₅⟩ := (hf i).square a b e
    refine ⟨(colimit.ι F i).app _ u, (colimit.ι F i).app _ v, ?_, ?_, ?_, ?_, ?_⟩ <;>
      unfold face at * <;> rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] <;>
      first | rw [h₁] | rw [h₂] | rw [h₃] | rw [h₄] | rw [h₅]

namespace Laws

variable {X : Two} (L : Laws X) {a b c d : X _⦋0⦌₂}

include L in
lemma triangle (f : X.Edge a b) (g : X.Edge b c) :
    ∃ k : X.Edge a c, Nonempty (f.CompStruct g k) := by
  obtain ⟨t, h, h'⟩ := L.fill f.edge g.edge (f.tgt_eq.trans g.src_eq.symm)
  obtain ⟨_,_,_,u,v,w,s,rfl⟩ := Truncated.Edge.CompStruct.exists_of_simplex t
  have hu := s.d₂.symm.trans h
  have hv := s.d₀.symm.trans h'
  have ha := u.src_eq.symm.trans ((congrArg (src X) hu).trans f.src_eq)
  have hc := v.tgt_eq.symm.trans ((congrArg (tgt X) hv).trans g.tgt_eq)
  exact ⟨⟨w.edge, w.src_eq.trans ha, w.tgt_eq.trans hc⟩, ⟨⟨s.simplex, h, h', s.d₁⟩⟩⟩

def mul (f : X.Edge a b) (g : X.Edge b c) : X.Edge a c :=
  (L.triangle f g).choose

def tri (f : X.Edge a b) (g : X.Edge b c) : f.CompStruct g (L.mul f g) :=
  (L.triangle f g).choose_spec.some

lemma mul_eq {f : X.Edge a b} {g : X.Edge b c} {k : X.Edge a c} (s : f.CompStruct g k) :
    L.mul f g = k := by
  apply Truncated.Edge.ext
  have he := L.unique _ _ ((L.tri f g).d₂.trans s.d₂.symm)
    ((L.tri f g).d₀.trans s.d₀.symm)
  exact (L.tri f g).d₁.symm.trans ((congrArg (face X 1) he).trans s.d₁)

lemma assoc (f : X.Edge a b) (g : X.Edge b c) (k : X.Edge c d) :
    L.mul (L.mul f g) k = L.mul f (L.mul g k) := by
  let s := L.tri f g
  let t := L.tri g k
  obtain ⟨u,v,h₁,h₂,h₃,h₄,h₅⟩ := L.square s.simplex t.simplex (s.d₀.trans t.d₂.symm)
  let p := L.tri (L.mul f g) k
  let q := L.tri f (L.mul g k)
  have hp := L.unique p.simplex u (p.d₂.trans (h₁.trans s.d₁).symm)
    (p.d₀.trans (h₂.trans t.d₀).symm)
  have hq := L.unique q.simplex v (q.d₂.trans (h₃.trans s.d₂).symm)
    (q.d₀.trans (h₄.trans t.d₁).symm)
  apply Truncated.Edge.ext
  exact p.d₁.symm.trans ((congrArg (face X 1) hp).trans
    (h₅.trans ((congrArg (face X 1) hq.symm).trans q.d₁)))

def Realize (_ : Laws X) := X _⦋0⦌₂

instance : SmallCategory L.Realize where
  Hom a b := X.Edge a b
  id x := Truncated.Edge.id x
  comp f g := L.mul f g
  id_comp f := L.mul_eq (.idComp f)
  comp_id f := L.mul_eq (.compId f)
  assoc f g k := L.assoc f g k

open Truncated.HomotopyCategory ComposableArrows

-- The relations defining the homotopy category hold by construction.
-- Its universal property gives a comparison to the nerve of our category.
def realizeFunctor : X.HomotopyCategory ⥤ L.Realize :=
  lift (V := X) (D := L.Realize) (fun x => x) (fun e => e)
    (fun _ => rfl) (fun s => L.mul_eq s)

def compare : X ⟶ nerveFunctor₂.obj (Cat.of L.Realize) :=
  homToNerveMk L.realizeFunctor

lemma compare_edge (f : X.Edge a b) :
    L.compare.app _ f.edge = mk₁ (C := L.Realize) (X₀ := a) (X₁ := b) f := by
  exact (homToNerveMk_app_edge L.realizeFunctor f).trans (congrArg mk₁ (Category.id_comp _))

lemma bijOne : Function.Bijective (L.compare.app (op ⦋1⦌₂)) := by
  constructor
  · intro x y h
    obtain ⟨a,b,f,rfl⟩ := Truncated.Edge.exists_of_simplex x
    obtain ⟨c,d,g,rfl⟩ := Truncated.Edge.exists_of_simplex y
    rw [L.compare_edge, L.compare_edge] at h
    obtain ⟨hac,hbd,he⟩ := mkEq h
    change a = c at hac
    change b = d at hbd
    subst c d
    have e : f = g := eq_of_heq he
    rw [e]
  · intro y
    obtain ⟨a,b,f,rfl⟩ := mk₁_surjective (C := L.Realize) y
    exact ⟨(show X.Edge a b from f).edge, L.compare_edge f⟩

lemma bijTwo : Function.Bijective (L.compare.app (op ⦋2⦌₂)) := by
  constructor
  · intro x y h
    apply L.unique <;> apply L.bijOne.injective <;> unfold face <;>
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
  · intro y
    obtain ⟨a,b,c,f,g,rfl⟩ := mk₂_surjective (C := L.Realize) y
    let s := L.tri (a := a) (b := b) (c := c) f g
    refine ⟨s.simplex, (nerveLaws (Cat.of L.Realize)).unique _ _ ?_ ?_⟩
    · unfold face
      rw [← NatTrans.naturality_apply, s.d₂]
      exact (L.compare_edge f).trans (nerve.δ₂_mk₂_eq f g).symm
    · unfold face
      rw [← NatTrans.naturality_apply, s.d₀]
      exact (L.compare_edge g).trans (nerve.δ₀_mk₂_eq f g).symm

lemma compareIso : IsIso L.compare := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨m,hm⟩⟩
  induction m using SimplexCategory.rec with | _ n =>
  change n ≤ 2 at hm
  rw [isIso_iff_bijective]
  interval_cases n
  · exact (nerveEquiv (C := L.Realize)).symm.bijective
  · exact L.bijOne
  · exact L.bijTwo

end Laws

-- The fully faithful truncated nerve creates filtered colimits, since their
-- pointwise colimits satisfy the laws and thus lie in its essential image.
lemma catPresentable [Fact Cardinal.aleph0.{0}.IsRegular] : IsLocallyFinitelyPresentable.{0} Cat.{0,0} := by
  have hp : PreservesFilteredColimitsOfSize.{0,0} nerveFunctor₂.{0,0} := by
    constructor
    intro J _ _
    constructor
    intro K
    let L := colimitLaws (K ⋙ nerveFunctor₂) (fun j => nerveLaws (K.obj j))
    haveI := L.compareIso
    letI : CreatesColimit K nerveFunctor₂ :=
      createsColimitOfFullyFaithfulOfIso (Cat.of L.Realize) (asIso L.compare).symm
    infer_instance
  haveI : nerveFunctor₂.{0,0}.IsFinitelyAccessible.{0} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr hp
  exact nerve₂Adj.isCardinalLocallyPresentable Cardinal.aleph0

end
end Council

theorem OMA.solution : type_of% @OMA.S_mo_146516.main := by
  intro h
  exact ⟨Council.catPresentable, fun hf =>
    Council.notPresentable ⟨⟨Cardinal.aleph0, h, hf⟩⟩, Council.notPresentable⟩

