import OMAStatements.S_mo_280893

-- Problem: mo-280893
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory OMA.S_mo_280893

namespace RelativeHomology

universe u v

section Coslice

variable {C : Type u} [Category.{v} C] {G : C}

theorem homExt {X Y : CosliceObj G} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  exact (CosliceHom.mk.injEq f.hom f.w g.hom g.w).mpr h

theorem forgetRetract {A B X Y : CosliceObj G} {f : A ⟶ B} {g : X ⟶ Y}
    (h : IsRetract f g) : IsRetract f.hom g.hom := by
  obtain ⟨i, r, j, s, hi, hj, h₁, h₂⟩ := h
  exact ⟨i.hom, r.hom, j.hom, s.hom, congrArg CosliceHom.hom hi,
    congrArg CosliceHom.hom hj, congrArg CosliceHom.hom h₁, congrArg CosliceHom.hom h₂⟩

theorem createLift {A B X Y : CosliceObj G} {l : A ⟶ B} {r : X ⟶ Y}
    (h : LLP l.hom r.hom) : LLP l r := by
  intro i j comm
  obtain ⟨k, hk, hk'⟩ := h i.hom j.hom (congrArg CosliceHom.hom comm)
  have w : B.hom ≫ k = X.hom := by
    rw [← l.w, Category.assoc, hk, i.w]
  exact ⟨⟨k, w⟩, homExt hk, homExt hk'⟩

theorem createModel (G : C) (W Cof Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    (m : IsModelStructure W Cof Fib) :
    IsModelStructure (createdClass (G := G) W) (createdClass (G := G) Cof)
      (createdClass (G := G) Fib) where
  two_of_three_comp f g := m.two_of_three_comp f.hom g.hom
  two_of_three_left f g := m.two_of_three_left f.hom g.hom
  two_of_three_right f g := m.two_of_three_right f.hom g.hom
  retract_W h := m.retract_W (forgetRetract h)
  retract_Cof h := m.retract_Cof (forgetRetract h)
  retract_Fib h := m.retract_Fib (forgetRetract h)
  lift_cof_acfib l r a b c := createLift (m.lift_cof_acfib l.hom r.hom a b c)
  lift_accof_fib l r a b c := createLift (m.lift_accof_fib l.hom r.hom a b c)
  factor_cof_acfib {X Y} f := by
    obtain ⟨Z, i, p, e, a, b, c⟩ := m.factor_cof_acfib f.hom
    have w : (X.hom ≫ i) ≫ p = Y.hom := by rw [Category.assoc, e, f.w]
    exact ⟨⟨Z, X.hom ≫ i⟩, ⟨i, rfl⟩, ⟨p, w⟩, homExt e, a, b, c⟩
  factor_accof_fib {X Y} f := by
    obtain ⟨Z, i, p, e, a, b, c⟩ := m.factor_accof_fib f.hom
    have w : (X.hom ≫ i) ≫ p = Y.hom := by rw [Category.assoc, e, f.w]
    exact ⟨⟨Z, X.hom ≫ i⟩, ⟨i, rfl⟩, ⟨p, w⟩, homExt e, a, b, c⟩

theorem endpoints {T : C} (toT : ∀ X : C, X ⟶ T) (uniqT : ∀ {X : C} (a b : X ⟶ T), a = b)
    (X : CosliceObj G) :
    (∃! f : cosliceInit G ⟶ X, f = f) ∧ (∃! f : X ⟶ cosliceTerm G T toT, f = f) := by
  refine ⟨⟨cosliceFromInit X, rfl, ?_⟩, ⟨cosliceToTerm toT uniqT X, rfl, ?_⟩⟩
  · intro f _
    exact homExt ((Category.id_comp f.hom).symm.trans f.w)
  · intro f _
    exact homExt (uniqT _ _)

end Coslice

section Groups

variable {G H : Type u} [Group G] [Group H]

theorem abUniversal {A : Type u} [CommGroup A] (g : G →* A) :
    ∃! h : AbGrp G →* A, h.comp (QuotientGroup.mk' (commutator G)) = g := by
  refine ⟨QuotientGroup.lift _ g (Abelianization.commutator_subset_ker g), rfl, ?_⟩
  intro h hh
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) x
  exact DFunLike.congr_fun hh y

theorem abCofiber (f : G →* H) :
    Nonempty (AbGrp (H ⧸ Subgroup.normalClosure (Set.range f)) ≃*
      (AbGrp H ⧸ (abMap f).range)) := by
  let K := Subgroup.normalClosure (Set.range f)
  let R := (abMap f).range
  let q := QuotientGroup.mk' K
  let p := QuotientGroup.mk' R
  let a := QuotientGroup.mk' (commutator H)
  let b := QuotientGroup.mk' (commutator (H ⧸ K))
  have hk : K ≤ (p.comp a).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    apply (QuotientGroup.eq_one_iff (N := R) (a (f x))).mpr
    exact ⟨QuotientGroup.mk' (commutator G) x, rfl⟩
  let j := QuotientGroup.lift K (p.comp a) hk
  let F := QuotientGroup.lift _ j (Abelianization.commutator_subset_ker j)
  have hr : R ≤ (abMap q).ker := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) x
    change b (q (f y)) = 1
    have hy : q (f y) = 1 := (QuotientGroup.eq_one_iff (N := K) _).mpr
      (Subgroup.subset_normalClosure ⟨y, rfl⟩)
    rw [hy, map_one]
  let D := QuotientGroup.lift R (abMap q) hr
  refine ⟨F.toMulEquiv D ?_ ?_⟩
  · apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator (H ⧸ K)) x
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K y
    rfl
  · apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective R x
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator H) y
    rfl

end Groups

section Cone

variable {A B : ChainCx.{u}} (φ : ChainMap A B) (n : ℕ)

theorem exactIncl : (coneInclHomol φ n).ker = (homolMap φ (n + 1)).range := by
  apply le_antisymm
  · intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H b =>
      rw [AddMonoidHom.mem_ker, coneInclHomol, QuotientAddGroup.map_mk,
        QuotientAddGroup.eq_zero_iff] at hx
      obtain ⟨⟨a, c⟩, h⟩ := hx
      have ha : -A.d (n + 1) a = 0 := congrArg Prod.fst h
      have hb : φ.f (n + 2) a + B.d (n + 2) c = b.val := congrArg Prod.snd h
      let z : (A.d (n + 1)).ker := ⟨a, neg_eq_zero.mp ha⟩
      refine ⟨(↑z : Homol A (n + 1)), ?_⟩
      rw [homolMap, QuotientAddGroup.map_mk, QuotientAddGroup.eq]
      refine ⟨c, ?_⟩
      change B.d (n + 2) c = -φ.f (n + 2) a + b.val
      rw [← hb, neg_add_cancel_left]
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      rw [AddMonoidHom.mem_ker, homolMap, QuotientAddGroup.map_mk,
        coneInclHomol, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff]
      refine ⟨(a.val, 0), ?_⟩
      change (-A.d (n + 1) a.val, φ.f (n + 2) a.val + B.d (n + 2) 0) =
        (0, φ.f (n + 2) a.val)
      rw [show A.d (n + 1) a.val = 0 from a.property, neg_zero, map_zero, add_zero]

theorem exactDelta : (coneDelta φ n).ker = (coneInclHomol φ n).range := by
  apply le_antisymm
  · intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      rw [AddMonoidHom.mem_ker, coneDelta, QuotientAddGroup.map_mk,
        QuotientAddGroup.eq_zero_iff] at hx
      obtain ⟨t, ht⟩ := hx
      change A.d (n + 1) t = z.val.1 at ht
      have hz : φ.f (n + 1) z.val.1 + B.d (n + 1) z.val.2 = 0 :=
        congrArg Prod.snd z.property
      -- Add the cone boundary of (t, 0) to remove the first coordinate.
      have hb : B.d (n + 1) (φ.f (n + 2) t + z.val.2) = 0 := by
        rw [map_add, φ.comm, ht, hz]
      let b : (B.d (n + 1)).ker := ⟨_, hb⟩
      refine ⟨(↑b : Homol B (n + 1)), ?_⟩
      rw [coneInclHomol, QuotientAddGroup.map_mk, QuotientAddGroup.eq_iff_sub_mem]
      refine ⟨(t, 0), ?_⟩
      change (-A.d (n + 1) t, φ.f (n + 2) t + B.d (n + 2) 0) =
        (0 - z.val.1, φ.f (n + 2) t + z.val.2 - z.val.2)
      rw [ht, map_zero, add_zero, zero_sub, add_sub_cancel_right]
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H b =>
      rw [AddMonoidHom.mem_ker, coneInclHomol, QuotientAddGroup.map_mk,
        coneDelta, QuotientAddGroup.map_mk]
      rfl

theorem exactMap : (homolMap φ n).ker = (coneDelta φ n).range := by
  apply le_antisymm
  · intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      rw [AddMonoidHom.mem_ker, homolMap, QuotientAddGroup.map_mk,
        QuotientAddGroup.eq_zero_iff] at hx
      obtain ⟨b, hb⟩ := hx
      change B.d (n + 1) b = φ.f (n + 1) a.val at hb
      have hz : (mappingCone φ).d n (a.val, -b) = 0 := by
        change (-A.d n a.val, φ.f (n + 1) a.val + B.d (n + 1) (-b)) = (0, 0)
        rw [show A.d n a.val = 0 from a.property, neg_zero, map_neg, hb, add_neg_cancel]
      let z : ((mappingCone φ).d n).ker := ⟨(a.val, -b), hz⟩
      exact ⟨(↑z : Homol (mappingCone φ) n), rfl⟩
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      rw [AddMonoidHom.mem_ker, coneDelta, QuotientAddGroup.map_mk,
        homolMap, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff]
      have hz : φ.f (n + 1) z.val.1 + B.d (n + 1) z.val.2 = 0 :=
        congrArg Prod.snd z.property
      refine ⟨-z.val.2, ?_⟩
      change B.d (n + 1) (-z.val.2) = φ.f (n + 1) z.val.1
      rw [map_neg, eq_neg_of_add_eq_zero_left hz]

end Cone

end RelativeHomology

open RelativeHomology

theorem OMA.solution : type_of% @OMA.S_mo_280893.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C inst G T toT uniqT W Cof Fib m
    exact ⟨createModel G W Cof Fib m, fun _ => Iff.rfl, fun _ => Iff.rfl, endpoints toT uniqT⟩
  · intro G H instG instH f
    exact ⟨fun g => abUniversal g, abCofiber f⟩
  · intro A B φ n
    refine ⟨fun _ h => congrArg Prod.snd h, fun a => ⟨(a, 0), rfl⟩, ?_,
      exactIncl φ n, exactDelta φ n, exactMap φ n⟩
    intro p
    constructor
    · intro h
      exact ⟨p.2, Prod.ext h.symm rfl⟩
    · rintro ⟨b, rfl⟩
      rfl
