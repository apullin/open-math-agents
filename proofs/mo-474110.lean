import OMAStatements.S_mo_474110

-- Problem: mo-474110
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated OMA.S_mo_474110
universe w v₁ v₂ u₁ u₂

namespace Reconstruction
section
variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  (S : SerreFunctor k C) (T : SerreFunctor k D)
  (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k]

-- Represent the transported trace by a morphism, then use perfection on both sides.
lemma traceComparison (X : C) :
    ∃ p : F.obj (S.S.obj X) ⟶ T.S.obj (F.obj X),
      ∀ f : X ⟶ S.S.obj X, T.tr _ (F.map f ≫ p) = S.tr X f := by
  let L : (X ⟶ S.S.obj X) ≃ₗ[k] (F.obj X ⟶ F.obj (S.S.obj X)) :=
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩
  obtain ⟨p, hp⟩ := (T.perfect (F.obj X) (F.obj (S.S.obj X))).2
    (S.tr X ∘ₗ L.symm.toLinearMap)
  refine ⟨p, fun f => ?_⟩
  have h := DFunLike.congr_fun hp (L f)
  change T.tr _ (F.map f ≫ p) = S.tr X (L.symm (L f)) at h
  rwa [L.symm_apply_apply] at h

lemma traceExt {X Y : C} {p q : F.obj Y ⟶ T.S.obj (F.obj X)}
    (h : ∀ u : X ⟶ Y, T.tr _ (F.map u ≫ p) = T.tr _ (F.map u ≫ q)) :
    p = q := by
  apply (T.perfect (F.obj X) (F.obj Y)).1
  apply LinearMap.ext
  intro f
  obtain ⟨u, rfl⟩ := F.map_surjective f
  exact h u

-- Lift an isomorphism from an object in the image of F to obtain a right inverse.
-- Perfection in the source then gives the other inverse identity.
lemma comparisonIso (X : C) (p : F.obj (S.S.obj X) ⟶ T.S.obj (F.obj X))
    (hp : ∀ f : X ⟶ S.S.obj X, T.tr _ (F.map f ≫ p) = S.tr X f) :
    IsIso p := by
  let Y := F.objPreimage (T.S.obj (F.obj X))
  let e : F.obj Y ≅ T.S.obj (F.obj X) := F.objObjPreimageIso _
  obtain ⟨g, hg⟩ := (S.perfect X Y).2
    (T.tr _ ∘ₗ Linear.rightComp k (F.obj X) e.hom ∘ₗ F.mapLinearMap k)
  have he : F.map g ≫ p = e.hom := by
    apply traceExt T F
    intro u
    rw [← Category.assoc, ← F.map_comp, hp]
    exact DFunLike.congr_fun hg u
  let q := e.inv ≫ F.map g
  have hq : q ≫ p = 𝟙 _ := by
    dsimp only [q]
    rw [Category.assoc, he, e.inv_hom_id]
  refine ⟨q, ?_, hq⟩
  obtain ⟨v, hv⟩ := F.map_surjective (p ≫ q)
  rw [← hv, ← F.map_id]
  apply congrArg F.map
  apply (S.perfect X (S.S.obj X)).1
  apply LinearMap.ext
  intro u
  change S.tr X (u ≫ v) = S.tr X (u ≫ 𝟙 _)
  rw [Category.comp_id, ← hp, F.map_comp, hv, Category.assoc, Category.assoc, hq,
    Category.comp_id, hp]

lemma serre : Nonempty (S.S ⋙ F ≅ F ⋙ T.S) := by
  choose p hp using traceComparison S T F
  haveI : ∀ X, IsIso (p X) := fun X => comparisonIso S T F X _ (hp X)
  refine ⟨NatIso.ofComponents (fun X => asIso (p X)) ?_⟩
  intro X Y u
  change F.map (S.S.map u) ≫ p Y = p X ≫ T.S.map (F.map u)
  apply traceExt T F
  intro v
  rw [← Category.assoc, ← F.map_comp, hp, ← S.tr_comm,
    ← Category.assoc, ← T.tr_comm, ← Category.assoc, ← F.map_comp, hp]
end

section
variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [HasShift C ℤ]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k]
  (S : SerreFunctor k C) (T : SerreFunctor k D)
  (G : C ⥤ D) [G.IsEquivalence] [G.Additive] [G.Linear k]
  (c : ∀ (X : C) (i : ℤ), G.obj (X⟦i⟧) ≅ (G.obj X)⟦i⟧)

-- Serre comparison for a shift moves the shift past the target Serre functor.
include c in
lemma canonicalStep {V : C ⥤ C} {W : D ⥤ D} {n m : ℤ}
    (v : V ≅ S.canonical n) (w : W ≅ T.canonical m)
    (X : C) (Y : D) (i j : ℤ) (e : G.obj X ≅ Y⟦i⟧) (h : i - n = -m + j) :
    Nonempty (G.obj (V.obj X) ≅ (W.obj Y)⟦j⟧) := by
  obtain ⟨p⟩ := serre S T G
  obtain ⟨q⟩ := serre T T (shiftFunctor D i)
  have r : G.obj (S.S.obj X) ≅ (T.S.obj Y)⟦i⟧ :=
    p.app X ≪≫ T.S.mapIso e ≪≫ (q.app Y).symm
  exact ⟨G.mapIso (v.app X) ≪≫ c (S.S.obj X) (-n) ≪≫
    (shiftFunctor D (-n)).mapIso r ≪≫
    ((shiftFunctorAdd' D i (-n) (-m + j) (by omega)).app (T.S.obj Y)).symm ≪≫
    (shiftFunctorAdd D (-m) j).app (T.S.obj Y) ≪≫
    (shiftFunctor D j).mapIso (w.app Y).symm⟩

-- Compare the two objects after applying W.inverse and shifting by m - n.
include c in
lemma inverseStep {U : C ≌ C} {W : D ≌ D} {n m : ℤ}
    (v : U.inverse ≅ S.canonical n) (w : W.inverse ≅ T.canonical m)
    (X : C) (Y : D) (i j : ℤ) (e : G.obj X ≅ Y⟦i⟧) (h : j - n = -m + i) :
    Nonempty (G.obj (U.functor.obj X) ≅ (W.functor.obj Y)⟦j⟧) := by
  let Z := U.functor.obj X
  let B := W.functor.obj Y
  obtain ⟨p⟩ := canonicalStep S T G c v w Z (G.obj Z) 0 (m - n)
    ((shiftFunctorZero D ℤ).app (G.obj Z)).symm (by omega)
  obtain ⟨q⟩ := canonicalStep T T (𝟭 D) (fun _ _ => Iso.refl _) w w (B⟦j⟧) B j j
    (Iso.refl _) (by omega)
  let a : W.inverse.obj (B⟦j⟧) ≅ (G.obj X)⟦n - m⟧ :=
    q ≪≫ (shiftFunctor D j).mapIso (W.unitIso.app Y).symm ≪≫
    (shiftFunctorAdd' D i (n - m) j (by omega)).app Y ≪≫
    (shiftFunctor D (n - m)).mapIso e.symm
  refine ⟨W.inverse.preimageIso ((shiftFunctor D (m - n)).preimageIso ?_)⟩
  exact p.symm ≪≫ G.mapIso (U.unitIso.app X).symm ≪≫
    ((shiftFunctorCompIsoId D (n - m) (m - n) (by omega)).app (G.obj X)).symm ≪≫
    (shiftFunctor D (m - n)).mapIso a.symm

include c in
lemma twistDrift {U : C ≌ C} {W : D ≌ D} {n m : ℤ}
    (o : (Nonempty (U.functor ≅ S.canonical n) ∧ Nonempty (W.functor ≅ T.canonical m)) ∨
      (Nonempty (U.inverse ≅ S.canonical n) ∧ Nonempty (W.inverse ≅ T.canonical m)))
    {E : C} {B : D} (e : G.obj E ≅ B) :
    ∃ d : ℤ, (d = 0 → n = m) ∧ ∀ a : ℕ,
      Nonempty (G.obj (twist U.functor E a) ≅ (twist W.functor B a)⟦(a : ℤ) * d⟧) := by
  have step : ∃ d : ℤ, (d = 0 → n = m) ∧ ∀ (X : C) (Y : D) (i j : ℤ),
      (G.obj X ≅ Y⟦i⟧) → j = i + d →
        Nonempty (G.obj (U.functor.obj X) ≅ (W.functor.obj Y)⟦j⟧) := by
    rcases o with ⟨⟨v⟩, ⟨w⟩⟩ | ⟨⟨v⟩, ⟨w⟩⟩
    · exact ⟨m - n, by omega, fun X Y i j f _ =>
        canonicalStep S T G c v w X Y i j f (by omega)⟩
    · exact ⟨n - m, by omega, fun X Y i j f _ =>
        inverseStep S T G c v w X Y i j f (by omega)⟩
  obtain ⟨d, hd, hs⟩ := step
  refine ⟨d, hd, fun a => ?_⟩
  induction a with
  | zero =>
    rw [Nat.cast_zero, zero_mul, twist, twist]
    exact ⟨e ≪≫ ((shiftFunctorZero D ℤ).app B).symm⟩
  | succ a ih =>
    obtain ⟨f⟩ := ih
    rw [twist, twist]
    exact hs _ _ _ _ f (by push_cast; ring)
end

section
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

-- Detect lower bounds one degree at a time. At a lower bound i, the truncation
-- below i+1 belongs to the heart after shifting by i. Maps from twists to this
-- layer survive in X by the universal property of truncation.
lemma lower {t : TStructure C} {U : C ⥤ C} {E : C} (A : IsAmple t U E)
    (X : C) (hb : t.bounded X) (d : ℤ) :
    t.IsGE X d ↔ ∀ (a : ℕ) (j : ℤ), -j < d → ∀ f : (twist U E a)⟦j⟧ ⟶ X, f = 0 := by
  constructor
  · intro hd a j hj f
    have := ((t.mem_heart_iff _).mp (A.mem_heart a)).1
    have := t.isLE_shift (twist U E a) 0 j (-j)
    exact t.zero f (-j) d hj
  intro h
  obtain ⟨b, hb⟩ := hb.1
  suffices ∀ i : ℤ, b ≤ i → i ≤ d → t.IsGE X i by
    rcases le_total b d with hbd | hdb
    · exact this d hbd le_rfl
    · exact t.isGE_of_ge X d b hdb
  intro i hi
  induction i, hi using Int.le_induction with
  | base => exact fun _ => hb
  | succ i _ ih =>
    intro hid
    have := ih (by omega)
    rw [t.isGE_iff_isZero_truncLT_obj]
    let L := (t.truncLT (i + 1)).obj X
    have hL : t.heart (L⟦i⟧) := by
      rw [t.mem_heart_iff]
      exact ⟨t.isLE_shift L i i 0, t.isGE_shift L i i 0⟩
    by_contra hn
    have hn' : ¬ IsZero (L⟦i⟧) := fun hz =>
      hn (IsZero.of_full_of_faithful_of_isZero (shiftFunctor C i) L hz)
    obtain ⟨a, _, f, hf⟩ := A.detecting _ hL hn' 0
    let e : (L⟦i⟧)⟦-i⟧ ≅ L := (shiftFunctorCompIsoId C i (-i) (by omega)).app L
    have hz : (shiftFunctor C (-i)).map f ≫ e.hom = 0 := by
      have := ((t.mem_heart_iff _).mp (A.mem_heart a)).1
      have := t.isLE_shift (twist U E a) 0 (-i) (i + 1 - 1)
      apply t.to_truncLT_obj_ext (n := i + 1) (X := X)
      rw [zero_comp]
      exact h a (-i) (by omega) _
    exact hf ((shiftFunctor C (-i)).map_eq_zero_iff.mp
      ((cancel_mono e.hom).mp (by rw [zero_comp]; exact hz)))
end

section
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  (G : C ⥤ D) [G.IsEquivalence] [G.Additive]

lemma homZero {X Y : C} {Z B : D} (p : G.obj X ≅ Z) (q : G.obj Y ≅ B) :
    (∀ f : X ⟶ Y, f = 0) ↔ (∀ g : Z ⟶ B, g = 0) := by
  constructor
  · intro h g
    obtain ⟨f, hf⟩ := G.map_surjective (p.hom ≫ g ≫ q.inv)
    rw [h f, G.map_zero] at hf
    apply (cancel_epi p.hom).mp
    apply (cancel_mono q.inv).mp
    rw [Category.assoc, ← hf, comp_zero, zero_comp]
  · intro h f
    apply G.map_eq_zero_iff.mp
    apply (cancel_epi p.inv).mp
    apply (cancel_mono q.hom).mp
    rw [comp_zero, zero_comp]
    exact h _
end
section
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

variable {t : TStructure C} {u : TStructure D} {V : C ⥤ C} {W : D ⥤ D} {E : C} {B : D}
  (A : IsAmple t V E) (H : IsAmple u W B) (G : C ⥤ D) [G.IsEquivalence] [G.Additive]

-- Detection gives a nonzero map into E at a large positive index. Either sign
-- of a nonzero drift would kill its image, by vanishing or by orthogonality.
include A H in
lemma noDrift [V.IsEquivalence] (e : G.obj E ≅ B) (hne : ∃ M, t.heart M ∧ ¬ IsZero M)
    (d : ℤ) (hd : ∀ a : ℕ, Nonempty (G.obj (twist V E a) ≅ (twist W B a)⟦(a : ℤ) * d⟧)) :
    d = 0 := by
  have hE : ¬ IsZero E := by
    intro h
    obtain ⟨M, hm, hn⟩ := hne
    obtain ⟨a, ha, f, hf⟩ := A.detecting M hm hn 0
    have hz : IsZero (twist V E a) := by
      clear f hf ha
      induction a with
      | zero => exact h
      | succ a ih => exact V.map_isZero ih
    exact hf (hz.eq_of_src _ _)
  have hB : u.heart B := H.mem_heart 0
  obtain ⟨a₀, hv⟩ := H.vanishing B hB
  obtain ⟨a, ha, f, hf⟩ := A.detecting E (A.mem_heart 0) hE (a₀ + 1)
  obtain ⟨p⟩ := hd a
  by_contra hn
  apply hf
  apply (homZero G p e).mpr
  have hj : (a : ℤ) * d ≠ 0 := mul_ne_zero (by omega) hn
  rcases lt_or_gt_of_ne hj with hj | hj
  · exact hv a (by omega) _ hj
  · have := ((u.mem_heart_iff _).mp (H.mem_heart a)).1
    have := ((u.mem_heart_iff _).mp hB).2
    have := u.isLE_shift (twist W B a) 0 ((a : ℤ) * d) (-((a : ℤ) * d))
    exact fun g => u.zero g (-((a : ℤ) * d)) 0 (by omega)

-- Transport the lower bounds first, then recover the upper bound by orthogonality.
include A H in
lemma heartTransport
    (hb : ∀ X, t.bounded X) (hb' : ∀ Y, u.bounded Y)
    (c : ∀ (X : C) (i : ℤ), G.obj (X⟦i⟧) ≅ (G.obj X)⟦i⟧)
    (e : ∀ a, Nonempty (G.obj (twist V E a) ≅ twist W B a)) (X : C) :
    t.heart X ↔ u.heart (G.obj X) := by
  have ge (Y : C) (d : ℤ) : t.IsGE Y d ↔ u.IsGE (G.obj Y) d := by
    rw [lower A Y (hb Y), lower H _ (hb' _)]
    refine forall_congr' fun a => forall_congr' fun j => imp_congr_right fun _ => ?_
    obtain ⟨p⟩ := e a
    exact homZero G (c _ j ≪≫ (shiftFunctor D j).mapIso p) (Iso.refl _)
  rw [t.mem_heart_iff, u.mem_heart_iff, ge, t.isLE_iff_orthogonal 0 1 rfl,
    u.isLE_iff_orthogonal 0 1 rfl]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · intro h Y g hY
    let Z := G.objPreimage Y
    let q : G.obj Z ≅ Y := G.objObjPreimageIso Y
    have hZ := (ge Z 1).mpr (u.isGE_of_iso q.symm 1)
    exact (homZero G (Iso.refl (G.obj X)) q).mp (fun f => h Z f hZ) g
  · intro h Y f hY
    exact G.map_eq_zero_iff.mp (h _ _ ((ge Y 1).mp hY))
end

end Reconstruction

open Reconstruction

theorem OMA.solution : type_of% @OMA.S_mo_474110.main := by
  intro k _ C _ _ _ _ _ _ _ _ _ D _ _ _ _ _ _ _ _ _ S T F _ _ _
  refine ⟨serre S T F, ?_⟩
  intro _ t u hb hb' n m U W o E B A H s he hne
  obtain ⟨f⟩ := he
  let G := F ⋙ shiftFunctor D (-s)
  let e : G.obj E ≅ B :=
    (shiftFunctor D (-s)).mapIso f ≪≫ (shiftFunctorCompIsoId D s (-s) (by omega)).app B
  let c (X : C) (i : ℤ) : G.obj (X⟦i⟧) ≅ (G.obj X)⟦i⟧ :=
    (shiftFunctor D (-s)).mapIso ((F.commShiftIso i).app X) ≪≫
      (shiftFunctorComm D i (-s)).app (F.obj X)
  obtain ⟨d, hd, h⟩ := twistDrift S T G c o e
  have hz := noDrift A H G e hne d h
  have ht (a : ℕ) : Nonempty (G.obj (twist U.functor E a) ≅ twist W.functor B a) := by
    specialize h a
    rw [hz, mul_zero] at h
    obtain ⟨p⟩ := h
    exact ⟨p ≪≫ (shiftFunctorZero D ℤ).app _⟩
  have hh := heartTransport A H G hb hb' c ht
  exact ⟨hd hz, hh, ⟨G.asEquivalence.congrFullSubcategory (funext fun X =>
    propext (hh X).symm)⟩⟩
