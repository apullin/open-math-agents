import OMAStatements.S_mo_462804

-- Problem: mo-462804
-- Credit: @apullin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w w' v v' u u'
namespace RelativeExt

section

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.Full] [F.Faithful] [EnoughInjectives C] [HasExt.{w} C] [HasExt.{w'} D]

-- Adapted from Mathlib, Functor.mapExt_bijective_of_preservesInjectiveObjects
-- (Nailin Guan, Ext/MapBijective.lean). Only the last term of each row needs to vanish.
lemma criterion :
    (∀ (X Y : C) (n : ℕ), Function.Bijective (F.mapExtAddHom X Y n)) ↔
    (∀ (X I : C) [Injective I] (k : ℕ), 0 < k →
      Subsingleton (Ext.{w'} (F.obj X) (F.obj I) k)) := by
  constructor
  · intro h X I hi k hk
    cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ n =>
      haveI := Ext.subsingleton_of_injective.{w} X I n
      exact (h X I (n + 1)).surjective.subsingleton
  intro van X Y n
  induction n generalizing Y with
  | zero =>
    simpa [Ext.mapExactFunctor₀] using ⟨Functor.Faithful.map_injective, Functor.Full.map_surjective⟩
  | succ n ih =>
    let I : InjectivePresentation Y := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    haveI : Injective S.X₂ := I.injective
    have vt : Subsingleton (Ext.{w'} (F.obj X) (S.map F).X₂ (n + 1)) :=
      van X S.X₂ _ (Nat.succ_pos n)
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (F.mapExtAddHom X S.X₂ n) (F.mapExtAddHom X S.X₃ n) (F.mapExtAddHom X S.X₁ (n + 1))
      (by ext x; simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl)
      (by ext x; simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]; rfl)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' X hs n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (F.obj X) (hs.map F) n (n + 1) rfl))
      (ih _).surjective (ih _)
      (fun x ↦ Ext.covariant_sequence_exact₁ _ hs x (Ext.eq_zero_of_injective _) rfl)
      (fun y ↦ Ext.covariant_sequence_exact₁ _ (hs.map F) y (vt.elim _ _) rfl)

end

lemma section_of_vanishing {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {S : ShortComplex C} (hs : S.ShortExact) (h : Subsingleton (Ext.{w} S.X₃ S.X₁ 1)) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ S.X₃ hs (Ext.mk₀ (𝟙 S.X₃))
    (show 0 + 1 = 1 from rfl) (h.elim _ _)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  rw [Ext.mk₀_comp_mk₀] at hx
  exact ⟨s, (Ext.mk₀_bijective _ _).injective hx⟩

lemma full_mod (n : ℕ) :
    (ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod n))).Full where
  map_surjective {X Y} f := by
    let g : X →+ Y := f.hom.toAddMonoidHom
    exact ⟨ModuleCat.ofHom (g.toZModLinearMap n), rfl⟩

lemma inj_two : Injective (ModuleCat.of (ZMod 2) (ZMod 2)) :=
  (Module.injective_iff_injective_object _ _).mp (Module.injective_of_isSemisimpleRing _ _)

-- The two integral module structures agree by uniqueness.
lemma restricted_eq :
    (ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)) = ModuleCat.of ℤ (ZMod 2) := by
  exact congrArg (fun m : Module ℤ (ZMod 2) => @ModuleCat.of ℤ _ (ZMod 2) _ m)
    (Subsingleton.elim _ _)

-- The non-split sequence with middle term ZMod 4 from the problem statement.
def inc : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

def red : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

lemma no_lift : ∀ x : ZMod 4, x + x = 0 → red x ≠ 1 := by decide

lemma nonvanishing :
    ¬ Subsingleton (Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 2)) 1) := by
  intro h
  let i := ModuleCat.ofHom inc.toIntLinearMap
  let p := ModuleCat.ofHom red.toIntLinearMap
  have hz : i ≫ p = 0 := by
    ext x
    exact (show ∀ y : ZMod 2, red (inc y) = 0 by decide) x
  let S := ShortComplex.mk i p hz
  have hi : Mono i := (ModuleCat.mono_iff_injective i).mpr
    (show ∀ x y : ZMod 2, inc x = inc y → x = y by decide)
  have hp : Epi p := (ModuleCat.epi_iff_surjective p).mpr
    (show ∀ x : ZMod 2, ∃ y : ZMod 4, red y = x by decide)
  have hs : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff S).mpr
        (show ∀ x : ZMod 4, red x = 0 → ∃ y : ZMod 2, inc y = x by decide) }
  obtain ⟨s, hsec⟩ := section_of_vanishing hs h
  let t : ZMod 2 →+ ZMod 4 := s.hom.toAddMonoidHom
  have ht : t 1 + t 1 = 0 := by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  exact no_lift (t 1) ht (ConcreteCategory.congr_hom hsec (1 : ZMod 2))

end RelativeExt

open RelativeExt

theorem OMA.solution : type_of% @OMA.S_mo_462804.main := by
  constructor
  · intro C _ _ D _ _ F _ _ _ _ _ _ _ _
    exact criterion F
  · let F := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))
    let M := ModuleCat.of (ZMod 2) (ZMod 2)
    haveI : Injective M := inj_two
    have hn : ¬ Subsingleton (Ext.{0} (F.obj M) (F.obj M) 1) := by
      rw [show F.obj M = ModuleCat.of ℤ (ZMod 2) from restricted_eq]
      exact nonvanishing
    refine ⟨full_mod 2, inferInstance, inferInstance, inferInstance, inj_two, hn, ?_⟩
    intro surj
    haveI := Ext.subsingleton_of_injective.{0} M M 0
    exact hn surj.subsingleton
