import OMAStatements.S_mo_498370

-- Problem: mo-498370
-- Credit: @apullin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe v₁ v₂ u₁ u₂

namespace Criterion
variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{v₂} B]

-- In a projective presentation, vanishing is surjectivity of restriction in the previous degree.
lemma step {S : ShortComplex B} (h : S.ShortExact) [Projective S.X₂] (Y : B) (n : ℕ) :
    Subsingleton (Ext S.X₃ Y (n + 1)) ↔
      ∀ x : Ext S.X₁ Y n, ∃ z : Ext S.X₂ Y n, (Ext.mk₀ S.f).comp z (zero_add n) = x := by
  constructor
  · intro hs x
    exact Ext.contravariant_sequence_exact₁ h Y x (add_comm 1 n) (Subsingleton.elim _ _)
  · intro e
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ h Y x
      (Ext.eq_zero_of_projective _) (add_comm 1 n)
    obtain ⟨z, rfl⟩ := e y
    exact h.extClass_comp_assoc z

lemma shift {S : ShortComplex B} (h : S.ShortExact) [Projective S.X₂] (Y : B) (n : ℕ) :
    Subsingleton (Ext S.X₃ Y (n + 2)) ↔ Subsingleton (Ext S.X₁ Y (n + 1)) := by
  rw [step h]
  constructor
  · intro e
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨z, rfl⟩ := e x
    rw [Ext.eq_zero_of_projective z, Ext.comp_zero]
  · intro hs x
    exact ⟨0, Subsingleton.elim _ _⟩

lemma first {S : ShortComplex B} (h : S.ShortExact) [Projective S.X₂] (Y : B) :
    Subsingleton (Ext S.X₃ Y 1) ↔ ∀ x : S.X₁ ⟶ Y, ∃ z : S.X₂ ⟶ Y, S.f ≫ z = x := by
  rw [step h Y 0]
  constructor
  · intro e x
    obtain ⟨z, hz⟩ := e (Ext.mk₀ x)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective z
    rw [Ext.mk₀_comp_mk₀] at hz
    exact ⟨g, (Ext.mk₀_bijective _ _).injective hz⟩
  · intro e x
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    obtain ⟨z, rfl⟩ := e g
    exact ⟨Ext.mk₀ z, Ext.mk₀_comp_mk₀ _ _⟩

variable {i : A ⥤ B} {L : B ⥤ A} [L.PreservesZeroMorphisms]

lemma splitMapped {S : ShortComplex B} (h : S.ShortExact) (adj : L ⊣ i)
    [Projective (L.obj S.X₃)] (hm : Mono (L.map S.f)) :
    Nonempty (S.map L).Splitting := by
    haveI := adj.isLeftAdjoint
    have hs : (S.map L).ShortExact :=
      { exact := h.exact.map_of_epi_of_preservesCokernel L h.epi_g (by infer_instance)
        mono_f := hm
        epi_g := by have := h.epi_g; exact L.map_epi S.g }
    haveI : Projective (S.map L).X₃ := ‹Projective (L.obj S.X₃)›
    exact ⟨hs.splittingOfProjective⟩

-- Apply extension to the adjoint of the identity of L(S.X₁) to get a retraction.
lemma spl {S : ShortComplex B} (h : S.ShortExact) [Projective S.X₂]
    (adj : L ⊣ i) [Projective (L.obj S.X₃)] :
    (∀ Y : A, Subsingleton (Ext S.X₃ (i.obj Y) 1)) ↔ Mono (L.map S.f) := by
  constructor
  · intro e
    obtain ⟨z, hz⟩ := (first h _).mp (e (L.obj S.X₁)) (adj.homEquiv _ _ (𝟙 _))
    obtain ⟨r, rfl⟩ := (adj.homEquiv _ _).surjective z
    rw [← adj.homEquiv_naturality_left] at hz
    have h' : L.map S.f ≫ r = 𝟙 _ := (adj.homEquiv _ _).injective hz
    have : Mono (L.map S.f ≫ r) := by rw [h']; infer_instance
    exact mono_of_mono _ r
  · intro hm Y
    obtain ⟨s⟩ := splitMapped h adj hm
    apply (first h _).mpr
    intro x
    obtain ⟨g, rfl⟩ := (adj.homEquiv _ _).surjective x
    let r : L.obj S.X₂ ⟶ L.obj S.X₁ := s.r
    have hr : L.map S.f ≫ r = 𝟙 _ := s.f_r
    refine ⟨adj.homEquiv _ _ (r ≫ g), ?_⟩
    rw [← adj.homEquiv_naturality_left, ← Category.assoc, hr, Category.id_comp]

lemma nextProjective {S : ShortComplex B} (h : S.ShortExact) [Projective S.X₂]
    (adj : L ⊣ i) [i.PreservesEpimorphisms] [Projective (L.obj S.X₃)]
    (hm : Mono (L.map S.f)) : Projective (L.obj S.X₁) := by
  obtain ⟨s⟩ := splitMapped h adj hm
  haveI := adj.map_projective _ ‹Projective S.X₂›
  exact Retract.projective (show Retract (L.obj S.X₁) (L.obj S.X₂) from
    ⟨L.map S.f, s.r, s.f_r⟩)

lemma monoDesc (L : B ⥤ A) [L.PreservesZeroMorphisms] [L.IsLeftAdjoint]
    {X Y Z : B} (a : X ⟶ Y) (b : Y ⟶ Z) (w : a ≫ b = 0) :
    (ShortComplex.mk (L.map a) (L.map b) (by rw [← L.map_comp, w, L.map_zero])).Exact ↔
      Mono (L.map (cokernel.desc a b w)) := by
  rw [ShortComplex.exact_iff_mono_cokernel_desc, ← mono_comp_iff_of_isIso (cokernelComparison a L)]
  dsimp only
  apply iff_of_eq
  congr 1
  apply (cancel_epi (cokernel.π (L.map a))).mp
  simp [← L.map_comp]

lemma nextSeq {X Y Z T : B} {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ T} [Epi c]
    {w : a ≫ b = 0} {v : b ≫ c = 0}
    (ha : (ShortComplex.mk a b w).Exact) (hb : (ShortComplex.mk b c v).Exact) :
    (ShortComplex.mk (cokernel.desc a b w) c (by
      rw [← cancel_epi (cokernel.π a), cokernel.π_desc_assoc, v, comp_zero])).ShortExact := by
  refine { mono_f := ha.mono_cokernelDesc, exact := ?_ }
  let φ : ShortComplex.mk b c v ⟶ ShortComplex.mk (cokernel.desc a b w) c (by
      rw [← cancel_epi (cokernel.π a), cokernel.π_desc_assoc, v, comp_zero]) :=
    ShortComplex.homMk (cokernel.π a) (𝟙 _) (𝟙 _) (by simp) (by simp)
  haveI : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π a))
  haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 Z))
  haveI : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 T))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hb

lemma rangeSucc (p : ℕ → Prop) (n : ℕ) :
    (∀ k < n + 1, p k) ↔ p 0 ∧ ∀ k < n, p (k + 1) :=
  ⟨fun h => ⟨h 0 (Nat.succ_pos _), fun k hk => h _ (Nat.succ_lt_succ hk)⟩,
    fun h k => by cases k with
    | zero => exact fun _ => h.1
    | succ k => exact fun hk => h.2 k (Nat.lt_of_succ_lt_succ hk)⟩

-- Work with the tail starting at j, augmented onto Z. Compare the first n positive
-- degrees simultaneously: the first gives a splitting, so the next augmentation
-- target still becomes projective under L. Dimension shifting handles the rest.
lemma criterion [i.PreservesEpimorphisms] (adj : L ⊣ i)
    {X : B} (Q : ProjectiveResolution X) (n j : ℕ)
    {Z : B} (c : Q.complex.X j ⟶ Z) [Epi c] [Projective (L.obj Z)]
    (w : Q.complex.d (j + 1) j ≫ c = 0) (hc : (ShortComplex.mk _ _ w).Exact) :
    (∀ k < n, ∀ Y : A, Subsingleton (Ext Z (i.obj Y) (k + 1))) ↔
    (∀ k < n, IsZero (((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).homology
      (j + k + 1))) := by
  induction n generalizing j Z with
  | zero => simp
  | succ n ih =>
    haveI := adj.isLeftAdjoint
    have hs := nextSeq (Q.exact_succ j) hc
    let a := Q.complex.d (j + 2) (j + 1)
    let b := Q.complex.d (j + 1) j
    have hab : a ≫ b = 0 := Q.complex.d_comp_d _ _ _
    let S := ShortComplex.mk (cokernel.desc a b hab) c (by
      rw [← cancel_epi (cokernel.π a), cokernel.π_desc_assoc, w, comp_zero])
    have hS : S.ShortExact := hs
    haveI : Projective S.X₂ := Q.projective j
    haveI : Projective (L.obj S.X₃) := ‹Projective (L.obj Z)›
    have hm : IsZero (((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).homology
        (j + 0 + 1)) ↔ Mono (L.map S.f) := by
      rw [← HomologicalComplex.exactAt_iff_isZero_homology,
        HomologicalComplex.exactAt_iff' _ (j + 2) _ j (by simp) (by simp)]
      exact monoDesc L a b hab
    rw [rangeSucc, rangeSucc, hm]
    have e : (∀ Y : A, Subsingleton (Ext Z (i.obj Y) (0 + 1))) ↔ Mono (L.map S.f) :=
      spl hS adj
    rw [e]
    apply and_congr_right
    intro h
    haveI : Projective (L.obj (cokernel a)) := nextProjective hS adj h
    have ih' := ih (j + 1) (cokernel.π a) (cokernel.condition a) (ShortComplex.exact_cokernel a)
    refine Iff.trans ?_ (ih'.trans ?_)
    · exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun Y => shift hS _ k
    · simp only [Nat.add_succ, Nat.succ_add]

lemma resolution [i.PreservesEpimorphisms] (adj : L ⊣ i)
    {X : B} [Projective (L.obj X)] (Q : ProjectiveResolution X) (n : ℕ) :
    (∀ k < n, ∀ Y : A, Subsingleton (Ext X (i.obj Y) (k + 1))) ↔
    (∀ k < n, IsZero (((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).homology
      (k + 1))) := by
  let c : Q.complex.X 0 ⟶ X := Q.π.f 0
  haveI : Epi c := inferInstanceAs (Epi (Q.π.f 0))
  have e := criterion adj Q n 0 c Q.complex_d_comp_π_f_zero Q.exact₀
  simpa only [Nat.zero_add] using e

-- Adapted from Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective,
-- Functor.mapExt_bijective_of_preservesProjectiveObjects: only relative vanishing is needed.
lemma bij [HasExt.{v₁} A] [EnoughProjectives A] (F : A ⥤ B) [F.Additive] [F.Full]
    [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ (P : A) [Projective P] (Y : A) (k : ℕ),
      Subsingleton (Ext (F.obj P) (F.obj Y) (k + 1))) (X Y : A) (n : ℕ) :
    Function.Bijective (F.mapExtAddHom X Y n) := by
  induction n generalizing X with
  | zero => simpa [Ext.mapExactFunctor₀] using ⟨Functor.Faithful.map_injective, Functor.Full.map_surjective⟩
  | succ n hn =>
    let P : ProjectivePresentation X := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (kernel.condition P.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    haveI : Projective S.X₂ := P.projective
    haveI : Subsingleton (Ext (S.map F).X₂ (F.obj Y) (n + 1)) := h S.X₂ Y n
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (F.mapExtAddHom S.X₂ Y n) (F.mapExtAddHom S.X₁ Y n) (F.mapExtAddHom S.X₃ Y (n + 1))
      (by ext x; simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl)
      (by ext x; simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]; rfl)
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' hS Y n (n + 1) (add_comm 1 n)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' (hS.map F) (F.obj Y) n (n + 1) (add_comm 1 n)))
      (hn _).surjective (hn _)
      (fun x ↦ Ext.contravariant_sequence_exact₃ hS _ x (Ext.eq_zero_of_projective _) (add_comm 1 n))
      (fun y ↦ Ext.contravariant_sequence_exact₃ (hS.map F) _ y (Subsingleton.elim _ _) (add_comm 1 n))

-- Reduction mod two cannot extend across multiplication by two.
lemma nonvanish : ¬ Subsingleton (Ext (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 2)) 1) := by
  let f := ModuleCat.ofHom (LinearMap.mul ℤ ℤ 2)
  let g := ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have w : f ≫ g = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    change ((2 * x : ℤ) : ZMod 2) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)
  let S := ShortComplex.mk f g w
  have h : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      change ℤ at x
      change (x : ZMod 2) = 0 at hx
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
      exact ⟨a, ha.symm⟩
    · rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy
    · rw [ModuleCat.epi_iff_surjective]
      exact ZMod.intCast_surjective (n := 2)
  haveI : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of ℤ ℤ))
  intro e
  obtain ⟨z, hz⟩ := (first h (ModuleCat.of ℤ (ZMod 2))).mp e g
  let t : ℤ →ₗ[ℤ] ZMod 2 := z.hom
  have he := ConcreteCategory.congr_hom hz (1 : ℤ)
  change t (2 * 1) = ((1 : ℤ) : ZMod 2) at he
  rw [two_mul, map_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, Int.cast_one] at he
  exact zero_ne_one he

lemma exampleTwo (Q : ProjectiveResolution (ModuleCat.of ℤ (ZMod 2))) :
    ¬ IsZero ((((ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj Q.complex).homology 1) := by
  intro h
  have he := (resolution (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod 2))) Q 1).mpr
    (by
      intro k hk
      obtain rfl : k = 0 := by omega
      exact h)
  have e : (ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)) = ModuleCat.of ℤ (ZMod 2) := by
    change @ModuleCat.of ℤ _ (ZMod 2) _ (Module.compHom (ZMod 2) (Int.castRingHom (ZMod 2))) = _
    congr 1
    exact Subsingleton.elim _ _
  specialize he 0 (by decide) (ModuleCat.of (ZMod 2) (ZMod 2))
  rw [e] at he
  exact nonvanish he

end Criterion

theorem OMA.solution : type_of% @OMA.S_mo_498370.main := by
  constructor
  · intro A _ _ _ _ B _ _ _ _ i _ _ _ _ _ L _ adj
    constructor
    · constructor
      · intro h P hp Y k
        haveI := Ext.subsingleton_of_projective P Y k
        exact (h P Y (k + 1)).surjective.subsingleton
      · exact Criterion.bij i
    · have hp (P : A) [Projective P] : Projective (L.obj (i.obj P)) :=
        Projective.of_iso (asIso (adj.counit.app P)).symm (by infer_instance)
      constructor
      · intro h P _ Q k
        haveI := hp P
        exact (Criterion.resolution adj Q (k + 1)).mp (fun n _ Y => h P Y n) k (Nat.lt_succ_self _)
      · intro h P _ Y k
        haveI := hp P
        let Q := ProjectiveResolution.of (i.obj P)
        exact (Criterion.resolution adj Q (k + 1)).mpr (fun n _ => h P Q n) k (Nat.lt_succ_self _) Y
  · exact Criterion.exampleTwo
