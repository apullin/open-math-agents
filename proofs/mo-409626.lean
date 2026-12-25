import OMAStatements.S_mo_409626

-- Problem: mo-409626
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_409626
namespace TwoTerm
noncomputable section
universe u
variable {R : Type u} [CommRing R]

-- Change projective presentations by splitting the new kernel off P × ker π.
theorem projective_kernel {H P : Type u} [AddCommGroup H] [Module R H]
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    (h : HasProjDimAtMostOne R H) (e : P →ₗ[R] H) (he : Function.Surjective e) :
    Module.Projective R (LinearMap.ker e) := by
  obtain ⟨Q, K, _, _, _, _, _, _, j, π, hj, hπ, hker⟩ := h
  haveI : Module.Projective R (LinearMap.ker π) := by
    rw [← hker]
    exact Module.Projective.of_equiv (LinearEquiv.ofInjective j hj)
  obtain ⟨a, ha⟩ := Module.projective_lifting_property π e hπ
  obtain ⟨b, hb⟩ := Module.projective_lifting_property e π he
  have A (x : P) : π (a x) = e x := DFunLike.congr_fun ha x
  have B (y : Q) : e (b y) = π y := DFunLike.congr_fun hb y
  let i : LinearMap.ker e →ₗ[R] P × LinearMap.ker π :=
    (LinearMap.ker e).subtype.prod ((a.domRestrict (LinearMap.ker e)).codRestrict
      (LinearMap.ker π) fun x => show π (a x) = 0 from (A x).trans x.property)
  let s : P × LinearMap.ker π →ₗ[R] LinearMap.ker e :=
    ((LinearMap.id - b.comp a).coprod (b.domRestrict (LinearMap.ker π))).codRestrict
      (LinearMap.ker e) fun ⟨x, y⟩ => by
        change e (x - b (a x) + b y) = 0
        rw [map_add, map_sub, B, A, B, show π y = 0 from y.property, sub_self, add_zero]
  apply Module.Projective.of_split i s
  exact LinearMap.ext fun x => Subtype.ext (sub_add_cancel (x : P) (b (a x)))

-- Bundle the instances so the supported pieces compute at concrete indices.
structure Piece (R : Type u) [CommRing R] where
  V : Type u
  [add : AddCommGroup V]
  [modR : Module R V]
  [proj : Module.Projective R V]

instance (C : Piece R) : AddCommGroup C.V := C.add
instance (C : Piece R) : Module R C.V := C.modR
instance (C : Piece R) : Module.Projective R C.V := C.proj

section
variable {P H : Type u} [Ring P] [Algebra R P] [Ring H] [Algebra R H]
    (e : P →ₐ[R] H)

abbrev I := LinearMap.ker e.toLinearMap

def actL : P →ₗ[R] I e →ₗ[R] I e :=
  LinearMap.mk₂ R (fun x y => ⟨x * y.val, by
    change e (x * y.val) = 0
    rw [map_mul, show e y.val = 0 from y.property, mul_zero]⟩)
    (fun x z y => Subtype.ext (add_mul x z y.val))
    (fun r x y => Subtype.ext (smul_mul_assoc r x y.val))
    (fun x y z => Subtype.ext (mul_add x y.val z.val))
    (fun r x y => Subtype.ext (mul_smul_comm r x y.val))

def actR : I e →ₗ[R] P →ₗ[R] I e :=
  LinearMap.mk₂ R (fun x y => ⟨x.val * y, by
    change e (x.val * y) = 0
    rw [map_mul, show e x.val = 0 from x.property, zero_mul]⟩)
    (fun x z y => Subtype.ext (add_mul x.val z.val y))
    (fun r x y => Subtype.ext (smul_mul_assoc r x.val y))
    (fun x y z => Subtype.ext (mul_add x.val y z))
    (fun r x y => Subtype.ext (mul_smul_comm r x.val y))

variable [Module.Projective R P] [Module.Projective R (I e)]

def piece (p q : ℤ) : Piece R :=
  if p = 0 ∧ q = 0 then ⟨P⟩
  else if p = 1 ∧ q = 0 then ⟨I e⟩
  else ⟨(⊥ : Submodule R P)⟩

def diff (p q : ℤ) : (piece e p q).V →ₗ[R] (piece e (p - 1) q).V := by
  by_cases h : p = 1 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩
    exact (I e).subtype
  · exact 0

def mult (p q r s : ℤ) :
    (piece e p q).V →ₗ[R] (piece e r s).V →ₗ[R] (piece e (p+r) (q+s)).V := by
  by_cases h : p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact LinearMap.mul R P
  by_cases h : p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 0
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact actR e
  by_cases h : p = 0 ∧ q = 0 ∧ r = 1 ∧ s = 0
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact actL e
  exact 0

def model : MinimalBoundedDAInftyAlgebra R where
  carrier p q := (piece e p q).V
  horiz_support p q hp hp' := by simp [piece, hp, hp']; infer_instance
  vert_support p q hq := by simp [piece, hq]; infer_instance
  m01 _ _ := 0
  m11 := diff e
  m02 := mult e
  m _ _ _ _ _ := 0
  one := (1 : P)
  minimal _ _ := rfl
  bounded _ _ _ _ _ _ := rfl
  m11_sq p q x := by
    by_cases h : p = 1 ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩
      rfl
    · have hd : diff e p q = 0 := by simp [diff, h]
      rw [hd, LinearMap.zero_apply, map_zero]
  m11_leibniz_10 _ _ := rfl
  m11_leibniz_01 _ _ := rfl
  m11_leibniz_11 _ _ := Subtype.ext rfl
  m02_assoc_000 x y z := @mul_assoc P _ x y z
  m02_assoc_100 x y z := Subtype.ext (@mul_assoc P _ (x : I e).val y z)
  m02_assoc_010 x y z := Subtype.ext (@mul_assoc P _ x (y : I e).val z)
  m02_assoc_001 x y z := Subtype.ext (@mul_assoc P _ x y (z : I e).val)
  m02_one_left_0 x := @one_mul P _ x
  m02_one_right_0 x := @mul_one P _ x
  m02_one_left_1 x := Subtype.ext (@one_mul P _ (x : I e).val)
  m02_one_right_1 x := Subtype.ext (@mul_one P _ (x : I e).val)

end

variable {A : DGAlgebra R}

theorem same_class (x y : A.cyclesZero) :
    A.mkHZero x = A.mkHZero y ↔ ∃ z ∈ A.grade 1, A.d z = x.val - y.val :=
  A.boundariesCon.eq

theorem zero_class (x : A.cyclesZero) :
    A.mkHZero x = 0 ↔ ∃ z ∈ A.grade 1, A.d z = x.val := by
  rw [← map_zero A.mkHZero, same_class]
  simp

theorem realize {P : Type u} [Ring P] [Algebra R P] [Module.Projective R P]
    (e : P →ₐ[R] A.HZero) [Module.Projective R (I e)] (he : Function.Surjective e)
    (hq : A.HasHomologyConcentratedInZero) (hs : A.HasAlgebraSection) :
    HasMinimalBoundedDAInftyModel A := by
  obtain ⟨s, hs⟩ := hs
  have sec (x : A.HZero) : A.mkHZero (s x) = x := DFunLike.congr_fun hs x
  let f := A.cyclesZero.val.comp (s.comp e)
  refine ⟨model e, ⟨{
    f00 := f.toLinearMap
    f00_mem := fun x => (s (e x)).property.1
    f00_one := map_one f
    f00_mul := map_mul f
    f00_d := fun x => (s (e x)).property.2
    f00_m11 := ?_
    h10_zero := ?_
    h00_inj := ?_
    h00_surj := ?_
    hq_zero := hq }⟩⟩
  · change ∀ x : I e, (s (e x.val)).val = 0
    intro x
    rw [show e x.val = 0 from x.property, map_zero]
    rfl
  · exact (I e).subtype_injective
  · change ∀ x : P, (∃ y ∈ A.grade 1, A.d y = (s (e x)).val) →
      ∃ z : I e, z.val = x
    intro x hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    change e x = 0
    rw [← sec (e x), zero_class]
    exact hx
  · intro x hx dx
    let c : A.cyclesZero := ⟨x, hx, dx⟩
    obtain ⟨w, hw⟩ := he (A.mkHZero c)
    exact ⟨w, (same_class c (s (e w))).mp (by rw [sec, hw])⟩

theorem sufficient (hq : A.HasHomologyConcentratedInZero) (hs : A.HasAlgebraSection)
    (hp : HasProjDimAtMostOne R A.HZero) : HasMinimalBoundedDAInftyModel A := by
  let e : FreeAlgebra R A.HZero →ₐ[R] A.HZero := FreeAlgebra.lift R id
  have he : Function.Surjective e := fun x => ⟨FreeAlgebra.ι R x, FreeAlgebra.lift_ι_apply id x⟩
  haveI : Module.Projective R (I e) := projective_kernel hp e.toLinearMap he
  exact realize e he hq hs

-- A linear map constant on the fibers of a surjection descends linearly.
theorem descend {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z] (π : X →ₗ[R] Y) (f : X →ₗ[R] Z)
    (hs : Function.Surjective π) (hk : LinearMap.ker π ≤ LinearMap.ker f) :
    ∃ s : Y →ₗ[R] Z, ∀ x, s (π x) = f x := by
  let g := Function.surjInv hs
  have hg := Function.surjInv_eq hs
  have h (x : X) : f (g (π x)) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    apply LinearMap.mem_ker.mp
    apply hk
    rw [LinearMap.mem_ker, map_sub, hg, sub_self]
  refine ⟨{
    toFun := fun y => f (g y)
    map_add' := ?_
    map_smul' := ?_ }, h⟩
  · rintro y z
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨w, rfl⟩ := hs z
    rw [← map_add, h, h, h, map_add]
  · intro r y
    obtain ⟨x, rfl⟩ := hs y
    simp only [RingHom.id_apply, ← map_smul π, h, map_smul f]

theorem necessary (hm : HasMinimalBoundedDAInftyModel A) :
    A.HasHomologyConcentratedInZero ∧ A.HasAlgebraSection ∧
    HasProjDimAtMostOne R A.HZero := by
  obtain ⟨M, ⟨F⟩⟩ := hm
  let f : M.carrier 0 0 →ₗ[R] A.cyclesZero :=
    F.f00.codRestrict A.cyclesZero.toSubmodule fun x => ⟨F.f00_mem x, F.f00_d x⟩
  let π := A.mkHZero.toLinearMap.comp f
  have surj : Function.Surjective π := by
    intro a
    obtain ⟨c, rfl⟩ := A.boundariesCon.mk'_surjective a
    obtain ⟨w, hw⟩ := F.h00_surj c.val c.property.1 c.property.2
    exact ⟨w, ((same_class c (f w)).mpr hw).symm⟩
  have killed : LinearMap.range (M.m11 1 0) ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (Subtype.ext (F.f00_m11 x))
  have ker : LinearMap.ker π ≤ LinearMap.range (M.m11 1 0) := by
    intro x hx
    exact F.h00_inj x ((zero_class (f x)).mp hx)
  have exactness : LinearMap.range (M.m11 1 0) = LinearMap.ker π := by
    refine le_antisymm (fun x hx => ?_) ker
    change A.mkHZero (f x) = 0
    rw [LinearMap.mem_ker.mp (killed hx), map_zero]
  refine ⟨F.hq_zero, ?_, M.carrier 0 0, M.carrier 1 0, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, M.m11 1 0, π,
    F.h10_zero, surj, exactness⟩
  obtain ⟨s, hs⟩ := descend π f surj (ker.trans killed)
  have unit : f M.one = 1 := Subtype.ext F.f00_one
  have prod (x y) : f (M.m02 0 0 0 0 x y) = f x * f y := Subtype.ext (F.f00_mul x y)
  have s1 : s 1 = 1 := by
    have h1 : π M.one = 1 := by
      change A.mkHZero (f M.one) = 1
      rw [unit, map_one]
    rw [← h1, hs, unit]
  have sm (a b) : s (a * b) = s a * s b := by
    obtain ⟨x, rfl⟩ := surj a
    obtain ⟨y, rfl⟩ := surj b
    have hxy : π (M.m02 0 0 0 0 x y) = π x * π y := by
      change A.mkHZero (f _) = A.mkHZero (f x) * A.mkHZero (f y)
      rw [prod, map_mul]
    rw [← hxy, hs, hs, hs, prod]
  refine ⟨AlgHom.ofLinearMap s s1 sm, ?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨x, rfl⟩ := surj a
  exact congrArg A.mkHZero (hs x)

end
end TwoTerm

theorem OMA.solution : type_of% @OMA.S_mo_409626.main := by
  intro R _ A
  exact ⟨TwoTerm.necessary, fun ⟨hq, hs, hp⟩ => TwoTerm.sufficient hq hs hp⟩
