import OMAStatements.S_mo_323927

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace OMA.Mo323927

-- The coordinates are H, X, A, B, C, D. The last four span an abelian ideal.
-- H acts with weights 1, 10, 11, 12, 13 on X, A, B, C, D.
private abbrev G := Fin 6 → ℂ
private def br (x y : G) : G :=
  ![0,
    x 0 * y 1 - y 0 * x 1,
    10 * (x 0 * y 2 - y 0 * x 2),
    11 * (x 0 * y 3 - y 0 * x 3) + (x 1 * y 2 - y 1 * x 2),
    12 * (x 0 * y 4 - y 0 * x 4) + (x 1 * y 3 - y 1 * x 3),
    13 * (x 0 * y 5 - y 0 * x 5) + (x 1 * y 4 - y 1 * x 4)]

local instance : LieRing G where
  bracket := br
  add_lie x y z := by ext i; fin_cases i <;> simp [br] <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp [br] <;> ring
  lie_self x := by ext i; fin_cases i <;> simp [br]
  leibniz_lie x y z := by
    change br x (br y z) = br (br x y) z + br y (br x z)
    funext i
    fin_cases i <;> simp [br] <;> ring

local instance : LieAlgebra ℂ G where
  lie_smul r x y := by
    change br x (r • y) = r • br x y
    funext i
    fin_cases i <;> simp [br] <;> ring

private lemma bracket_def (x y : G) : ⁅x, y⁆ = br x y := rfl

private def b := Pi.basisFun ℂ (Fin 6)

private lemma basis_coord (i j : Fin 6) :
    b i j = if i = j then 1 else 0 := by
  simp [b, Pi.basisFun_apply, Pi.single_apply, eq_comm]

private lemma trace_ad (x : G) : LinearMap.trace ℂ G (LieAlgebra.ad ℂ G x) = 47 * x 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  unfold b
  simp [Matrix.trace, LieAlgebra.ad_apply,
    Fin.sum_univ_succ, bracket_def, br, Pi.single_apply]
  ring

private def wt : Fin 6 → ℂ := ![0, 1, 10, 11, 12, 13]
private def sh : Fin 6 → G := ![0, 0, b 3, b 4, b 5, 0]

private lemma br_bh (i : Fin 6) : ⁅b 0, b i⁆ = wt i • b i := by
  change br (b 0) (b i) = _
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [br, wt, basis_coord, Fin.ext_iff]

private lemma br_bx (i : Fin 6) (hi : i ≠ 0) : ⁅b 1, b i⁆ = sh i := by
  change br (b 1) (b i) = _
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [br, sh, b, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff] at *

private lemma coord_v0 (i : Fin 4) : b i.succ.succ 0 = 0 := by
  simp [basis_coord, Fin.succ_ne_zero]
private lemma coord_v1 (i : Fin 4) : b i.succ.succ 1 = 0 := by
  have hi : i.succ.succ ≠ (1 : Fin 6) := by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_one] at h'
    omega
  simp [basis_coord, hi]

private lemma br_vv (i j : Fin 4) : ⁅b i.succ.succ, b j.succ.succ⁆ = 0 := by
  change br (b i.succ.succ) (b j.succ.succ) = _
  funext k
  fin_cases k <;> simp [br, coord_v0, coord_v1]

private abbrev U := UniversalEnvelopingAlgebra ℂ G
local instance : LieRing U := LieRing.ofAssociativeRing
private def gen (i : Fin 6) : U := UniversalEnvelopingAlgebra.ι ℂ (b i)
private lemma gen_comm (i j : Fin 6) :
    gen i * gen j - gen j * gen i = UniversalEnvelopingAlgebra.ι ℂ ⁅b i, b j⁆ :=
  ((UniversalEnvelopingAlgebra.ι ℂ).map_lie (b i) (b j)).symm

-- A polynomial representation: H and X act by multiplication plus a derivation,
-- and the four ideal generators act by multiplication alone.
private abbrev P := MvPolynomial (Fin 6) ℂ
private abbrev D := Derivation ℂ P P
local instance : LieRing (Module.End ℂ P) := LieRing.ofAssociativeRing
private def z (i : Fin 6) : P := MvPolynomial.X i
private def eul : D := MvPolynomial.mkDerivation ℂ fun i => wt i • z i
private def raiseVar : Fin 6 → P := ![0, 0, z 3, z 4, z 5, 0]
private def raise : D := MvPolynomial.mkDerivation ℂ raiseVar

private lemma eul_z (i : Fin 6) : eul (z i) = wt i • z i :=
  MvPolynomial.mkDerivation_X _ _ i
private lemma raise_z (i : Fin 6) : raise (z i) = raiseVar i :=
  MvPolynomial.mkDerivation_X _ _ i

private lemma eul_raise : ⁅eul, raise⁆ = raise := by
  apply MvPolynomial.derivation_ext
  intro i
  change ⁅eul, raise⁆ (z i) = raise (z i)
  rw [Derivation.commutator_apply, eul_z, raise_z, Derivation.map_smul, raise_z]
  fin_cases i
  · simp [raiseVar]
  · simp [raiseVar]
  · change eul (z 3) - (10 : ℂ) • z 3 = z 3
    rw [eul_z, ← sub_smul]
    change (11 - 10 : ℂ) • z 3 = z 3
    norm_num
  · change eul (z 4) - (11 : ℂ) • z 4 = z 4
    rw [eul_z, ← sub_smul]
    change (12 - 11 : ℂ) • z 4 = z 4
    norm_num
  · change eul (z 5) - (12 : ℂ) • z 5 = z 5
    rw [eul_z, ← sub_smul]
    change (13 - 12 : ℂ) • z 5 = z 5
    norm_num
  · simp [raiseVar]

private def varLin : G →ₗ[ℂ] P where
  toFun x := ∑ i, x i • z i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [smul_smul, Finset.smul_sum]

private lemma varLin_b (i : Fin 6) : varLin (b i) = z i := by
  change (∑ j, b i j • z j) = z i
  simp [basis_coord]

private def delta (a : G) : D := a 0 • eul + a 1 • raise

private lemma delta_lie (a c : G) : ⁅delta a, delta c⁆ = delta (br a c) := by
  apply Derivation.ext
  intro p
  have hh : eul (raise p) - raise (eul p) = raise p := by
    rw [← Derivation.commutator_apply, eul_raise]
  rw [Derivation.commutator_apply]
  simp only [delta, Derivation.add_apply, Derivation.smul_apply, map_add,
    Derivation.map_smul, br, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul,
    zero_add]
  rw [sub_eq_iff_eq_add.mp hh]
  module

private lemma delta_varLin (a c : G) :
    delta a (varLin c) - delta c (varLin a) = varLin (br a c) := by
  simp only [delta, Derivation.add_apply, Derivation.smul_apply, varLin,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ]
  simp [eul_z, raise_z, wt, raiseVar, br, Algebra.smul_def]
  ring

private def op (a : P) (d : D) : Module.End ℂ P := LinearMap.mulLeft ℂ a + d.toLinearMap

private lemma op_apply (a : P) (d : D) (q : P) : op a d q = a * q + d q := rfl

private lemma op_lie (a c : P) (d f : D) :
    ⁅op a d, op c f⁆ = op (d c - f a) ⁅d, f⁆ := by
  apply LinearMap.ext
  intro q
  simp [Ring.lie_def, Module.End.mul_apply, op_apply, Derivation.commutator_apply,
    Derivation.leibniz]
  ring

private def actionLin : G →ₗ[ℂ] Module.End ℂ P where
  toFun x := op (varLin x) (delta x)
  map_add' x y := by
    apply LinearMap.ext
    intro q
    simp [op_apply, delta, add_smul, add_mul]
    abel
  map_smul' r x := by
    apply LinearMap.ext
    intro q
    simp [op_apply, delta, smul_add, smul_smul]

private def action : G →ₗ⁅ℂ⁆ Module.End ℂ P :=
  { actionLin with
    map_lie' := by
      intro a c
      change op (varLin (br a c)) (delta (br a c)) =
        ⁅op (varLin a) (delta a), op (varLin c) (delta c)⁆
      rw [op_lie, delta_varLin, delta_lie] }

private def ρ : U →ₐ[ℂ] Module.End ℂ P := UniversalEnvelopingAlgebra.lift ℂ action

private lemma rho_gen (i : Fin 6) : ρ (gen i) = op (z i) (delta (b i)) := by
  rw [gen, ρ, UniversalEnvelopingAlgebra.lift_ι_apply]
  change op (varLin (b i)) (delta (b i)) = _
  rw [varLin_b]

private lemma rho_h (q : P) : ρ (gen 0) q = z 0 * q + eul q := by
  simp [rho_gen, op_apply, delta, basis_coord]
private lemma rho_x (q : P) : ρ (gen 1) q = z 1 * q + raise q := by
  simp [rho_gen, op_apply, delta, basis_coord]
private lemma rho_v (i : Fin 4) (q : P) : ρ (gen i.succ.succ) q = z i.succ.succ * q := by
  simp [rho_gen, op_apply, delta, coord_v0, coord_v1]

private def symbol : U →ₗ[ℂ] P where
  toFun u := ρ u 1
  map_add' u v := by simp
  map_smul' r u := by simp

private lemma symbol_apply (u : U) : symbol u = ρ u 1 := rfl


private abbrev V := MvPolynomial (Fin 4) ℂ
private abbrev VX := Polynomial V
private abbrev VXH := Polynomial VX
private def vg (i : Fin 4) : U := gen i.succ.succ
private def vsub : Subalgebra ℂ U := Algebra.adjoin ℂ (Set.range vg)

local instance : IsMulCommutative vsub := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have h := gen_comm i.succ.succ j.succ.succ
  rw [br_vv, map_zero] at h
  exact sub_eq_zero.mp h

open scoped IsMulCommutative in
private def inc : V →ₐ[ℂ] U :=
  vsub.val.comp (MvPolynomial.aeval fun i => (⟨vg i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : vsub))

private lemma inc_X (i : Fin 4) : inc (MvPolynomial.X i) = vg i := by
  simp [inc]

private lemma rho_inc (p : V) (q : P) :
    ρ (inc p) q = MvPolynomial.rename (fun i : Fin 4 => i.succ.succ) p * q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    change ρ (inc (algebraMap ℂ V a)) q = (MvPolynomial.rename (fun i : Fin 4 => i.succ.succ)) (algebraMap ℂ V a) * q
    simp only [AlgHom.commutes]
    exact Algebra.smul_def a q
  | add p r hp hr =>
    simp [hp, hr, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, Module.End.mul_apply, inc_X, vg, rho_v, hp,
      MvPolynomial.rename_X, mul_assoc]
    rfl

private def vwt : Fin 4 → ℂ := ![10, 11, 12, 13]
private def ve : Derivation ℂ V V :=
  MvPolynomial.mkDerivation ℂ fun i => vwt i • MvPolynomial.X i
private def vrVar : Fin 4 → V := ![MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, 0]
private def vr : Derivation ℂ V V := MvPolynomial.mkDerivation ℂ vrVar

private lemma ve_X (i : Fin 4) : ve (MvPolynomial.X i) = vwt i • MvPolynomial.X i :=
  MvPolynomial.mkDerivation_X _ _ i
private lemma vr_X (i : Fin 4) : vr (MvPolynomial.X i) = vrVar i :=
  MvPolynomial.mkDerivation_X _ _ i

private lemma comm_mul {A : Type*} [Ring A] (g u v : A) :
    g * (u * v) - (u * v) * g = (g * u - u * g) * v + u * (g * v - v * g) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

private lemma inc_comm (g : U) (δ : Derivation ℂ V V)
    (hb : ∀ i, g * vg i - vg i * g = inc (δ (MvPolynomial.X i))) (p : V) :
    g * inc p - inc p * g = inc (δ p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hh := Algebra.commutes (R := ℂ) (A := U) r g
    have hd : δ (MvPolynomial.C r) = 0 :=
      δ.map_algebraMap r
    rw [hd, map_zero]
    apply sub_eq_zero.mpr
    simpa using hh.symm
  | add p q hp hq =>
    rw [map_add, map_add, map_add, mul_add, add_mul, ← hp, ← hq]
    abel
  | mul_X p i hp =>
    rw [map_mul, comm_mul, inc_X, hb, hp, δ.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, ← inc_X]
    have hc : inc (δ p) * inc (MvPolynomial.X i) =
        inc (MvPolynomial.X i) * inc (δ p) := by
      simpa only [map_mul] using congrArg inc (mul_comm (δ p) (MvPolynomial.X i))
    rw [hc, add_comm]

private lemma h_inc (p : V) :
    gen 0 * inc p - inc p * gen 0 = inc (ve p) := by
  apply inc_comm
  intro i
  rw [vg, gen_comm, br_bh, map_smul, ve_X, map_smul, inc_X, vg]
  have hw : wt i.succ.succ = vwt i := by
    fin_cases i <;> rfl
  rw [hw, gen]

private lemma x_inc (p : V) :
    gen 1 * inc p - inc p * gen 1 = inc (vr p) := by
  apply inc_comm
  intro i
  rw [vg, gen_comm, br_bx _ (Fin.succ_ne_zero _), vr_X]
  fin_cases i <;> simp [sh, vrVar, inc_X, vg, gen]

private lemma hx_pow (n : ℕ) :
    gen 0 * gen 1 ^ n - gen 1 ^ n * gen 0 = (n : ℂ) • gen 1 ^ n := by
  have h : gen 0 * gen 1 - gen 1 * gen 0 = gen 1 := by
    simpa [br_bh, wt, gen] using gen_comm 0 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, comm_mul, ih, h, smul_mul_assoc, Nat.cast_succ, add_smul, one_smul]

-- Send a polynomial to its ordered evaluation, with all powers on the right.
private def polyLift {A : Type*} [Semiring A] [Module ℂ A]
    (f : A →ₗ[ℂ] U) (g : U) : Polynomial A →ₗ[ℂ] U where
  toFun p := p.sum fun n a => f a * g ^ n
  map_add' p q := by
    change (p + q).sum (fun n a => f a * g ^ n) = _
    rw [Polynomial.sum_add_index]
    · simp
    · intros; simp [add_mul]
  map_smul' c p := by
    change (c • p).sum (fun n a => f a * g ^ n) =
      c • p.sum (fun n a => f a * g ^ n)
    rw [Polynomial.sum_smul_index' _ _ _ (by simp)]
    simp [Polynomial.sum, Finset.smul_sum]

private lemma polyLift_monomial {A : Type*} [Semiring A] [Module ℂ A]
    (f : A →ₗ[ℂ] U) (g : U) (n : ℕ) (a : A) :
    polyLift f g (Polynomial.monomial n a) = f a * g ^ n := by
  exact Polynomial.sum_monomial_index a (fun n a => f a * g ^ n) (by simp)

private def liftX : VX →ₗ[ℂ] U := polyLift inc.toLinearMap (gen 1)
private def liftH : VXH →ₗ[ℂ] U := polyLift liftX (gen 0)
private def ord (p : V) (m n : ℕ) : U := inc p * gen 1 ^ m * gen 0 ^ n

private lemma liftH_monomial (p : V) (m n : ℕ) :
    liftH (Polynomial.monomial n (Polynomial.monomial m p)) = ord p m n := by
  simp [liftH, liftX, polyLift_monomial, ord]

private lemma liftH_induction {F : VXH → Prop} (p : VXH)
    (add : ∀ q r, F q → F r → F (q + r))
    (mono : ∀ (p : V) (m n : ℕ), F (Polynomial.monomial n (Polynomial.monomial m p))) : F p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact add _ _ hp hq
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add _ _ hp hq
    | monomial m p => exact mono p m n

private lemma envelop_induction {F : U → Prop}
    (scalar : ∀ r, F (algebraMap ℂ U r))
    (ι : ∀ x : G, F (UniversalEnvelopingAlgebra.ι ℂ x))
    (mul : ∀ u v, F u → F v → F (u * v))
    (add : ∀ u v, F u → F v → F (u + v)) (u : U) : F u := by
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective
    (R := TensorAlgebra ℂ G) (α := ℂ) (UniversalEnvelopingAlgebra.ringCon ℂ G) u
  change F (UniversalEnvelopingAlgebra.mkAlgHom ℂ G t)
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact scalar r
  | ι x => exact ι x
  | mul a c ha hc => rw [map_mul]; exact mul _ _ ha hc
  | add a c ha hc => rw [map_add]; exact add _ _ ha hc

private lemma v_mul_ord (i : Fin 4) (p : V) (m n : ℕ) :
    vg i * ord p m n = ord (MvPolynomial.X i * p) m n := by
  simp [ord, map_mul, inc_X, mul_assoc]

private lemma x_mul_ord (p : V) (m n : ℕ) :
    gen 1 * ord p m n = ord p (m+1) n + ord (vr p) m n := by
  have hh := eq_add_of_sub_eq (x_inc p)
  rw [ord, ← mul_assoc, ← mul_assoc, hh]
  simp [ord, add_mul, pow_succ', mul_assoc, add_comm]

private lemma h_mul_ord (p : V) (m n : ℕ) :
    gen 0 * ord p m n = ord p m (n+1) + ord ((m : ℂ) • p) m n + ord (ve p) m n := by
  have hp := eq_add_of_sub_eq (h_inc p)
  have hm := eq_add_of_sub_eq (hx_pow m)
  rw [ord, ← mul_assoc, ← mul_assoc, hp]
  simp only [add_mul, mul_assoc, hm, mul_add, mul_smul_comm, map_smul,
    smul_mul_assoc, ord, pow_succ']
  abel

private lemma gen_mul_range (i : Fin 6) (p : VXH) :
    gen i * liftH p ∈ LinearMap.range liftH := by
  induction p using liftH_induction with
  | add p q hp hq =>
    simpa [mul_add] using (LinearMap.range liftH).add_mem hp hq
  | mono p m n =>
    simp only [liftH_monomial]
    have ho (p : V) (m n : ℕ) : ord p m n ∈ LinearMap.range liftH :=
      ⟨_, liftH_monomial p m n⟩
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · rw [h_mul_ord]
      exact (LinearMap.range liftH).add_mem
        ((LinearMap.range liftH).add_mem (ho _ _ _) (ho _ _ _)) (ho _ _ _)
    · change gen 1 * ord p m n ∈ _
      rw [x_mul_ord]
      exact (LinearMap.range liftH).add_mem (ho _ _ _) (ho _ _ _)
    · change vg j * ord p m n ∈ _
      rw [v_mul_ord]
      exact ho _ _ _

private lemma liftH_surj : Function.Surjective liftH := by
  let K := LinearMap.range liftH
  have h1 : (1 : U) ∈ K := ⟨_, (liftH_monomial 1 0 0).trans (by simp [ord])⟩
  have hp (u : U) : ∀ v ∈ K, u * v ∈ K := by
    induction u using envelop_induction with
    | scalar r =>
      intro v hv
      simpa [Algebra.smul_def] using K.smul_mem r hv
    | ι x =>
      intro v hv
      obtain ⟨p, rfl⟩ := hv
      have hrep := b.sum_repr x
      rw [← hrep, map_sum, Finset.sum_mul]
      apply K.sum_mem
      intro i hi
      rw [map_smul, smul_mul_assoc]
      exact K.smul_mem _ (gen_mul_range i p)
    | mul u v hu hv =>
      intro w hw
      rw [mul_assoc]
      exact hu _ (hv _ hw)
    | add u v hu hv =>
      intro w hw
      rw [add_mul]
      exact K.add_mem (hu _ hw) (hv _ hw)
  intro u
  change u ∈ K
  simpa using hp u 1 h1

private def decode : P ≃ₐ[ℂ] VXH :=
  (MvPolynomial.finSuccEquiv ℂ 5).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv ℂ 4))

private lemma decode_h : decode (z 0) = Polynomial.X := by
  simp [decode, z, MvPolynomial.finSuccEquiv_X_zero]
private lemma decode_x : decode (z 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.finSuccEquiv ℂ 4).toRingEquiv.toRingHom
    ((MvPolynomial.finSuccEquiv ℂ 5) (MvPolynomial.X (Fin.succ (0 : Fin 5)))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  change Polynomial.C ((MvPolynomial.finSuccEquiv ℂ 4) (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero]
private lemma decode_v (i : Fin 4) :
    decode (z i.succ.succ) = Polynomial.C (Polynomial.C (MvPolynomial.X i)) := by
  simp [decode, z, MvPolynomial.finSuccEquiv_X_succ]
private lemma decode_rename (a : V) :
    decode (MvPolynomial.rename (fun i : Fin 4 => i.succ.succ) a) =
      Polynomial.C (Polynomial.C a) := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    change decode ((MvPolynomial.rename (fun i : Fin 4 => i.succ.succ)) (algebraMap ℂ V r)) = _
    rw [AlgHom.commutes, AlgEquiv.commutes]
    rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.rename_X]
    change Polynomial.C (Polynomial.C p) * decode (z i.succ.succ) = _
    rw [decode_v]

private lemma h_pow_act (p : P) (c : ℂ) (hp : eul p = c • p) (n : ℕ) :
    ρ (gen 0 ^ n) p = (z 0 + algebraMap ℂ P c) ^ n * p := by
  have h0 : eul (z 0 + algebraMap ℂ P c) = 0 := by
    simp [eul_z, wt]
  have hpow (m : ℕ) : eul ((z 0 + algebraMap ℂ P c) ^ m) = 0 := by
    rw [eul.leibniz_pow, h0]
    simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, rho_h,
      eul.leibniz, hp, hpow, pow_succ']
    simp [Algebra.smul_def]
    ring

private lemma x_pow_fixed (p : P) (hp : raise p = 0) (n : ℕ) :
    ρ (gen 1 ^ n) p = z 1 ^ n * p := by
  have hpow (m : ℕ) : raise (z 1 ^ m) = 0 := by
    rw [raise.leibniz_pow, raise_z]
    simp [raiseVar]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, rho_x,
      raise.leibniz, hp, hpow, pow_succ']
    simp [mul_assoc]

private lemma x_pow_z4 (n : ℕ) :
    ρ (gen 1 ^ n) (z 4) = z 1 ^ n * z 4 + (n : P) * z 1 ^ (n-1) * z 5 := by
  have hpow (m : ℕ) : raise (z 1 ^ m) = 0 := by
    rw [raise.leibniz_pow, raise_z]
    simp [raiseVar]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, rho_x]
    simp only [map_add, raise.leibniz, hpow, raise_z, Derivation.map_natCast,
      raiseVar, Matrix.cons_val, smul_eq_mul, mul_zero, add_zero, pow_succ',
      Nat.cast_succ, Nat.add_sub_cancel]
    cases n <;> push_cast <;> simp only [pow_zero, pow_succ'] <;> ring

-- Evaluation on 1 decodes each ordered product back to its polynomial.
private lemma symbol_liftH (p : VXH) : decode (symbol (liftH p)) = p := by
  induction p using liftH_induction with
  | add p q hp hq => simp [hp, hq]
  | mono a m n =>
    rw [liftH_monomial, symbol_apply]
    simp only [ord, map_mul, Module.End.mul_apply, rho_inc]
    have h1 : eul (1 : P) = (0 : ℂ) • (1 : P) := by simp
    rw [h_pow_act _ _ h1]
    simp only [map_zero, add_zero, mul_one]
    have hx : raise (z 0 ^ n) = 0 := by
      simp [raise.leibniz_pow, raise_z, raiseVar]
    rw [x_pow_fixed _ hx]
    simp [decode_rename, decode_h, decode_x, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]

private lemma liftH_inj : Function.Injective liftH := fun p q hpq => by
  simpa only [symbol_liftH] using congrArg (fun u => decode (symbol u)) hpq

private lemma liftH_C (p : VX) : liftH (Polynomial.C p) = liftX p := by
  rw [← Polynomial.monomial_zero_left, liftH, polyLift_monomial, pow_zero, mul_one]

private lemma liftX_C (p : V) : liftX (Polynomial.C p) = inc p := by
  rw [← Polynomial.monomial_zero_left, liftX, polyLift_monomial, pow_zero, mul_one]
  rfl

private lemma inc_inj : Function.Injective inc := fun p q hpq => by
  have he := liftH_inj (by simpa only [liftH_C, liftX_C] using hpq :
    liftH (Polynomial.C (Polynomial.C p)) = liftH (Polynomial.C (Polynomial.C q)))
  exact Polynomial.C_injective (Polynomial.C_injective he)

-- Acting on D shifts the H coordinate by 13.
private lemma decode_rightD (p : VXH) :
    decode (ρ (liftH p) (z 5)) =
      decode (z 5) * p.comp (Polynomial.X + Polynomial.C 13) := by
  induction p using liftH_induction with
  | add p q hp hq =>
    simp [hp, hq, Polynomial.add_comp, mul_add]
  | mono a m n =>
    rw [liftH_monomial]
    simp only [ord, map_mul, Module.End.mul_apply, rho_inc]
    have h5 : eul (z 5) = (13 : ℂ) • z 5 := by rw [eul_z]; rfl
    rw [h_pow_act _ _ h5]
    have hx : raise ((z 0 + algebraMap ℂ P (13 : ℂ)) ^ n * z 5) = 0 := by
      simp [raise.leibniz, raise.leibniz_pow, raise_z, raiseVar]
    rw [x_pow_fixed _ hx]
    have h13 : decode (algebraMap ℂ P (13 : ℂ)) = Polynomial.C (13 : VX) := by
      rw [AlgEquiv.commutes]
      simp only [map_ofNat]
    simp only [map_mul, map_pow, decode_h, decode_rename, decode_x, map_add, h13,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    ring

-- With H eliminated, acting on C detects the derivative in the X coordinate.
private lemma decode_rightC (p : VX) :
    decode (ρ (liftX p) (z 4)) =
      decode (z 4) * Polynomial.C p + decode (z 5) * Polynomial.C p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.derivative_add, hp, hq, mul_add]
    abel
  | monomial n a =>
    rw [liftX, polyLift_monomial]
    change decode (ρ (inc a * gen 1 ^ n) (z 4)) = _
    rw [map_mul, Module.End.mul_apply, rho_inc, x_pow_z4, Polynomial.derivative_monomial]
    simp only [map_mul, map_add, map_natCast, map_pow, decode_rename, decode_x,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    ring

private lemma periodic_constant {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (p : Polynomial A) (c : A) (hc : c ≠ 0)
    (h : p.comp (Polynomial.X + Polynomial.C c) = p) :
    p = Polynomial.C (p.eval 0) := by
  have hper (t : A) : p.eval (t + c) = p.eval t := by
    simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval t) h
  have hnat (n : ℕ) : p.eval ((n : A) * c) = p.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hper, ih]
  have hi : Function.Injective (fun n : ℕ => (n : A) * c) :=
    fun _ _ h => Nat.cast_injective (mul_right_cancel₀ hc h)
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n, rfl⟩
  simpa using hnat n

private lemma commuteD_elim (u : U) (hc : gen 5 * u = u * gen 5) :
    ∃ p : VX, u = liftX p := by
  obtain ⟨p, rfl⟩ := liftH_surj u
  have hh := congrArg (fun w => decode (symbol w)) hc
  change decode (ρ (gen 5 * liftH p) 1) = decode (ρ (liftH p * gen 5) 1) at hh
  simp only [map_mul, Module.End.mul_apply] at hh
  change decode (ρ (gen (3 : Fin 4).succ.succ) (ρ (liftH p) 1)) =
    decode (ρ (liftH p) (ρ (gen (3 : Fin 4).succ.succ) 1)) at hh
  rw [rho_v, rho_v, mul_one, map_mul, ← symbol_apply, symbol_liftH] at hh
  change decode (z 5) * p = decode (ρ (liftH p) (z 5)) at hh
  rw [decode_rightD] at hh
  have hD : decode (z 5) ≠ 0 := by
    intro hz
    have hz' : z 5 = 0 := decode.injective (by simpa only [map_zero] using hz)
    exact (MvPolynomial.X_ne_zero (R := ℂ) (s := (5 : Fin 6))) hz'
  have hp := periodic_constant p 13 (by norm_num)
    (mul_left_cancel₀ hD hh.symm)
  exact ⟨_, by rw [hp, liftH_C]⟩

private lemma commuteC_elim (p : VX) (hc : gen 4 * liftX p = liftX p * gen 4) :
    ∃ a : V, liftX p = inc a := by
  have hh := congrArg (fun w => decode (symbol w)) hc
  change decode (ρ (gen 4 * liftX p) 1) = decode (ρ (liftX p * gen 4) 1) at hh
  simp only [map_mul, Module.End.mul_apply] at hh
  change decode (ρ (gen (2 : Fin 4).succ.succ) (ρ (liftX p) 1)) =
    decode (ρ (liftX p) (ρ (gen (2 : Fin 4).succ.succ) 1)) at hh
  rw [rho_v, rho_v, mul_one, map_mul, ← symbol_apply, ← liftH_C, symbol_liftH,
    liftH_C] at hh
  change decode (z 4) * Polynomial.C p = decode (ρ (liftX p) (z 4)) at hh
  rw [decode_rightC] at hh
  have hz : decode (z 5) * Polynomial.C p.derivative = 0 := by
    apply Polynomial.ext
    intro i
    apply Polynomial.ext
    intro j
    apply MvPolynomial.ext
    intro m
    have he := congrArg (fun f : VXH => coeff m ((f.coeff i).coeff j)) hh.symm
    change coeff m (((decode (z 4) * Polynomial.C p +
      decode (z 5) * Polynomial.C p.derivative).coeff i).coeff j) =
      coeff m (((decode (z 4) * Polynomial.C p).coeff i).coeff j) at he
    simp only [Polynomial.coeff_add, coeff_add] at he
    simp only [Polynomial.coeff_zero, coeff_zero]
    exact add_left_cancel (he.trans (add_zero _).symm)
  have hD : decode (z 5) ≠ 0 := by
    intro hz
    have hz' : z 5 = 0 := decode.injective (by simpa only [map_zero] using hz)
    exact (MvPolynomial.X_ne_zero (R := ℂ) (s := (5 : Fin 6))) hz'
  have hder : p.derivative = 0 :=
    Polynomial.C_injective (by
      rw [map_zero]
      exact (mul_eq_zero.mp hz).resolve_left hD)
  exact ⟨_, by rw [Polynomial.eq_C_of_derivative_eq_zero hder, liftX_C]⟩

private def weight (m : Fin 4 →₀ ℕ) : ℕ := 10 * m 0 + 11 * m 1 + 12 * m 2 + 13 * m 3

private lemma sum_derivation_apply (f : Fin 4 → Derivation ℂ V V) (p : V) :
    (∑ i, f i) p = ∑ i, f i p := by
  change (Derivation.coeFnAddMonoidHom (∑ i, f i)) p = _
  rw [map_sum, Finset.sum_apply]
  rfl

private lemma ve_sum :
    ve = ∑ i : Fin 4, vwt i • ((MvPolynomial.X i : V) • (MvPolynomial.pderiv i : Derivation ℂ V V)) := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [ve_X, sum_derivation_apply, Finset.sum_eq_single j]
  · simp [Derivation.smul_apply, smul_eq_mul]
  · intro i _ hi
    simp [Derivation.smul_apply, MvPolynomial.pderiv_X_of_ne (Ne.symm hi)]
  · simp

private lemma ve_monomial (m : Fin 4 →₀ ℕ) (c : ℂ) :
    ve (monomial m c) = (weight m : ℂ) • monomial m c := by
  rw [ve_sum, sum_derivation_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, MvPolynomial.X_mul_pderiv_monomial]
  simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Finset.sum_smul]
  congr 1
  simp [weight, vwt, Fin.sum_univ_succ]
  ring

private lemma ve_coeff (p : V) (m : Fin 4 →₀ ℕ) :
    coeff m (ve p) = (weight m : ℂ) * coeff m p := by
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [ve_monomial, coeff_smul, coeff_monomial]
    split <;> simp_all
  | add p q hp hq => simp [hp, hq, mul_add]

private def idx (a c d e : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,c,d,e]

private lemma idx_eq (a b c d e f g h : ℕ) :
    idx a b c d = idx e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  rw [Finsupp.ext_iff, Fin.forall_fin_succ]
  simp [idx, Fin.forall_fin_succ]

-- Weight 47 in the four ideal variables has exactly these four monomials.
private lemma weight_cases (m : Fin 4 →₀ ℕ) (h : weight m = 47) :
    m = idx 0 1 3 0 ∨ m = idx 0 2 1 1 ∨ m = idx 1 0 2 1 ∨ m = idx 1 1 0 2 := by
  have tuple (a b c d : ℕ) :
      m = idx a b c d ↔ m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d := by
    rw [Finsupp.ext_iff, Fin.forall_fin_succ]
    simp [idx, Fin.forall_fin_succ]
  simp only [tuple]
  unfold weight at h
  have hdeg : m 0 + m 1 + m 2 + m 3 = 4 := by omega
  have hsum : m 1 + 2 * m 2 + 3 * m 3 = 7 := by omega
  have h3 : m 3 ≤ 2 := by omega
  clear h
  interval_cases m 3 <;> omega

private lemma weight_support (p : V) (hp : ve p = (47 : ℂ) • p) (m : Fin 4 →₀ ℕ)
    (hm : coeff m p ≠ 0) :
    m = idx 0 1 3 0 ∨ m = idx 0 2 1 1 ∨ m = idx 1 0 2 1 ∨ m = idx 1 1 0 2 := by
  have h := congrArg (coeff m) hp
  rw [ve_coeff, coeff_smul] at h
  have h' := mul_right_cancel₀ hm h
  exact weight_cases _ (by exact_mod_cast h')

private lemma weight_expansion (p : V) (hp : ve p = (47 : ℂ) • p) :
    p =
      monomial (idx 0 1 3 0) (coeff (idx 0 1 3 0) p) +
      monomial (idx 0 2 1 1) (coeff (idx 0 2 1 1) p) +
      monomial (idx 1 0 2 1) (coeff (idx 1 0 2 1) p) +
      monomial (idx 1 1 0 2) (coeff (idx 1 1 0 2) p) := by
  apply MvPolynomial.ext
  intro m
  by_cases h : coeff m p = 0
  · by_cases h0 : idx 0 1 3 0 = m <;> by_cases h1 : idx 0 2 1 1 = m <;>
      by_cases h2 : idx 1 0 2 1 = m <;> by_cases h3 : idx 1 1 0 2 = m <;>
      simp_all only [coeff_add, coeff_monomial, ↓reduceIte, add_zero]
  · rcases weight_support p hp m h with h0 | h1 | h2 | h3 <;>
      subst m <;> simp [idx_eq]

private lemma mon (a b c d : ℕ) (r : ℂ) :
    monomial (idx a b c d) r =
      MvPolynomial.C r * (MvPolynomial.X 0 ^ a * (MvPolynomial.X 1 ^ b *
        (MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d))) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_succ, idx]

-- The shift derivation has zero kernel on this space, by four coefficients.
private lemma vr_matrix (a b c d : ℂ) :
    vr (monomial (idx 0 1 3 0) a + monomial (idx 0 2 1 1) b +
        monomial (idx 1 0 2 1) c + monomial (idx 1 1 0 2) d) =
      monomial (idx 0 0 4 0) a + monomial (idx 0 1 2 1) (3*a+2*b+c) +
        monomial (idx 0 2 0 2) (b+d) + monomial (idx 1 0 1 2) (2*c+d) := by
  simp [mon, vr.leibniz, vr_X, vrVar, smul_eq_mul, map_add, map_mul, pow_succ]
  simp only [map_ofNat]
  ring

private lemma poly_kernel (p : V) (hp : ve p = (47 : ℂ) • p) (hk : vr p = 0) :
    p = 0 := by
  have hs := weight_expansion p hp
  rw [hs, vr_matrix] at hk
  let a := coeff (idx 0 1 3 0) p
  let b := coeff (idx 0 2 1 1) p
  let c := coeff (idx 1 0 2 1) p
  let d := coeff (idx 1 1 0 2) p
  have eqs (m : Fin 4 →₀ ℕ) :
      coeff m (monomial (idx 0 0 4 0) a + monomial (idx 0 1 2 1) (3*a+2*b+c) +
        monomial (idx 0 2 0 2) (b+d) + monomial (idx 1 0 1 2) (2*c+d)) = 0 := by
    simpa only [coeff_zero] using congrArg (coeff m) hk
  have ha : a = 0 := by simpa [idx_eq] using eqs (idx 0 0 4 0)
  have hb : 3*a+2*b+c = 0 := by simpa [idx_eq] using eqs (idx 0 1 2 1)
  have hc : b+d = 0 := by simpa [idx_eq] using eqs (idx 0 2 0 2)
  have hd : 2*c+d = 0 := by simpa [idx_eq] using eqs (idx 1 0 1 2)
  have hb0 : b = 0 := by linear_combination (2*hb + hc - hd - 6*ha)/5
  have hc0 : c = 0 := by linear_combination hb - 3*ha - 2*hb0
  have hd0 : d = 0 := by linear_combination hc - hb0
  change p = monomial (idx 0 1 3 0) a + monomial (idx 0 2 1 1) b +
    monomial (idx 1 0 2 1) c + monomial (idx 1 1 0 2) d at hs
  simpa [ha, hb0, hc0, hd0] using hs

private lemma no_witness (u : U)
    (hu : ∀ x : G, UniversalEnvelopingAlgebra.ι ℂ x * u -
      u * UniversalEnvelopingAlgebra.ι ℂ x = LinearMap.trace ℂ G (LieAlgebra.ad ℂ G x) • u) :
    u = 0 := by
  have h (i : Fin 6) : gen i * u - u * gen i = (47 * b i 0) • u := by
    simpa only [trace_ad, gen] using hu (b i)
  have hv (i : Fin 4) : gen i.succ.succ * u = u * gen i.succ.succ := by
    apply sub_eq_zero.mp
    simpa [coord_v0] using h i.succ.succ
  obtain ⟨p, hp⟩ := commuteD_elim u (hv 3)
  have hc : gen 4 * liftX p = liftX p * gen 4 := by
    rw [← hp]
    exact hv 2
  obtain ⟨q, hq⟩ := commuteC_elim p hc
  rw [hp, hq] at h ⊢
  have hve : ve q = (47 : ℂ) • q := by
    apply inc_inj
    rw [map_smul, ← h_inc]
    simpa [basis_coord] using h 0
  have hvr : vr q = 0 := by
    apply inc_inj
    rw [map_zero, ← x_inc]
    simpa [basis_coord] using h 1
  rw [poly_kernel q hve hvr, map_zero]

lemma refute_target : ¬ (type_of% @OMA.S_mo_323927.main) := by
  intro h
  obtain ⟨e, hne, he⟩ := h G
  exact hne (no_witness e he)

end OMA.Mo323927

-- Problem: mo-323927
-- Credit: @apullin
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323927.main) := by
  exact OMA.Mo323927.refute_target
