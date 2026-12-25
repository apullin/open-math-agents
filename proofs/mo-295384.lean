import OMAStatements.S_mo_295384

-- Problem: mo-295384
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_295384 Matrix MvPolynomial
noncomputable section
namespace CompanionProof

abbrev Mat (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R
abbrev Pol (R : Type) [CommRing R] (n : ℕ) := MvPolynomial (Fin n × Fin n) R

def entries {R : Type} {n : ℕ} (A : Mat R n) (p : Fin n × Fin n) := A p.1 p.2

variable {R : Type} [CommRing R] {n : ℕ}

-- The last column stores the negatives of the coefficients in ascending order.
def companion (c : Fin n → R) : Mat R n :=
  Matrix.of fun i j => if h : j.val + 1 < n then
    (if i = ⟨j.val + 1, h⟩ then 1 else 0) else -c i

def krylov [NeZero n] (A : Mat R n) : Mat R n :=
  Matrix.of fun i j => (A ^ j.val) i 0

theorem krylov_companion [NeZero n] (c : Fin n → R) :
    krylov (companion c) = 1 := by
  obtain _ | n := n
  · exact (NeZero.ne 0 rfl).elim
  ext i j
  change (companion c ^ j.val) i 0 = _
  rw [Matrix.one_apply]
  induction j using Fin.induction generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ j ih =>
    rw [Fin.val_succ, pow_succ', Matrix.mul_apply]
    simp only [Fin.val_castSucc] at ih
    simp [ih]
    simp [companion, show j.val + 1 < n + 1 by omega, Fin.ext_iff]

theorem ch [Nontrivial R] (A : Mat R n) :
    (∑ j : Fin n, A.charpoly.coeff j.val • A ^ j.val) + A ^ n = 0 := by
  have h := A.aeval_self_charpoly
  have hd : A.charpoly.natDegree = n := by simp
  have hc := A.charpoly_monic.coeff_natDegree
  rw [hd] at hc
  rw [Polynomial.aeval_eq_sum_range, hd, Finset.sum_range_succ, hc, one_smul] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => A.charpoly.coeff j • A ^ j)]
  exact h

def coeffs (A : Mat R n) (i : Fin n) := A.charpoly.coeff i.val

-- Cayley-Hamilton supplies the last column of the change of basis identity.
theorem intertwine [NeZero n] [Nontrivial R] (A : Mat R n) :
    A * krylov A = krylov A * companion (coeffs A) := by
  ext i j
  have ha : (A * krylov A) i j = (A ^ (j.val + 1)) i 0 := by
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [ha, Matrix.mul_apply]
  by_cases hj : j.val + 1 < n
  · simp [companion, hj, krylov]
  · have he : j.val + 1 = n := by omega
    have h := congrArg (fun M : Mat R n => M i 0) (ch A)
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at h
    rw [he, eq_neg_of_add_eq_zero_right h]
    simp [companion, hj, coeffs, krylov, mul_comm]

-- On the companion section the change of basis is the identity.
theorem coeffs_companion [NeZero n] [Nontrivial R] (c : Fin n → R) :
    coeffs (companion c) = c := by
  have h := intertwine (companion c)
  rw [krylov_companion, Matrix.mul_one, Matrix.one_mul] at h
  funext i
  let j : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have hj : ¬ j.val + 1 < n := by dsimp [j]; omega
  simpa only [companion, Matrix.of_apply, dif_neg hj, neg_inj] using
    congrArg (fun M : Mat R n => M i j) h.symm

variable {k : Type} [Field k]

theorem inv_eq [IsAlgClosed k] (hn : 1 ≤ n) : adjInv k n = glAdjInv k n := by
  apply le_antisymm
  · intro P hP g A
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq g.val.det⁻¹ hn
    have hd : (z • g.val).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hz, inv_mul_cancel₀ g.det_ne_zero]
    have he : z • g.val * A * (z • g.val)⁻¹ = g.val * A * g.val⁻¹ := by
      have h₁ : IsUnit (z • g.val).det := hd.symm ▸ isUnit_one
      have h₂ := Matrix.nonsing_inv_mul g.val (isUnit_iff_ne_zero.mpr g.det_ne_zero)
      calc
        _ = (g.val * A * g.val⁻¹ * (z • g.val)) * (z • g.val)⁻¹ := by
          rw [Matrix.mul_smul, Matrix.mul_assoc (g.val * A), h₂, Matrix.mul_one,
            Matrix.smul_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h₁, Matrix.mul_one]
    change eval (entries (g.val * A * g.val⁻¹)) P = _
    rw [← he]
    exact hP ⟨_, hd⟩ A
  · intro P hP g A
    exact hP (SpecialLinearGroup.toGL g) A

theorem subst_eval {σ τ : Type} (f : σ → MvPolynomial τ k)
    (x : τ → k) (P : MvPolynomial σ k) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  exact aeval_bind₁ x f P

theorem map_gen (A : Mat k n) :
    (eval (entries A)).mapMatrix (genMat k n) = A := by
  ext i j
  simp [RingHom.mapMatrix_apply, genMat, entries]

def signed (c : Fin n → R) (r : Fin n) := (-1 : R) ^ (r.val + 1) * c r.rev

theorem eval_gen (A : Mat k n) (r : Fin n) :
    eval (entries A) (charPolyGen k n r) = signed (coeffs A) r := by
  have h := (genMat k n).charpoly_map (eval (entries A))
  rw [← RingHom.mapMatrix_apply, map_gen] at h
  simp only [signed, coeffs, h, Polynomial.coeff_map, charPolyGen, map_mul, map_pow,
    map_neg, map_one, Fin.val_rev, Nat.sub_add_eq, Nat.sub_right_comm]

theorem gen_mem (r : Fin n) : charPolyGen k n r ∈ glAdjInv k n := by
  intro g A
  change eval (entries (g.val * A * g.val⁻¹)) _ = eval (entries A) _
  rw [eval_gen, eval_gen]
  simp only [signed, coeffs, Matrix.charpoly_units_conj]

def unsign (x : Fin n → R) (i : Fin n) := (-1 : R) ^ (i.rev.val + 1) * x i.rev

theorem sign_left (x : Fin n → R) : unsign (signed x) = x := by
  funext i
  simp only [unsign, signed, Fin.rev_rev, ← mul_assoc, ← mul_pow]
  simp

theorem sign_right (x : Fin n → R) : signed (unsign x) = x := by
  funext i
  simp only [unsign, signed, Fin.rev_rev, ← mul_assoc, ← mul_pow]
  simp

theorem eval_section (x : Fin n → k) (P : Pol k n) :
    eval x (aeval (entries (companion (unsign (X : Fin n → MvPolynomial (Fin n) k)))) P) =
      eval (entries (companion (unsign x))) P := by
  rw [subst_eval]
  congr 2
  funext p
  unfold entries companion
  simp only [Matrix.of_apply]
  split <;> simp [unsign, apply_ite]

variable [NeZero n]

theorem eval_det (A : Mat k n) :
    eval (entries A) (krylov (genMat k n)).det = (krylov A).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval (entries A) ((genMat k n ^ j.val) i 0) = (A ^ j.val) i 0
  change ((eval (entries A)).mapMatrix (genMat k n ^ j.val)) i 0 = _
  rw [map_pow, map_gen]

-- Clear the exceptional locus by multiplying by the Krylov determinant.
theorem dense [Infinite k] {P Q : Pol k n}
    (he : ∀ A : Mat k n, (krylov A).det ≠ 0 →
      eval (entries A) P = eval (entries A) Q) : P = Q := by
  have hd : (krylov (genMat k n)).det ≠ 0 := by
    intro h
    have h' := eval_det (companion (0 : Fin n → k))
    rw [h, map_zero, krylov_companion, Matrix.det_one] at h'
    exact zero_ne_one h'
  apply mul_left_cancel₀ hd
  apply MvPolynomial.funext
  intro x
  let A : Mat k n := Matrix.of fun i j => x (i,j)
  change eval (entries A) _ = eval (entries A) _
  rw [map_mul, map_mul, eval_det]
  by_cases h : (krylov A).det = 0
  · simp [h]
  · rw [he A h]

-- Restrict to the companion section and use conjugacy wherever the columns span.
theorem generate [Infinite k] {P : Pol k n} (hP : P ∈ glAdjInv k n) :
    ∃ Q : MvPolynomial (Fin n) k, aeval (charPolyGen k n) Q = P := by
  refine ⟨aeval (entries (companion (unsign X))) P, ?_⟩
  apply dense
  intro A h
  rw [subst_eval]
  simp only [eval_gen]
  rw [eval_section, sign_left]
  have hh := hP (GeneralLinearGroup.mkOfDetNeZero (krylov A) h) (companion (coeffs A))
  change eval (entries (krylov A * companion (coeffs A) * (krylov A)⁻¹)) P = _ at hh
  rw [← intertwine, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.mul_one] at hh
  exact hh.symm

theorem free_algebra {σ B : Type} [CommRing B] [Algebra k B] (S : Subalgebra k B)
    (f : σ → B) (hf : ∀ i, f i ∈ S)
    (hi : Function.Injective (aeval f : MvPolynomial σ k →ₐ[k] B))
    (hs : ∀ P ∈ S, ∃ Q : MvPolynomial σ k, aeval f Q = P) :
    ∃ φ : MvPolynomial σ k ≃ₐ[k] S, ∀ i, (φ (X i) : B) = f i := by
  let F : MvPolynomial σ k →ₐ[k] S := aeval fun i => (⟨f i, hf i⟩ : S)
  have hF (P : MvPolynomial σ k) : (F P : B) = aeval f P := by
    change (S.val.comp F) P = _
    rw [show S.val.comp F = aeval f from MvPolynomial.algHom_ext (by
      intro i
      simp [F])]
  have hb : Function.Bijective F := by
    constructor
    · intro x y h
      apply hi
      rw [← hF, ← hF, h]
    · intro x
      obtain ⟨P, hP⟩ := hs x x.property
      exact ⟨P, Subtype.ext ((hF P).trans hP)⟩
  refine ⟨AlgEquiv.ofBijective F hb, fun i => ?_⟩
  exact (hF (X i)).trans (aeval_X f i)

theorem eval_all (x : Fin n → k) (P : MvPolynomial (Fin n) k) :
    eval (entries (companion (unsign x))) (aeval (charPolyGen k n) P) = eval x P := by
  rw [subst_eval]
  simp only [eval_gen, coeffs_companion, sign_right]

theorem full [Infinite k] :
    ∃ φ : MvPolynomial (Fin n) k ≃ₐ[k] glAdjInv k n,
      ∀ r, (φ (X r) : Pol k n) = charPolyGen k n r := by
  apply free_algebra _ _ gen_mem _ (fun _ h => generate h)
  intro P Q h
  apply MvPolynomial.funext
  intro x
  rw [← eval_all x P, ← eval_all x Q, h]

abbrev proj (k : Type) [Field k] (n : ℕ) : Pol k n →ₐ[k] slQuot k n :=
  Ideal.Quotient.mkₐ k (Ideal.span {trPoly k n})

theorem proj_trace : proj k n (trPoly k n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem gen_zero : charPolyGen k n 0 = trPoly k n := by
  have h := Matrix.trace_eq_neg_charpoly_nextCoeff (genMat k n)
  rw [Polynomial.nextCoeff_of_natDegree_pos (by simpa using NeZero.pos n)] at h
  change _ = (genMat k n).trace
  rw [h]
  simp [charPolyGen]

theorem eval_trace (A : Mat k n) : eval (entries A) (trPoly k n) = A.trace := by
  simp [trPoly, entries, Matrix.trace]

theorem eval_congr {P Q : Pol k n} (h : proj k n P = proj k n Q)
    (A : Mat k n) (ha : A.trace = 0) :
    eval (entries A) P = eval (entries A) Q := by
  obtain ⟨D, hD⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  apply sub_eq_zero.mp
  rw [← map_sub, hD, map_mul, eval_trace, ha, zero_mul]

theorem eval_conj (g : SpecialLinearGroup (Fin n) k) (A : Mat k n) (P : Pol k n) :
    eval (entries A) (conjAlgHom g P) = eval (entries (g.val * A * g.val⁻¹)) P := by
  unfold conjAlgHom
  rw [subst_eval]
  congr 2
  funext p
  simp [entries, Matrix.mul_apply, genMat]

theorem conj_proj (g : SpecialLinearGroup (Fin n) k) (P : Pol k n) :
    conjQuotHom g (proj k n P) = proj k n (conjAlgHom g P) := by
  rfl

theorem proj_mem [Infinite k] {P : Pol k n} (hp : P ∈ adjInv k n) :
    proj k n P ∈ slAdjInv k n := by
  intro g
  rw [conj_proj]
  apply congrArg (proj k n)
  apply MvPolynomial.funext
  intro x
  let A : Mat k n := Matrix.of fun i j => x (i,j)
  change eval (entries A) _ = eval (entries A) _
  rw [eval_conj]
  exact hp g A

-- Equivariant retraction onto trace zero, used to lift quotient invariants.
def traceless (A : Mat k n) : Mat k n := A - (A.trace / (n : k)) • (1 : Mat k n)

theorem trace_traceless [CharZero k] (A : Mat k n) : (traceless A).trace = 0 := by
  have hn : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [traceless, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, div_mul_cancel₀ _ hn]

theorem traceless_conj (g : SpecialLinearGroup (Fin n) k) (A : Mat k n) :
    traceless (g.val * A * g.val⁻¹) = g.val * traceless A * g.val⁻¹ := by
  have hg : IsUnit g.val.det := by rw [g.prop]; exact isUnit_one
  unfold traceless
  rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hg, Matrix.one_mul, mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hg]

def pull (k : Type) [Field k] (n : ℕ) : Pol k n →ₐ[k] Pol k n :=
  aeval fun p => X p - trPoly k n * C (n : k)⁻¹ * C ((1 : Mat k n) p.1 p.2)

theorem proj_pull (P : Pol k n) : proj k n (pull k n P) = proj k n P := by
  change ((proj k n).comp (pull k n)) P = _
  have h : (proj k n).comp (pull k n) = proj k n := by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [AlgHom.comp_apply, pull, aeval_X, map_sub, map_mul, proj_trace, zero_mul, sub_zero]
  rw [h]

theorem eval_pull (A : Mat k n) (P : Pol k n) :
    eval (entries A) (pull k n P) = eval (entries (traceless A)) P := by
  unfold pull
  rw [subst_eval]
  congr 2
  funext p
  rw [map_sub, map_mul, map_mul, eval_trace]
  simp [entries, traceless, div_eq_mul_inv]

theorem lift_mem [CharZero k] {P : Pol k n} (hp : proj k n P ∈ slAdjInv k n) :
    pull k n P ∈ adjInv k n := by
  intro g A
  change eval (entries (g.val * A * g.val⁻¹)) _ = eval (entries A) _
  rw [eval_pull, eval_pull, traceless_conj, ← eval_conj]
  exact eval_congr ((conj_proj g P).symm.trans (hp g)) _ (trace_traceless A)

variable {m : ℕ}

def tailGen (k : Type) [Field k] (m : ℕ) (j : Fin m) : Pol k (m+1) :=
  charPolyGen k (m+1) j.succ

def slGen (k : Type) [Field k] (m : ℕ) (j : Fin m) : slQuot k (m+1) :=
  proj k (m+1) (tailGen k m j)

-- Realize arbitrary values of the remaining generators with the first set to zero.
theorem tail_injective [Infinite k] :
    Function.Injective (aeval (slGen k m) : MvPolynomial (Fin m) k →ₐ[k] slQuot k (m+1)) := by
  intro P Q h
  have he : (proj k (m+1)).comp (aeval (tailGen k m)) = aeval (slGen k m) :=
    comp_aeval _ _
  rw [← he, AlgHom.comp_apply, AlgHom.comp_apply] at h
  apply MvPolynomial.funext
  intro x
  let y : Fin (m+1) → k := Fin.cons 0 x
  let A := companion (unsign y)
  have hy (r : Fin (m+1)) : eval (entries A) (charPolyGen k (m+1) r) = y r := by
    rw [eval_gen]
    unfold A
    rw [coeffs_companion, sign_right]
  have ht : A.trace = 0 := by
    rw [← eval_trace, ← gen_zero, hy]
    exact Fin.cons_zero _ _
  have hx : (fun i => eval (entries A) (tailGen k m i)) = x := by
    funext i
    rw [tailGen, hy]
    exact Fin.cons_succ _ _ _
  have h' := eval_congr h A ht
  rwa [subst_eval, subst_eval, hx] at h'

theorem drop_trace (P : MvPolynomial (Fin (m+1)) k) :
    ∃ Q : MvPolynomial (Fin m) k,
      aeval (slGen k m) Q = proj k (m+1) (aeval (charPolyGen k (m+1)) P) := by
  let u : Fin (m+1) → MvPolynomial (Fin m) k := Fin.cons 0 X
  refine ⟨aeval u P, ?_⟩
  have he : (aeval (slGen k m)).comp (aeval u) =
      (proj k (m+1)).comp (aeval (charPolyGen k (m+1))) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases with
    | zero => simp only [AlgHom.comp_apply, aeval_X, u, Fin.cons_zero, map_zero,
        gen_zero, proj_trace]
    | succ j => simp only [AlgHom.comp_apply, aeval_X, u, Fin.cons_succ, slGen, tailGen]
  exact DFunLike.congr_fun he P

theorem special [CharZero k] [IsAlgClosed k] :
    ∃ ψ : MvPolynomial (Fin m) k ≃ₐ[k] slAdjInv k (m+1),
      ∀ j, (ψ (X j) : slQuot k (m+1)) = slGen k m j := by
  have he : adjInv k (m+1) = glAdjInv k (m+1) := inv_eq (by omega)
  refine free_algebra _ _ ?_ tail_injective ?_
  · intro j
    apply proj_mem
    rw [he]
    exact gen_mem _
  · intro q hq
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {trPoly k (m+1)}) q
    have hp : pull k (m+1) P ∈ glAdjInv k (m+1) := he ▸ lift_mem hq
    obtain ⟨Q, hQ⟩ := generate hp
    obtain ⟨T, hT⟩ := drop_trace Q
    rw [hQ, proj_pull] at hT
    exact ⟨T, hT⟩

end CompanionProof
open CompanionProof

theorem OMA.solution : type_of% @OMA.S_mo_295384.main := by
  intro k _ _ _
  constructor
  · intro n hn
    haveI : NeZero n := ⟨by omega⟩
    have he : adjInv k n = glAdjInv k n := inv_eq hn
    refine ⟨he, ?_⟩
    rw [he]
    exact full
  · intro n hn
    obtain _ | m := n
    · omega
    exact special
