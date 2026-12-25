import OMAStatements.S_mo_445992

-- Problem: mo-445992
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Matrix Polynomial OMA.S_mo_445992
open scoped Kronecker

namespace EulerSatake

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma euler_eq (A : Matrix ι ι ℂ) :
    eulerPoly A = A.charpoly.reverse :=
  A.reverse_charpoly.symm

lemma diag (a : ι → ℂ) : eulerPoly (diagonal a) = satakePoly a := by
  unfold eulerPoly satakePoly
  rw [← det_diagonal]
  congr 1
  ext i j : 1
  by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]

lemma euler_conj (U V : Matrix ι ι ℂ) (a : ι → ℂ) (h : V * U = 1) :
    eulerPoly (U * diagonal a * V) = satakePoly a := by
  rw [← diag, euler_eq, euler_eq, charpoly_mul_comm, ← mul_assoc, h, one_mul]

lemma inv_conj (P : (Matrix ι ι ℂ)ˣ) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) :
    (P.val * diagonal a * P.val⁻¹)⁻¹ =
      P.val * diagonal (fun i => (a i)⁻¹) * P.val⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ P.val⁻¹, nonsing_inv_mul _ (isUnits_det_units P),
    mul_one, mul_assoc _ (diagonal a), diagonal_mul_diagonal]
  simp [ha, mul_nonsing_inv _ (isUnits_det_units P)]

-- Reflect at the original degree, so zero eigenvalues are retained.
lemma reflect_inj (n : ℕ) : Function.Injective (Polynomial.reflect (R := ℂ) n) := by
  intro p q h
  ext i
  simpa only [coeff_reflect, revAt_invol] using congrArg (fun f : ℂ[X] => f.coeff (revAt n i)) h

-- The monic polynomial records multiplicities through its multiset of roots.
lemma char_multiset (a : ι → ℂ) :
    (diagonal a).charpoly = Polynomial.ofMultiset (Multiset.map a Finset.univ.val) := by
  rw [charpoly_diagonal]
  simp only [Polynomial.ofMultiset, AddChar.coe_mk, Multiset.map_map]
  rfl

lemma satake_eq_iff (a b : ι → ℂ) :
    satakePoly a = satakePoly b ↔
      Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  rw [← diag, ← diag, euler_eq, euler_eq, reverse, reverse,
    charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim, (reflect_inj _).eq_iff,
    char_multiset, char_multiset, (ofMultiset_injective ℂ).eq_iff]

end EulerSatake

open EulerSatake

theorem OMA.solution : type_of% @OMA.S_mo_445992.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n P a
    exact euler_conj _ _ _ (nonsing_inv_mul _ (isUnits_det_units P))
  · intro n m P Q a b
    rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal, euler_conj]
    · rw [satakePoly, Fintype.prod_prod_type]
    · rw [← mul_kronecker_mul, nonsing_inv_mul _ (isUnits_det_units P),
        nonsing_inv_mul _ (isUnits_det_units Q), one_kronecker_one]
  · intro n m A B E
    rw [euler_eq, charpoly_fromBlocks_zero₂₁, reverse_mul_of_domain, euler_eq, euler_eq]
  · intro n P a ha
    rw [inv_conj P a ha, euler_eq, charpoly_transpose, ← euler_eq]
    exact euler_conj _ _ _ (nonsing_inv_mul _ (isUnits_det_units P))
  · intro n a b _ _
    exact satake_eq_iff a b

