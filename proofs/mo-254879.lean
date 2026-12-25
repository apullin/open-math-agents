import OMAStatements.S_mo_254879

-- Problem: mo-254879
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory MvPolynomial OMA.S_mo_254879

namespace Milnor

variable (p : ℕ)

-- The formal derivative in X 0 is X 1 ^ p, even in characteristic two.
lemma minor_ne [Fact p.Prime] :
    (X 0 * X 1 ^ p - X 1 * X 0 ^ p : R p) ≠ 0 := by
  intro h
  have hd := congrArg (pderiv (0 : Fin 3)) h
  have hp : (p : R p) = 0 := CharP.cast_eq_zero _ p
  simp [pderiv_mul, pderiv_pow, hp, X_ne_zero] at hd

lemma remove_last :
    CliffordAlgebra.contractLeft (LinearMap.proj 2 : (Fin 3 → R p) →ₗ[R p] R p)
      (x p 0 * x p 1 * x p 2) = x p 0 * x p 1 := by
  simp [mul_assoc, x, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, Pi.single_apply]

noncomputable def d (i : ℕ) : (Fin 3 → R p) →ₗ[R p] R p :=
  ∑ j : Fin 3, ((X j : R p) ^ (p ^ i)) • (LinearMap.proj j : (Fin 3 → R p) →ₗ[R p] R p)

lemma d_apply (i : ℕ) (j : Fin 3) :
    d p i (Pi.single j 1) = X j ^ (p ^ i) := by
  simp [d, LinearMap.sum_apply, Pi.single_apply]

lemma pair :
    Q p 1 (Q p 0 (x p 0 * x p 1)) =
      algebraMap (R p) (H p) (X 0 * X 1 ^ p - X 1 * X 0 ^ p) := by
  change CliffordAlgebra.contractLeft (d p 1)
    (CliffordAlgebra.contractLeft (d p 0) (x p 0 * x p 1)) = _
  simp only [x, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι, d_apply, map_sub,
    CliffordAlgebra.contractLeft_algebraMap_mul,
    CliffordAlgebra.contractLeft_mul_algebraMap, pow_zero, pow_one,
    Algebra.smul_def, map_mul, mul_comm (X 1 : R p)]

-- Move the coordinate contraction through both primitives; the signs cancel.
lemma detect :
    CliffordAlgebra.contractLeft (LinearMap.proj 2 : (Fin 3 → R p) →ₗ[R p] R p)
      (Q p 1 (z p)) = Q p 1 (Q p 0 (x p 0 * x p 1)) := by
  unfold z Q
  rw [CliffordAlgebra.contractLeft_comm, CliffordAlgebra.contractLeft_comm
    (LinearMap.proj 2 : (Fin 3 → R p) →ₗ[R p] R p), map_neg, neg_neg, remove_last]

lemma nonzero [Fact p.Prime] : Q p 1 (z p) ≠ 0 := by
  intro h
  have he := detect p
  rw [h, map_zero, pair] at he
  exact minor_ne p ((ExteriorAlgebra.algebraMap_eq_zero_iff _ _).mp he.symm)

end Milnor

theorem OMA.solution : type_of% @OMA.S_mo_254879.main := by
  constructor
  · intro C _ _ MU E F mu theta h X a
    rw [Category.assoc, h (mu ≫ theta), Limits.comp_zero]
  · intro p hp
    have hn := Milnor.nonzero p
    refine ⟨CliffordAlgebra.contractLeft_contractLeft _ _, hn, ?_⟩
    intro N _ _ QN f hQ hf w hw
    apply hn
    rw [← hw, ← hf, hQ, LinearMap.zero_apply, map_zero]
