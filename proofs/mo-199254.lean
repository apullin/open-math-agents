import OMAStatements.S_mo_199254

-- Problem: mo-199254
-- Credit: @apullin

open OMA.S_mo_199254

private theorem torusEquivalence {X : Type*} (φ : Equiv.Perm X) :
    Equivalence (mtRel φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp [mtRel]
  · intro p q hpq
    unfold mtRel at *
    rw [hpq, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_sub_cancel, sub_self]
    simp
  · intro p q r hpq hqr
    unfold mtRel at *
    rw [hqr, hpq, ← Equiv.Perm.mul_apply, ← zpow_add]
    rw [add_comm, sub_add_sub_cancel]

-- The criterion for preserving the relation works for every integer multiplier.
private theorem torusCriterion {X : Type*} (φ f : Equiv.Perm X) (ε : ℤ) :
    (∀ p q : X × ℤ, mtRel φ p q → mtRel φ (liftMap f ε p) (liftMap f ε q)) ↔
      ∀ x : X, f (φ x) = (φ ^ ε) (f x) := by
  constructor
  · intro h x
    simpa [mtRel, liftMap] using h (x, 1) (φ x, 0) (by simp [mtRel])
  · intro h p q hpq
    have hf : SemiconjBy f φ (φ ^ ε) := Equiv.ext h
    change f q.1 = (φ ^ (ε * p.2 - ε * q.2)) (f p.1)
    unfold mtRel at hpq
    rw [hpq, ← mul_sub, zpow_mul]
    exact congrArg (fun σ : Equiv.Perm X => σ p.1) (hf.zpow_right (p.2 - q.2))

private theorem hyperCentral (A : Matrix (Fin 2) (Fin 2) ℤ) :
    hyperInv * A = A * hyperInv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hyperInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.solution : type_of% @OMA.S_mo_199254.main := by
  refine ⟨torusEquivalence, fun φ f ε _ => torusCriterion φ f ε, hyperCentral, ?_, ?_⟩
  all_goals
    rw [Matrix.det_fin_two]
    decide
