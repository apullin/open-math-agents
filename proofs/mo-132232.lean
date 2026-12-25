import OMAStatements.S_mo_132232

-- Problem: mo-132232
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_132232 Polynomial

private theorem cyclo_comm (R : Type*) [CommRing R] (p a : ℕ) :
    (cycloEnd R p).comp (cycloEnd R a) = (cycloEnd R a).comp (cycloEnd R p) := by
  apply Polynomial.algHom_ext
  simp [cycloEnd, ← pow_mul, Nat.mul_comm p a]

private theorem diff_cyclo (R : Type*) [CommRing R] (m : ℕ) (f : R[X]) :
    diffOp R (cycloEnd R m f) = (m : R[X]) * cycloEnd R m (diffOp R f) := by
  simp only [diffOp, cycloEnd, ← comp_eq_aeval, derivative_comp, mul_comp, add_comp,
    one_comp, X_comp, ← add_sub_assoc, add_sub_cancel_left]
  cases m with
  | zero => simp
  | succ n =>
    rw [map_sub, derivative_pow_succ]
    simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_132232.main := by
  intro R _ p a
  refine ⟨fun f => DFunLike.congr_fun (cyclo_comm R p a) f, ?_, diff_cyclo R p,
    diff_cyclo R a, ?_⟩
  · intro f g
    unfold diffOp
    rw [derivative_mul]
    ring
  · intro M₁ M₂ _ _ φ₁ N₁ φ₂ N₂ h₁ h₂ x y
    rw [h₁, h₂, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
