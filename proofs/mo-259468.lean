import OMAStatements.S_mo_259468

-- Problem: mo-259468
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_259468

namespace GlTwo

lemma coords (M : gl2) (i j : Fin 2) :
    (Matrix.stdBasis ℂ (Fin 2) (Fin 2)).repr M (i, j) = M i j := rfl

lemma killing (X Y : gl2) :
    killingForm ℂ gl2 X Y = 4 * (X * Y).trace - 2 * (X.trace * Y.trace) := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ
    (Matrix.stdBasis ℂ (Fin 2) (Fin 2))]
  have comm (A Z : gl2) : LieAlgebra.ad ℂ gl2 A Z = A * Z - Z * A := rfl
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    coords, Matrix.stdBasis_eq_single, comm, Matrix.mul_apply, Matrix.single_apply]
  ring

lemma expand (X : gl2) :
    X = X 0 0 • Matrix.single 0 0 (1 : ℂ) + X 0 1 • Matrix.single 0 1 (1 : ℂ) +
      X 1 0 • Matrix.single 1 0 (1 : ℂ) + X 1 1 • Matrix.single 1 1 (1 : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

lemma classify (B : LinearMap.BilinForm ℂ gl2)
    (inv : ∀ x y z : gl2, B (x * y - y * x) z = B x (y * z - z * y))
    (sym : ∀ x y : gl2, B x y = B y x) :
    ∃ a b : ℂ, ∀ X Y : gl2, B X Y = a * (X * Y).trace + b * (X.trace * Y.trace) := by
  let P : gl2 := Matrix.single 0 0 1
  let Q : gl2 := Matrix.single 1 1 1
  let U : gl2 := Matrix.single 0 1 1
  let V : gl2 := Matrix.single 1 0 1
  -- Invariance kills six pairings. The bracket of U and V is P - Q,
  -- which determines both diagonal self-pairings from the two free values.
  have hPU : B P U = 0 := by simpa [P, U] using (inv P P U).symm
  have hPV : B P V = 0 := by simpa [P, V] using (inv P P V).symm
  have hQU : B Q U = 0 := by simpa [Q, U] using (inv Q Q U).symm
  have hQV : B Q V = 0 := by simpa [Q, V] using (inv Q Q V).symm
  have hUU : B U U = 0 := by simpa [P, U] using inv P U U
  have hVV : B V V = 0 := by simpa [Q, V] using inv Q V V
  have hPP : B P P = B U V + B P Q := by
    apply eq_add_of_sub_eq
    simpa [P, Q, U, V] using (inv P U V).symm
  have hQQ : B Q Q = B V U + B Q P := by
    apply eq_add_of_sub_eq
    simpa [P, Q, U, V] using (inv Q V U).symm
  refine ⟨B U V, B P Q, ?_⟩
  intro X Y
  conv_lhs => rw [expand X, expand Y]
  change B (X 0 0 • P + X 0 1 • U + X 1 0 • V + X 1 1 • Q)
    (Y 0 0 • P + Y 0 1 • U + Y 1 0 • V + Y 1 1 • Q) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hPP, hQQ, sym U P, sym V P, sym U Q, sym V Q, sym V U, sym Q P,
    hPU, hPV, hQU, hQV, hUU, hVV, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma invariant (a b : ℂ) (x y z : gl2) :
    a * ((x * y - y * x) * z).trace + b * ((x * y - y * x).trace * z.trace) =
      a * (x * (y * z - z * y)).trace + b * (x.trace * (y * z - z * y).trace) := by
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_mul_comm y x, Matrix.trace_mul_comm z y,
    Matrix.trace_mul_cycle' x z y, mul_assoc x y z]
  simp [mul_assoc]

lemma center (a b : ℂ) :
    (∀ Y : gl2, a * ((1 : gl2) * Y).trace + b * ((1 : gl2).trace * Y.trace) = 0) ↔
      a + 2 * b = 0 := by
  simp only [one_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  constructor
  · intro h
    have ht := h 1
    rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at ht
    linear_combination ht / 2
  · intro h Y
    linear_combination Y.trace * h

end GlTwo

theorem OMA.solution : type_of% @OMA.S_mo_259468.main := by
  refine ⟨GlTwo.killing, GlTwo.classify, GlTwo.invariant, GlTwo.center, ?_, ?_⟩
  · intro Y
    rw [GlTwo.killing, one_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
    ring
  · intro X Y hx hy
    rw [GlTwo.killing, hx, hy]
    ring
