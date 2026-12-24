import OMAStatements.S_mo_358875

-- Problem: mo-358875
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_358875

namespace Bracket

variable {K : Type} [Field K] {A : K}

lemma snake (h : A ≠ 0) (x y : Fin 2) :
    ∑ a : Fin 2, cap A x a * cup A a y = (1 : Matrix (Fin 2) (Fin 2) K) x y := by
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two, cap, cup, Matrix.one_apply, h]

lemma snake' (h : A ≠ 0) (x y : Fin 2) :
    ∑ a : Fin 2, cup A y a * cap A a x = (1 : Matrix (Fin 2) (Fin 2) K) x y := by
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two, cap, cup, Matrix.one_apply, h]

lemma loop (A : K) :
    ∑ a : Fin 2, ∑ b : Fin 2, cap A a b * cup A a b = -A ^ 2 - A⁻¹ ^ 2 := by
  simp [Fin.sum_univ_two, cap, cup]
  ring

lemma square (A : K) : tl A * tl A = (-A ^ 2 - A⁻¹ ^ 2) • tl A := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, ← loop,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold tl
  ring

lemma inverse {ι : Type} [Fintype ι] [DecidableEq ι] (h : A ≠ 0) (E : Matrix ι ι K)
    (he : E * E = (-A ^ 2 - A⁻¹ ^ 2) • E) :
    (A • 1 + A⁻¹ • E) * (A⁻¹ • 1 + A • E) = 1 := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, he]
  match_scalars <;> field_simp <;> ring

abbrev Triple := Fin 2 × (Fin 2 × Fin 2)

def cupLeft (A : K) : Matrix Triple (Fin 2) K :=
  fun p x => cup A p.1 p.2.1 * (1 : Matrix (Fin 2) (Fin 2) K) p.2.2 x

def cupRight (A : K) : Matrix Triple (Fin 2) K :=
  fun p x => (1 : Matrix (Fin 2) (Fin 2) K) p.1 x * cup A p.2.1 p.2.2

lemma liftL (A a b : K) :
    tensL (a • 1 + b • tl A) = a • 1 + b • (cupLeft A * capLeft A) := by
  ext ⟨i,j,k⟩ ⟨x,y,z⟩
  simp [tensL, tl, cupLeft, capLeft, Matrix.mul_apply, Matrix.one_apply,
    ite_mul, mul_ite]
  split_ifs <;> simp_all <;> ring

lemma liftR (A a b : K) :
    tensR (a • 1 + b • tl A) = a • 1 + b • (cupRight A * capRight A) := by
  ext ⟨i,j,k⟩ ⟨x,y,z⟩
  simp [tensR, tl, cupRight, capRight, Matrix.mul_apply, Matrix.one_apply,
    ite_mul, mul_ite]
  split_ifs <;> simp_all <;> ring

lemma contractions (h : A ≠ 0) :
    capLeft A * cupRight A = 1 ∧ capRight A * cupLeft A = 1 ∧
    capLeft A * cupLeft A = (-A ^ 2 - A⁻¹ ^ 2) • 1 ∧
    capRight A * cupRight A = (-A ^ 2 - A⁻¹ ^ 2) • 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x y <;> fin_cases x <;> fin_cases y <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      capLeft, capRight, cupLeft, cupRight, Matrix.one_apply, cup, cap, h] <;> ring

-- The two ways of removing a cap, and their duals with cups, give the braid relation.
lemma braid {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : A ≠ 0) (U V : Matrix ι κ K) (C D : Matrix κ ι K)
    (cv : C * V = 1) (du : D * U = 1)
    (cu : C * U = (-A ^ 2 - A⁻¹ ^ 2) • 1)
    (dv : D * V = (-A ^ 2 - A⁻¹ ^ 2) • 1) :
    let X := A • 1 + A⁻¹ • (U * C)
    let Y := A • 1 + A⁻¹ • (V * D)
    X * Y * X = Y * X * Y ∧ D * X = C * (A⁻¹ • 1 + A • (V * D)) := by
  intro X Y
  let X' := A⁻¹ • 1 + A • (U * C)
  let Y' := A⁻¹ • 1 + A • (V * D)
  have xx : X * X' = 1 := by
    apply inverse h
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, cu, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  have yy : Y' * Y = 1 := by
    apply mul_eq_one_comm.mp
    apply inverse h
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, dv, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  have slide : D * X = C * Y' := by
    simp only [X, Y', Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc, du, cv, Matrix.one_mul, add_comm]
  have insertCup : Y * U = X' * V := by
    simp only [Y, X', Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, du, cv, Matrix.mul_one, add_comm]
  have cups : X * Y * U = V := by
    rw [Matrix.mul_assoc, insertCup, ← Matrix.mul_assoc, xx, Matrix.one_mul]
  have caps : D * (X * Y) = C := by
    rw [← Matrix.mul_assoc, slide, Matrix.mul_assoc, yy, Matrix.mul_one]
  refine ⟨?_, slide⟩
  have intertwine (P : Matrix ι ι K) (pu : P * U = V) (dp : D * P = C) :
      P * X = Y * P := by
    unfold X Y
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, pu, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_assoc, dp]
  rw [Matrix.mul_assoc Y X Y]
  exact intertwine _ cups caps

lemma framing (h : A ≠ 0) :
    closeRight A (crossing A) = (-A ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K) ∧
    closeRight A (crossingInv A) = (-A⁻¹ ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  constructor <;> ext x y <;> fin_cases x <;> fin_cases y <;>
    simp [closeRight, crossing, crossingInv, tl, Fin.sum_univ_two, cup, cap,
      Matrix.one_apply, h] <;> field_simp <;> ring

end Bracket

open Bracket

theorem OMA.solution : type_of% @OMA.S_mo_358875.main := by
  intro K _ A h
  have cancel : crossing A * crossingInv A = 1 := inverse h _ (square A)
  obtain ⟨cv, du, cu, dv⟩ := contractions h
  obtain ⟨yb, slide⟩ := braid h (cupLeft A) (cupRight A) (capLeft A) (capRight A) cv du cu dv
  refine ⟨snake h, snake' h, loop A, cancel, mul_eq_one_comm.mp cancel, ?_, ?_, framing h⟩
  · unfold crossing
    rw [liftL, liftR]
    exact yb
  · unfold crossing crossingInv
    rw [liftL, liftR]
    exact slide
