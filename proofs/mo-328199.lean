import OMAStatements.S_mo_328199

-- Problem: mo-328199
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_328199
open Matrix

lemma tailA (n : ℕ) (i j : Fin n) :
    cartanA (n+1) i.succ j.succ = cartanA n i j := by
  simp [cartanA]

lemma rowA (n : ℕ) (i : Fin n) :
    cartanA (n+1) 0 i.succ = if i.val = 0 then -1 else 0 := by
  simp [cartanA, Ne.symm (Fin.succ_ne_zero i)]

lemma colA (n : ℕ) (i : Fin n) :
    cartanA (n+1) i.succ 0 = if i.val = 0 then -1 else 0 := by
  simp [cartanA]

lemma minorA (n : ℕ) :
    (cartanA (n+1)).submatrix Fin.succ Fin.succ = cartanA n := by
  ext i j
  exact tailA n i j

-- Deleting row zero and column one leaves a single nonzero first-column entry.
lemma offA (n : ℕ) :
    ((cartanA (n+2)).submatrix Fin.succ (0 : Fin (n+1)).succ.succAbove).det =
      -(cartanA n).det := by
  have h : ((cartanA (n+2)).submatrix Fin.succ
      (0 : Fin (n+1)).succ.succAbove).submatrix Fin.succ Fin.succ = cartanA n := by
    ext i j
    simp only [submatrix_apply, Fin.succ_succAbove_succ, Fin.zero_succAbove, tailA]
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero, h, submatrix_apply, Fin.succ_succAbove_zero, colA]
  simp

lemma detA (n : ℕ) : (cartanA n).det = (n : ℤ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => decide
  | more n h0 h1 =>
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero, minorA, offA, rowA, h0, h1]
    have hd : cartanA (n+2) 0 0 = 2 := by simp [cartanA]
    simp [hd]
    <;> ring

noncomputable def energy (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * (cartanA n i j : ℝ) * x j

lemma stepA (n : ℕ) (x : Fin (n+2) → ℝ) :
    energy (n+2) x = 2 * x 0 ^ 2 - 2 * x 0 * x 1 +
      energy (n+1) (fun i => x i.succ) := by
  have hd : cartanA (n+2) 0 0 = 2 := by simp [cartanA]
  unfold energy
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := n+1), hd, rowA, colA, tailA]
  rw [Finset.sum_add_distrib]
  simp [Fin.sum_univ_succ (n := n)]
  <;> ring

-- After subtracting the first endpoint square, the remaining form
-- is still definite: removing the first vertex peels off a square.
lemma boundA (n : ℕ) (x : Fin (n+1) → ℝ) :
    x 0 ^ 2 ≤ energy (n+1) x ∧ (energy (n+1) x ≤ x 0 ^ 2 → x = 0) := by
  induction n with
  | zero =>
    simp [energy, cartanA]
    constructor
    · nlinarith [sq_nonneg (x 0)]
    · intro h
      funext i
      fin_cases i
      simp
      nlinarith
  | succ n ih =>
    obtain ⟨hl, he⟩ := ih (fun i => x i.succ)
    simp only [Fin.succ_zero_eq_one] at hl he
    rw [stepA]
    constructor
    · nlinarith [sq_nonneg (x 0 - x 1)]
    · intro h
      have ht := he (by nlinarith [sq_nonneg (x 0 - x 1)])
      have h1 : x 1 = 0 := congrFun ht 0
      have h0 : x 0 = 0 := by nlinarith
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      exact congrFun ht j

lemma posA (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ energy n x ∧ (energy n x = 0 → x = 0) := by
  cases n with
  | zero => exact ⟨by simp [energy], fun _ => Subsingleton.elim _ _⟩
  | succ n =>
    obtain ⟨hl, he⟩ := boundA n x
    exact ⟨(sq_nonneg _).trans hl, fun h => he (h.le.trans (sq_nonneg _))⟩

-- Complete squares along the arms of each tree, starting at the leaves.
lemma zeroD (x : Fin 4 → ℝ)
    (h : (∑ i, ∑ j, x i * (cartanD4 i j : ℝ) * x j) = 0) : x = 0 := by
  have hs : (2*x 1 - x 0)^2 + (2*x 2 - x 0)^2 +
      (2*x 3 - x 0)^2 + x 0^2 = 0 := by
    norm_num [Fin.sum_univ_succ, cartanD4] at h
    linarith! only [h]
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg, sq_eq_zero_iff] at hs
  funext i
  fin_cases i <;> simp <;> linarith

lemma detE : cartanE6.det = 3 := by
  change (Matrix.of cartanE6).det = 3
  simp only [cartanE6, norm_det]

lemma zeroE (x : Fin 6 → ℝ)
    (h : (∑ i, ∑ j, x i * (cartanE6 i j : ℝ) * x j) = 0) : x = 0 := by
  have hs : 3*(2*x 0 - x 1)^2 + (3*x 1 - 2*x 2)^2 +
      3*(2*x 4 - x 3)^2 + (3*x 3 - 2*x 2)^2 +
      3*(2*x 5 - x 2)^2 + x 2^2 = 0 := by
    norm_num [Fin.sum_univ_succ, cartanE6] at h
    linarith! only [h]
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg, mul_eq_zero, sq_eq_zero_iff] at hs
  norm_num at hs
  funext i
  fin_cases i <;> simp <;> linarith

-- The adjugate identity kills every quotient class by the determinant.
lemma cokernel_not_int (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ) (hd : M.det ≠ 0) :
    ¬ Nonempty (((Fin k → ℤ) ⧸ LinearMap.range (Matrix.toLin' M)) ≃+ ℤ) := by
  rintro ⟨e⟩
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e.symm 1)
  have h : M.det • e.symm 1 = 0 := by
    rw [← hv, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨M.adjugate *ᵥ v, ?_⟩
    rw [toLin'_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  apply hd
  simpa using congrArg e h

theorem OMA.solution : type_of% @OMA.S_mo_328199.main := by
  refine ⟨fun n => ⟨CartanMatrix.A_transpose n, detA n, posA n⟩,
    ⟨by decide, by decide, zeroD⟩, ⟨by decide, detE, zeroE⟩,
    cokernel_not_int, ⟨by norm_num, by norm_num, by omega⟩, ?_⟩
  intro x y z h
  norm_num [contactVolCoeff, h, contactForm]

