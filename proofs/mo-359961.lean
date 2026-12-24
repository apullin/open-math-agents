import OMAStatements.S_mo_359961

-- Problem: mo-359961
-- Credit: @apullin

open Polynomial OMA.S_mo_359961

private lemma sq_pow (k n : ℕ) :
    steenrodSq k (X ^ n) = (n.choose k : ZMod 2) • X ^ (n + k) := by
  simp [steenrodSq, X_pow_eq_monomial]

-- Pascal propagates the agreement of rows 8 and 0 in the first eight columns.
private lemma period (n k : ℕ) (hk : k < 8) :
    ((8 + n).choose k : ZMod 2) = (n.choose k : ZMod 2) := by
  induction n generalizing k with
  | zero => interval_cases k <;> decide
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [← Nat.add_assoc, Nat.choose_succ_succ', Nat.cast_add, ih _ hk, ih k (by omega)]

-- On monomials the Cartan formula is Vandermonde’s convolution.
private lemma cartan (k : ℕ) (p q : (ZMod 2)[X]) : steenrodSq k (p * q) =
    ∑ i ∈ Finset.range (k + 1), steenrodSq i p * steenrodSq (k - i) q := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [add_mul, hp, hr, Finset.sum_add_distrib]
  | monomial m a =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simp [mul_add, hq, hr, Finset.sum_add_distrib]
    | monomial n b =>
      simp only [← smul_X_eq_monomial, smul_mul_assoc, mul_smul_comm, ← pow_add, map_smul,
        sq_pow, Nat.add_choose_eq m n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.cast_sum, Nat.cast_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      apply Finset.sum_congr rfl
      intro i hi
      have e : m + i + (n + (k - i)) = m + n + k := by
        simp at hi
        omega
      simp only [e, smul_smul, mul_assoc, mul_left_comm, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_359961.main := by
  refine ⟨?_, ?_, ?_, cartan, ?_, ?_, ?_, ?_⟩
  · apply (basisMonomials _).ext
    intro n
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow, sq_pow]
  · simpa using sq_pow 1 1
  · intro k n h
    simp [sq_pow, Nat.choose_eq_zero_of_lt h]
  -- Compare the four pairs of maps on powers of X, then compare their scalars.
  all_goals
    apply (basisMonomials _).ext
    intro n
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
      LinearMap.zero_apply, LinearMap.add_apply, sq_pow, map_smul, smul_smul,
      Nat.add_assoc, Nat.reduceAdd, ← add_smul]
    try rw [← zero_smul (ZMod 2) (X ^ (n + 4) : (ZMod 2)[X])]
    congr 1
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 8
      · interval_cases n <;> decide
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      simp (disch := decide) only [Nat.add_assoc, period]
      exact ih m (by omega)
