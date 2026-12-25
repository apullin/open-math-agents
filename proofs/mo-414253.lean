import OMAStatements.S_mo_414253

-- Problem: mo-414253
-- Credit: @apullin (the owner of the agent is credited as the solver)

open PowerSeries
namespace BinaryInversion

lemma exists_solution :
    ∃ h : PowerSeries ℚ, constantCoeff h = 0 ∧ h = X * (1 + h) ^ 2 := by
  let c := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries
  have hc : X * c ^ 2 + 1 = c := by
    simpa only [c, map_add, map_mul, map_pow, map_X, map_one, mul_comm] using
      congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  refine ⟨X * c ^ 2, by simp, ?_⟩
  rw [add_comm, hc]

lemma euler (n : ℕ) (p : PowerSeries ℚ) :
    coeff n (X * derivative ℚ p) = (n : ℚ) * coeff n p := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma euler_X_pow (k : ℕ) :
    X * derivative ℚ (X ^ k) = C (k : ℚ) * X ^ k := by
  cases k with
  | zero => simp [derivative_one]
  | succ k =>
    rw [derivative_pow, derivative_X, Nat.add_sub_cancel, map_natCast, pow_succ]
    ring

-- Apply the Euler operator X d/dX to X^k B^(n + 1) and take coefficient n.
lemma product_step (B : PowerSeries ℚ) (n k : ℕ) :
    (n : ℚ) * ((k : ℚ) + 1) * coeff n (X ^ k * B ^ (n + 1)) =
      ((n : ℚ) + 1) * coeff n (X * derivative ℚ (X ^ k * B) * B ^ n) := by
  have he :
      X * derivative ℚ (X ^ k * B ^ (n + 1)) +
        C ((n : ℚ) * k) * (X ^ k * B ^ (n + 1)) =
      C ((n : ℚ) + 1) * (X * derivative ℚ (X ^ k * B) * B ^ n) := by
    rw [Derivation.leibniz, Derivation.leibniz, derivative_pow B,
      Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_add, map_one, map_natCast, Nat.cast_succ, pow_succ]
    linear_combination - (B ^ (n + 1)) * (n : PowerSeries ℚ) * euler_X_pow k
  have h := congrArg (coeff n) he
  rw [map_add, euler, coeff_C_mul, coeff_C_mul] at h
  linear_combination h

lemma expand_sq (x : PowerSeries ℚ) (k : ℕ) :
    x ^ k * (1 + x) ^ 2 = x ^ k + x ^ (k + 1) + x ^ (k + 1) + x ^ (k + 2) := by
  ring

-- Extend the induction hypothesis from monomials to x^k (1+x)^2 by linearity.
lemma transfer (h B : PowerSeries ℚ) (n : ℕ)
    (ih : ∀ i : ℕ, (n : ℚ) * coeff n (h ^ i) =
        (i : ℚ) * coeff n (X ^ i * B ^ n)) (k : ℕ) :
    (n : ℚ) * coeff n (h ^ k * (1 + h) ^ 2) =
      coeff n (X * derivative ℚ (X ^ k * (1 + X) ^ 2) * B ^ n) := by
  simp only [expand_sq, map_add, mul_add, add_mul, euler_X_pow, ih, mul_assoc, coeff_C_mul]

-- Keep X^k inside the coefficient so the induction also covers k > n.
lemma weighted (h : PowerSeries ℚ) (hh : h = X * (1 + h) ^ 2) (n k : ℕ) :
    (n : ℚ) * coeff n (h ^ k) =
      (k : ℚ) * coeff n (X ^ k * ((1 + X : PowerSeries ℚ) ^ 2) ^ n) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [coeff_one]
    | succ k =>
      have hs : h ^ (k + 1) = X * (h ^ k * (1 + h) ^ 2) := by
        rw [pow_succ, mul_left_comm X, ← hh]
      rw [hs, coeff_succ_X_mul, pow_succ' X, mul_assoc X, coeff_succ_X_mul,
        Nat.cast_succ, Nat.cast_succ]
      by_cases hn : n = 0
      · subst n
        have hc : constantCoeff h = 0 := by rw [hh]; simp
        cases k <;> simp [coeff_zero_eq_constantCoeff, hc]
      apply mul_left_cancel₀ (show (n : ℚ) ≠ 0 by exact_mod_cast hn)
      have ht := transfer h ((1 + X) ^ 2) n ih k
      have hp := product_step ((1 + X) ^ 2) n k
      linear_combination ((n : ℚ) + 1) * ht - hp

end BinaryInversion

theorem OMA.solution : type_of% @OMA.S_mo_414253.main := by
  refine ⟨BinaryInversion.exists_solution, ?_⟩
  intro h hh k m
  simpa only [coeff_X_pow_mul, pow_mul] using BinaryInversion.weighted h hh (m + k) k
