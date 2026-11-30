import OMAReductions.R_ABC_abc_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

-- Reduction ABC.abc.R1.H2.R1 of step ABC.abc.R1.H2.
-- Splits the uniform split-cubic estimate into a proved small-height regime
-- and two residual large-height regimes.
--
-- The target asks for B with 2 * X <= rad(z) ^ (2 * (1 + eps)) for every
-- coprime split-cubic instance with B < rad(z). Below the square of the
-- radical (X <= rad(z) ^ 2) this is elementary: 2 <= R ^ (2 * eps) once the
-- radical R is large, and the remaining estimate is pure rpow algebra.
-- Above the square of the radical the problem is the genuine ABC core, so it
-- stays hypothetical, split by the standard anatomy of powerful numbers:
-- either some prime cube divides z (H1), or z is cubefree (H2).

namespace OMA.R_ABC_abc_R1_H2_R1

/-- Large height with powerful radical: some prime cube divides z. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z → B < ABC.radical z →
    Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
    (∃ p : ℕ, p.Prime ∧ p^3 ∣ z) → ABC.radical z ^ 2 < X →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ)^(1 + ε))^2

/-- Large height with cubefree radical: no prime cube divides z. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z → B < ABC.radical z →
    Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
    (∀ p : ℕ, p.Prime → ¬ p^3 ∣ z) → ABC.radical z ^ 2 < X →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ)^(1 + ε))^2

section Proof

private lemma radical_pos (n : ℕ) : 0 < ABC.radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Small-height regime: below the square of the radical the estimate holds
for all large radicals by an elementary rpow comparison. -/
private lemma small_height (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (X z : ℕ),
      X ≤ ABC.radical z ^ 2 → B < ABC.radical z →
      2 * (X : ℝ) ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ ((2 * ε)⁻¹))
  refine ⟨N, fun X z hX hB => ?_⟩
  have hRpos : (0 : ℝ) < ABC.radical z := by
    exact_mod_cast radical_pos z
  have hRN : ((N : ℕ) : ℝ) < ABC.radical z := by exact_mod_cast hB
  have h2eps : (0 : ℝ) < 2 * ε := by linarith
  have hbase : (2 : ℝ) ^ ((2 * ε)⁻¹) < ABC.radical z := lt_trans hN hRN
  have hpow2 : ((2 : ℝ) ^ ((2 * ε)⁻¹)) ^ (2 * ε) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      inv_mul_cancel₀ (ne_of_gt h2eps), Real.rpow_one]
  have hlt : ((2 : ℝ) ^ ((2 * ε)⁻¹)) ^ (2 * ε)
      < (ABC.radical z : ℝ) ^ (2 * ε) :=
    Real.rpow_lt_rpow
      (Real.rpow_nonneg (x := (2 : ℝ)) (by norm_num) _) hbase h2eps
  have h2 : (2 : ℝ) ≤ (ABC.radical z : ℝ) ^ (2 * ε) := by
    rw [hpow2] at hlt
    exact le_of_lt hlt
  have hX : (X : ℝ) ≤ (ABC.radical z : ℝ) ^ 2 := by
    exact_mod_cast hX
  have hexp : (1 + ε) * (((2 : ℕ)) : ℝ) = 2 * ε + 2 := by
    push_cast
    ring
  have hR2 : ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2
      = (ABC.radical z : ℝ) ^ (2 * ε + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le, hexp]
  rw [hR2, Real.rpow_add hRpos, Real.rpow_two]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left hX (by norm_num)

theorem main : H1 → H2 → OMA.R_ABC_abc_R1.H2 := by
  classical
  intro h1 h2 ε hε
  obtain ⟨B1, hB1⟩ := h1 ε hε
  obtain ⟨B2, hB2⟩ := h2 ε hε
  obtain ⟨B3, hB3⟩ := small_height ε hε
  refine ⟨max B1 (max B2 B3), fun X z Y hz hcop hB hdisc hsplit => ?_⟩
  have gB1 : B1 < ABC.radical z := lt_of_le_of_lt (le_max_left _ _) hB
  have gB2 : B2 < ABC.radical z :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB
  have gB3 : B3 < ABC.radical z :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hB
  by_cases hX : X ≤ ABC.radical z ^ 2
  · exact hB3 X z hX gB3
  · have hXlt : ABC.radical z ^ 2 < X := lt_of_not_ge hX
    by_cases hpow : ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ z
    · exact hB1 X z Y hz hcop gB1 hdisc hsplit hpow hXlt
    · exact hB2 X z Y hz hcop gB2 hdisc hsplit
        (fun p hp hdiv => hpow ⟨p, hp, hdiv⟩) hXlt

end Proof

end OMA.R_ABC_abc_R1_H2_R1
