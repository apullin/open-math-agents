import OMAReductions.R_Dickson_generalized_twin_primes_R1
import Mathlib

/-!
Reduction of step Dickson.generalized_twin_primes.R1.H2.

The parity-breaking prime-weighted Selberg moment is split into two parts:
positivity of the Hardy-Littlewood singular series (H1, the unconditional
Euler-product part) and the quantitative prime-weighted lower bound at fixed
standard Selberg parameters (H2, the open parity-breaking core). The main
theorem instantiates the existential sieve parameters and builds the excess
from half the singular series.
-/

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_Dickson_generalized_twin_primes_R1_H2_R1

/-- Positivity of the Hardy-Littlewood singular series for the pair. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    0 < ∏' p : Nat.Primes,
      (1 - ((({0, 2 * m} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) /
        (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2

/-- Parity-breaking prime-weighted moment at fixed Selberg parameters. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ᶠ N : ℕ in atTop,
      (∏' p : Nat.Primes,
          (1 - ((({0, 2 * m} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) /
            (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2 +
        (∏' p : Nat.Primes,
          (1 - ((({0, 2 * m} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) /
            (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2) / 2) *
        ((N : ℝ) * (Real.log ((N : ℝ) ^ ((1 : ℝ) / 8))) ^ (2 + 2 * 1) *
          (Nat.choose (2 * 1) 1 : ℝ) / (Nat.factorial (2 + 2 * 1) : ℝ)) *
        Real.log (N : ℝ) ≤
        ∑ n ∈ Finset.Ioc N (2 * N),
          ((if n.Prime then Real.log (n : ℝ) else 0) +
            (if (n + 2 * m).Prime then Real.log ((n + 2 * m : ℕ) : ℝ) else 0)) *
          (((∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((1 : ℝ) / 8)⌋₊).filter
              (fun d => d ∣ ∏ a ∈ ({0, 2 * m} : Finset ℕ), (n + a)),
              (μ d : ℝ) * (Real.log ((N : ℝ) ^ ((1 : ℝ) / 8) / (d : ℝ))) ^ (2 + 1)) /
            (Nat.factorial (2 + 1) : ℝ)) ^ 2)

theorem main : H1 → H2 → OMA.R_Dickson_generalized_twin_primes_R1.H2 := by
  intro h1 h2 m hm
  have hpos := h1 m hm
  have hfreq := h2 m hm
  refine ⟨(1 : ℝ) / 8, by norm_num, by norm_num, 1, by omega,
    (∏' p : Nat.Primes,
      (1 - ((({0, 2 * m} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) /
        (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2) / 2, by linarith, hfreq⟩

end OMA.R_Dickson_generalized_twin_primes_R1_H2_R1
