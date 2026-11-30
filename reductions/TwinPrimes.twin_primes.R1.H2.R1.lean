import OMAReductions.R_TwinPrimes_twin_primes_R1
import Mathlib

/-!
Reduction of `TwinPrimes.twin_primes.R1.H2` (parity-breaking prime-weighted twin
moment) into the GPY prime-weighted asymptotic with explicit constant (H1) plus
the elementary constant comparison isolating the parity barrier (H2).
-/

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_TwinPrimes_twin_primes_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 / 4 → ∀ l : ℕ, 0 < l →
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let S : Finset ℕ := {0, 2}
  let w (N n : ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  let B (N : ℕ) : ℝ := ∑ n ∈ Ioc N (2 * N),
    ((if n.Prime then log (n : ℝ) else 0) +
     (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * w N n
  Tendsto (fun N : ℕ => B N / (C N * log (N : ℝ)))
    atTop (𝓝 ((4 * r * (2 * (l : ℝ) + 1) / (((l : ℝ) + 1) * (2 * (l : ℝ) + 3))) * S2))

def H2 : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l : ℕ, 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧
  let S : Finset ℕ := {0, 2}
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  S2 + δ < 4 * r * (2 * (l : ℝ) + 1) / (((l : ℝ) + 1) * (2 * (l : ℝ) + 3)) * S2

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R1.H2 := by
  intro h1 h2
  obtain ⟨r, hr0, hr4, l, hl, δ, hδ, hgap⟩ := h2
  have hT : Tendsto (fun N : ℕ =>
      (∑ n ∈ Ioc N (2 * N),
        ((if n.Prime then log (n : ℝ) else 0) +
         (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) *
        (((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter
          (fun d => d ∣ ∏ a ∈ ({0, 2} : Finset ℕ), (n + a)),
          (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) /
          (Nat.factorial (2 + l) : ℝ)) ^ 2)) /
      (((N : ℝ) * (log ((N : ℝ) ^ r)) ^ (2 + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)) * log (N : ℝ)))
    atTop (𝓝 ((4 * r * (2 * (l : ℝ) + 1) / (((l : ℝ) + 1) * (2 * (l : ℝ) + 3))) *
      (∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2))) :=
    h1 r hr0 hr4 l hl
  have hgap' : (∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2) + δ <
      4 * r * (2 * (l : ℝ) + 1) / (((l : ℝ) + 1) * (2 * (l : ℝ) + 3)) *
      (∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2) :=
    hgap
  have hEv : ∀ᶠ N : ℕ in atTop,
      (∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2) + δ <
      (∑ n ∈ Ioc N (2 * N),
        ((if n.Prime then log (n : ℝ) else 0) +
         (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) *
        (((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter
          (fun d => d ∣ ∏ a ∈ ({0, 2} : Finset ℕ), (n + a)),
          (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) /
          (Nat.factorial (2 + l) : ℝ)) ^ 2)) /
      ((((N : ℝ) * (log ((N : ℝ) ^ r)) ^ (2 + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)) * log (N : ℝ))) :=
    hT.eventually (Ioi_mem_nhds hgap')
  have hpos : ∀ᶠ N : ℕ in atTop,
      0 < (((N : ℝ) * (log ((N : ℝ) ^ r)) ^ (2 + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)) * log (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega)
    have hR1 : (1 : ℝ) < (N : ℝ) ^ r := Real.one_lt_rpow hN1 hr0
    have hlog : (0 : ℝ) < Real.log ((N : ℝ) ^ r) := Real.log_pos hR1
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega)
    have hch : (0 : ℝ) < (Nat.choose (2 * l) l : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hfact : (0 : ℝ) < ((Nat.factorial (2 + 2 * l)) : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    exact mul_pos (div_pos (mul_pos (mul_pos hN0 (pow_pos hlog _)) hch) hfact)
      (Real.log_pos hN1)
  have hfreq : ∃ᶠ N : ℕ in atTop,
      ((∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2) + δ) *
      ((N : ℝ) * (log ((N : ℝ) ^ r)) ^ (2 + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)) * log (N : ℝ) ≤
      (∑ n ∈ Ioc N (2 * N),
        ((if n.Prime then log (n : ℝ) else 0) +
         (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) *
        (((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter
          (fun d => d ∣ ∏ a ∈ ({0, 2} : Finset ℕ), (n + a)),
          (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) /
          (Nat.factorial (2 + l) : ℝ)) ^ 2)) := by
    have hcomb : ∀ᶠ N : ℕ in atTop,
        (((∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2) + δ) *
        ((N : ℝ) * (log ((N : ℝ) ^ r)) ^ (2 + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ))) * log (N : ℝ) ≤
        (∑ n ∈ Ioc N (2 * N),
        ((if n.Prime then log (n : ℝ) else 0) +
         (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) *
        (((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter
          (fun d => d ∣ ∏ a ∈ ({0, 2} : Finset ℕ), (n + a)),
          (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) /
          (Nat.factorial (2 + l) : ℝ)) ^ 2)) := by
      filter_upwards [hEv, hpos] with N hlt hP
      have hmul : ((∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2) + δ) *
        ((((N : ℝ) * (log ((N : ℝ) ^ r)) ^ (2 + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)) * log (N : ℝ))) <
        (∑ n ∈ Ioc N (2 * N),
        ((if n.Prime then log (n : ℝ) else 0) +
         (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) *
        (((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter
          (fun d => d ∣ ∏ a ∈ ({0, 2} : Finset ℕ), (n + a)),
          (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) /
          (Nat.factorial (2 + l) : ℝ)) ^ 2)) :=
        (lt_div_iff₀ hP).mp hlt
      have hle := le_of_lt hmul
      have hassoc : ((((∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2) + δ) *
        ((N : ℝ) * (log ((N : ℝ) ^ r)) ^ (2 + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ))) * log (N : ℝ)) =
        (((∏' p : Nat.Primes,
        (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 2) + δ) *
        ((((N : ℝ) * (log ((N : ℝ) ^ r)) ^ (2 + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)) * log (N : ℝ)))) :=
        mul_assoc _ _ _
      rwa [← hassoc] at hle
    exact hcomb.frequently
  exact ⟨r, hr0, hr4, l, hl, δ, hδ, hfreq⟩

end OMA.R_TwinPrimes_twin_primes_R1_H2_R1
