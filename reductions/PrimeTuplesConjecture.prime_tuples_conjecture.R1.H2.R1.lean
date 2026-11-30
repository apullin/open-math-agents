import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1

/-!
Reduction of step PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2: split the
genuine prime tuples conjecture according to whether all slopes coincide.

H1 is the equal-slope (Dickson-type) case, which already contains twin primes
(n, n + 2). H2 is the case with at least two distinct slopes.
-/

-- Reduction PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2.R1 of step
-- PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2
-- Splits the genuine prime tuples conjecture along slope equality: tuples with
-- a single repeated slope (H1) versus tuples with at least two distinct slopes (H2).

namespace OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1

/-- Equal-slope tuples (Dickson-type case, contains twin primes). -/
def H1 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
    (∀ i j, a i = a j) →
    ¬ (∀ i j, b i = b j) →
    Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}

/-- Tuples with at least two distinct slopes. -/
def H2 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
    ¬ (∀ i j, a i = a j) →
    Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}

theorem main : H1 → H2 → OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1.H2 := by
  intro h1 h2 k hk a b hab hne
  by_cases ha : ∀ i j, a i = a j
  · refine h1 hk a b hab ha ?_
    intro hcon
    exact hne fun i j => ⟨ha i j, hcon i j⟩
  · exact h2 hk a b hab ha

end OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1
