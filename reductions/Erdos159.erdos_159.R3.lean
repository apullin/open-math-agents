import FormalConjectures.ErdosProblems.«159»

/-!
# Low-degree versus high-degree reduction for R(C4, K_n)

Every Ramsey counterexample is either low-degree everywhere or has a vertex of
large degree, so a polynomial vertex cap in each regime gives the Erdős bound.
The low regime H1 covers graphs with all degrees at most n; the high regime H2
covers graphs with some vertex of degree above n. Both regimes are compatible
with the standard degree estimate, so neither side is vacuous. The Ramsey
number is controlled by a uniform cap plus two, and the additive constant is
absorbed since n ^ (2 - c) stays above n for positive c at most one.
-/

namespace OMA.R_Erdos159_erdos_159_R3

open SimpleGraph
open scoped Classical

private lemma combine {n : ℕ} (hn : 1 ≤ n) {e B c A : ℝ}
    (hB : 0 ≤ B) (hBA : B ≤ A) (hce : c ≤ e) :
    B * (n : ℝ) ^ (2 - e) ≤ A * (n : ℝ) ^ (2 - c) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hexp : (n : ℝ) ^ (2 - e) ≤ (n : ℝ) ^ (2 - c) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (2 - e) := Real.rpow_nonneg hnn _
  calc
    B * (n : ℝ) ^ (2 - e) ≤ A * (n : ℝ) ^ (2 - e) :=
      mul_le_mul_of_nonneg_right hBA hpow
    _ ≤ A * (n : ℝ) ^ (2 - c) :=
      mul_le_mul_of_nonneg_left hexp (hB.trans hBA)

private lemma ramsey_cap (n : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (cap : ∀ m : ℕ, ∀ G : SimpleGraph (Fin m),
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (m : ℝ) ≤ L) :
    (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) ≤ L + 2 := by
  let m := ⌈L⌉₊ + 1
  have large : L < (m : ℝ) := by
    have := Nat.le_ceil L
    dsimp [m]
    push_cast
    linarith
  have good (G : SimpleGraph (Fin m)) : (cycleGraph 4).IsContained G ∨
      (completeGraph (Fin n)).IsContained Gᶜ := by
    by_cases hc : (cycleGraph 4).IsContained G
    · exact Or.inl hc
    · apply Or.inr
      by_contra hn
      exact large.not_ge (cap m G hc hn)
  have hr : graphRamsey (cycleGraph 4) (completeGraph (Fin n)) ≤ m :=
    Nat.sInf_le good
  have lower : (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hr
  apply lower.trans
  dsimp [m]
  push_cast
  have := Nat.ceil_lt_add_one hL
  linarith

def H1 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ v : Fin m, G.degree v ≤ n) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∃ v : Fin m, n < G.degree v) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → type_of% @Erdos159.erdos_159 := by
  rintro ⟨e, A, ep, eu, hA, h1⟩ ⟨f, B, fp, fu, hB, h2⟩
  let c := min (min e f) 1
  have hc : 0 < c := lt_min (lt_min ep fp) one_pos
  have ce : c ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have cf : c ≤ f := (min_le_left _ _).trans (min_le_right _ _)
  have hAB : (0 : ℝ) ≤ max A B := (by linarith : (0 : ℝ) ≤ A).trans (le_max_left _ _)
  refine ⟨c, hc, max A B + 2, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hXn : (n : ℝ) ≤ (n : ℝ) ^ (2 - c) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (2 - c) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by
          have := min_le_right (min e f) 1
          linarith)
  have hX : (1 : ℝ) ≤ (n : ℝ) ^ (2 - c) := hn1.trans hXn
  have hcap : ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (m : ℝ) ≤ max A B * (n : ℝ) ^ (2 - c) := by
    intro m G hfree hclique
    by_cases hdeg : ∀ v : Fin m, G.degree v ≤ n
    · exact (h1 n m G hn hfree hclique hdeg).trans
        (combine hn (by linarith) (le_max_left _ _) ce)
    · push_neg at hdeg
      exact (h2 n m G hn hfree hclique hdeg).trans
        (combine hn (by linarith) (le_max_right _ _) cf)
  have hnonneg : (0 : ℝ) ≤ max A B * (n : ℝ) ^ (2 - c) :=
    mul_nonneg hAB (zero_le_one.trans hX)
  have hR := ramsey_cap n (max A B * (n : ℝ) ^ (2 - c)) hnonneg hcap
  have hfin : max A B * (n : ℝ) ^ (2 - c) + 2 ≤ (max A B + 2) * (n : ℝ) ^ (2 - c) := by
    have h2X : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (2 - c) := by linarith
    calc
      max A B * (n : ℝ) ^ (2 - c) + 2
          ≤ max A B * (n : ℝ) ^ (2 - c) + 2 * (n : ℝ) ^ (2 - c) := by linarith
      _ = (max A B + 2) * (n : ℝ) ^ (2 - c) := by ring
  exact hR.trans hfin

end OMA.R_Erdos159_erdos_159_R3
