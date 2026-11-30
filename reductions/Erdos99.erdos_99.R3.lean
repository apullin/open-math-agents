import FormalConjectures.ErdosProblems.«99»

-- Reduction Erdos99.erdos_99.R3 of Erdos Problem 99.
-- Hexagonal-bound two-step split: H1 is the Thue hexagonal diameter bound
-- for minimizers, H2 is the remaining triangle-free improvement step.
-- Main is proved below; H1 follows from the hexagonal lattice packing
-- already formalized in R2, so R3 isolates the open core in H2.

open Set Metric EuclideanGeometry Filter

namespace OMA.R_Erdos99_erdos_99_R3

def H1 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ², A.card = n →
    Erdos99.HasMinDist1 A →
    IsMinOn (fun B : Finset ℝ² => Metric.diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A →
    Metric.diam (A : Set ℝ²) ≤ 2 * ((Nat.sqrt (n / 3) : ℝ) + 1)

def H2 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ², A.card = n →
    Erdos99.HasMinDist1 A →
    Metric.diam (A : Set ℝ²) ≤ 2 * ((Nat.sqrt (n / 3) : ℝ) + 1) →
    (¬ ∃ᵉ (p ∈ A) (q ∈ A) (r ∈ A), Erdos99.FormsEquilateralTriangle p q r) →
    ∃ B : Finset ℝ², B.card = n ∧ Erdos99.HasMinDist1 B ∧
      Metric.diam (B : Set ℝ²) < Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → type_of% @Erdos99.erdos_99 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  intro A hcard hA hmin
  by_contra htri
  have hdiam := hn1 A hcard hA hmin
  obtain ⟨B, hBc, hBh, hBlt⟩ := hn2 A hcard hA hdiam htri
  have hle : Metric.diam (A : Set ℝ²) ≤ Metric.diam (B : Set ℝ²) :=
    hmin ⟨hBc, hBh⟩
  linarith

end OMA.R_Erdos99_erdos_99_R3
