import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2
import Mathlib

/-!
Decomposition of step Kakeya.kakeya_set_conjecture.R2.H2.

The step asks for arbitrarily large dimensions in which every Kakeya set has full
Hausdorff dimension. Dimensions 0 and 1 are elementary (proved here as good_zero and
good_one). The remaining content splits into the two classical low-dimensional theorems
plus the open tail in dimensions at least four:

* H1 is the two-dimensional case, proved by Davies.
* H2 is the three-dimensional case, proved by Wang and Zahl.
* H3 is the open tail: unboundedly large good dimensions at or above four.

Given N, use dimension 2 when N is at most 2, dimension 3 when N equals 3, and the tail
hypothesis otherwise.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1

open MeasureTheory AffineMap Metric
open scoped ENNReal

lemma good_zero : ∀ S : Set (EuclideanSpace ℝ (Fin 0)),
    Kakeya.IsKakeya S → ((0 : ℕ) : ℝ≥0∞) ≤ dimH S := by
  intro S _
  simp

lemma good_one : ∀ S : Set (EuclideanSpace ℝ (Fin 1)),
    Kakeya.IsKakeya S → ((1 : ℕ) : ℝ≥0∞) ≤ dimH S := by
  intro S hS
  have hv : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]
  obtain ⟨a, ha⟩ := hS _ hv
  have hne : a ≠ a + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro h
    have h0 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := by
      have h2 : a + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = a + 0 := by
        rw [← h, add_zero]
      exact add_left_cancel h2
    rw [h0, norm_zero] at hv
    exact one_ne_zero hv.symm
  have hle := dimH_mono ha
  rw [affineSegment_eq_segment, Real.dimH_segment hne] at hle
  simpa using hle

def H1 : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
  Kakeya.IsKakeya S → ((2 : ℕ) : ℝ≥0∞) ≤ dimH S

def H2 : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
  Kakeya.IsKakeya S → ((3 : ℕ) : ℝ≥0∞) ≤ dimH S

def H3 : Prop := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 4 ≤ n ∧
  ∀ S : Set (EuclideanSpace ℝ (Fin n)), Kakeya.IsKakeya S → (n : ℝ≥0∞) ≤ dimH S

theorem main : H1 → H2 → H3 → OMA.R_Kakeya_kakeya_set_conjecture_R2.H2 := by
  intro h1 h2 h3 N
  by_cases hN : N ≤ 2
  · exact ⟨2, hN, h1⟩
  · by_cases hN3 : N ≤ 3
    · exact ⟨3, hN3, h2⟩
    · obtain ⟨n, hnN, _hn4, hgood⟩ := h3 N
      exact ⟨n, hnN, hgood⟩

end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1
