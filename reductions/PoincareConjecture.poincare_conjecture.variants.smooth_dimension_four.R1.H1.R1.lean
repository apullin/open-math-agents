import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1
import Mathlib

/-!
Reduction of the topological four-dimensional Poincare statement to compactness
plus Euclidean puncture recognition.

The target is hypothesis H1 of the smooth-four-sphere split, which is exactly the
statement that every topological 4-manifold homotopy equivalent to the 4-sphere
is homeomorphic to it (Freedman). We split off the two inputs used by the
one-point compactification argument: every homotopy 4-sphere is compact, and a
compact homotopy 4-sphere becomes Euclidean after removing one point. The rest is
the Mathlib one-point compactification API, with no further geometric input.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1

open Set Filter Topology
open scoped ContinuousMap

/-- Every topological 4-manifold homotopy equivalent to the 4-sphere is compact. -/
def H1 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → CompactSpace M

/-- Every compact topological 4-manifold homotopy equivalent to the 4-sphere
becomes Euclidean after removing a single point. -/
def H2 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [CompactSpace M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 →
    ∃ p : M, Nonempty (↥({p}ᶜ : Set M) ≃ₜ EuclideanSpace ℝ (Fin 4))

/-- A compact space which is Euclidean off one point is a sphere, by
one-point compactification. -/
lemma compact_euclidean_puncture {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] (p : M) (n : ℕ)
    (e : ↥({p}ᶜ : Set M) ≃ₜ EuclideanSpace ℝ (Fin n)) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let t := OnePoint.equivOfIsEmbeddingOfRangeEq p
    (Subtype.val : ↥({p}ᶜ : Set M) → M)
    Topology.IsEmbedding.subtypeVal Subtype.range_val
  exact ⟨t.symm.trans (e.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp)))⟩

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1.H1 := by
  intro compact puncture
  show PoincareConjecture.ConjectureFor 4
  intro M _ _ _ e
  letI : CompactSpace M := compact M e
  obtain ⟨p, ⟨t⟩⟩ := puncture M e
  exact compact_euclidean_puncture p 4 t

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1
