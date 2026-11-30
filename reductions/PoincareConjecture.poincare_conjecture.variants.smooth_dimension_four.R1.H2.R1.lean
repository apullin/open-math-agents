import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1
import Mathlib

/-!
Smoothing plus covering rigidity split of the no-exotic-4-sphere step.

Reduction PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H2.R1.
The two hypotheses separate the analytic smoothing input from the topological
rigidity input: H1 approximates a given homeomorphism to the 4-sphere by a smooth
local diffeomorphism, and H2 promotes a covering of the 4-sphere equipped with a
homotopy section to a bijection. Together they yield a diffeomorphism, closing H2
of the parent reduction. The straight line homotopy argument is adapted, with only
the dimension changed, from the merged reduction for smooth_for_three.R1.H2.R1.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1

open scoped Manifold ContDiff EuclideanGeometry ContinuousMap unitInterval Topology
open Metric ContinuousMap
open Set

private theorem nearHomotopy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : (Metric.sphere (0 : V) 1) → (Metric.sphere (0 : V) 1)) (hg : Continuous g) (near : ∀ y, dist (g y) y < 1) :
    ∃ H : C(I × (Metric.sphere (0 : V) 1), (Metric.sphere (0 : V) 1)), (∀ y, H (0, y) = g y) ∧ ∀ y, H (1, y) = y := by
  let v (p : I × (Metric.sphere (0 : V) 1)) : V := (p.2 : V) + (1 - p.1.val) • ((g p.2 : V) - p.2)
  have hv : Continuous v := continuous_subtype_val.comp continuous_snd |>.add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (((continuous_subtype_val.comp hg).comp continuous_snd).sub (continuous_subtype_val.comp continuous_snd)))
  have unit (y : (Metric.sphere (0 : V) 1)) : ‖(y : V)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have nz (p : I × (Metric.sphere (0 : V) 1)) : v p ≠ 0 := by
    intro hz
    have len : ‖((g p.2 : V) - (p.2 : V))‖ < 1 := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using near p.2
    have h : ‖(1 - p.1.val) • ((g p.2 : V) - (p.2 : V))‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.property.1])).trans_lt len
    have heq : (1 - p.1.val) • ((g p.2 : V) - (p.2 : V)) = -(p.2 : V) :=
      eq_neg_of_add_eq_zero_right hz
    rw [heq, norm_neg, unit] at h
    exact (lt_irrefl _ h)
  let F (p : I × (Metric.sphere (0 : V) 1)) : (Metric.sphere (0 : V) 1) := ⟨‖v p‖⁻¹ • v p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz p))]⟩
  have hc : Continuous F := ((hv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (nz p))).smul hv).subtype_mk _
  refine ⟨⟨F, hc⟩, ?_, ?_⟩ <;> intro y <;> apply Subtype.ext <;> simp [F, v, unit]

/-- The smoothing input: approximate the given topological parametrization within
unit chordal distance by a smooth map that is a local diffeomorphism. -/
def H1 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [SecondCountableTopology M] (e : M ≃ₜ S),
    ∃ f : M → S, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f ∧ ∀ x, dist (f x) (e x) < 1

/-- The rigidity input: a covering of the 4-sphere by a preconnected space that
admits a homotopy section has one sheet, hence is bijective. -/
def H2 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  ∀ (E : Type) [TopologicalSpace E] [T2Space E] [PreconnectedSpace E] (f : E → S)
    (s₀ : C(S, E)) (Hh : C(I × S, S)),
    IsCoveringMap f → (∀ y, Hh (0, y) = f (s₀ y)) → (∀ y, Hh (1, y) = y) →
    Function.Bijective f

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1.H2 := by
  intro approx covering M _ _ _ _ _ _ e
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  have rankGt : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 5)) := by
    rw [← Module.finrank_eq_rank]
    norm_num
  let _ : ConnectedSpace S := isConnected_iff_connectedSpace.mp
    (isConnected_sphere rankGt 0 (by norm_num : (0 : ℝ) ≤ 1))
  let _ : ConnectedSpace M := e.connectedSpace_iff.mpr inferInstance
  obtain ⟨f, hf, hnear⟩ := approx M e
  let g : S → S := f ∘ e.symm
  have hg : Continuous g := hf.isLocalHomeomorph.continuous.comp e.symm.continuous
  obtain ⟨H, h₀, h₁⟩ := nearHomotopy g hg (fun y => by simpa [g] using hnear (e.symm y))
  have hcov : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp hf.isLocalHomeomorph
  exact ⟨hf.diffeomorphOfBijective (covering M f ⟨e.symm, e.symm.continuous⟩ H hcov h₀ h₁)⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1
