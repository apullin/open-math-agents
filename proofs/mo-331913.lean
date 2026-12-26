import OMAStatements.S_mo_331913
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

-- Problem: mo-331913
-- Credit: @apullin

open OMA.S_mo_331913

-- A nonzero complex differential would take a suitable direction to G z itself.
private theorem critical {m : ℕ} {G : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hd : DifferentiableAt ℂ G z) (hne : G z ≠ 0)
    (hm : IsLocalMax (fun w => ‖G w‖ ^ 2) z) : fderiv ℂ G z = 0 := by
  have h := hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.restrictScalars ℝ).norm_sq
  ext v
  by_contra hv
  have hv' : fderiv ℂ G z v ≠ 0 := hv
  have hrad := DFunLike.congr_fun h ((G z / fderiv ℂ G z v) • v)
  change (2 : ℕ) • inner ℝ (G z) (fderiv ℂ G z ((G z / fderiv ℂ G z v) • v)) = 0 at hrad
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv', real_inner_self_eq_norm_sq] at hrad
  simpa [hne] using hrad

private theorem pointKahler : IsKahler 0 (Fin 0 → ℂ) := by
  refine ⟨Unit, fun _ => Set.univ, fun _ => chartAt (Fin 0 → ℂ) (0 : Fin 0 → ℂ),
    fun _ _ => 0, fun _ => isOpen_univ, fun _ => ⟨(), Set.mem_univ _⟩,
    fun _ => chart_mem_atlas _ _, ?_, ?_, ?_⟩
  · intro i
    rw [chartAt_self_eq]
    exact Set.Subset.rfl
  · intro i
    exact ⟨contDiffOn_const, fun _ _ v hv => (hv (Subsingleton.elim v 0)).elim⟩
  · intro i j x _ _ v
    simp [hess, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)]

-- Properness is into the whole complex plane, so the bounded image is compact.
private theorem family_zero {n : ℕ} (fam : Family n) (a : fam.Y.X) : fam.π a = 0 := by
  have hc : IsCompact (Set.range fam.π) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset fam.properπ.isClosed_range ?_
    rintro _ ⟨y, rfl⟩
    exact Metric.ball_subset_closedBall (fam.disk y)
  obtain ⟨_, ⟨x, rfl⟩, hmax⟩ := hc.exists_isMaxOn
    ⟨fam.π a, Set.mem_range_self a⟩ (continuous_norm.pow 2).continuousOn
  by_contra ha
  have hx : fam.π x ≠ 0 := by
    have hle : ‖fam.π a‖ ^ 2 ≤ ‖fam.π x‖ ^ 2 := hmax (Set.mem_range_self a)
    intro h0
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hle
    exact (not_lt_of_ge hle) (by positivity)
  obtain ⟨i, hi, _, W, ho, hz, hF, G, hd, he, hn⟩ := fam.submersion x hx
  let z := (fam.Y.e i ⟨x, hi⟩).1
  have heq : fam.π x = G z := he x hi hz
  apply hn
  apply critical (hd.differentiableAt (ho.mem_nhds hz)) (heq ▸ hx)
  have hv : z ∈ fam.Y.V i := (fam.Y.e i ⟨x, hi⟩).2.1
  apply IsMaxOn.isLocalMax _ ((ho.inter (fam.Y.openV i)).mem_nhds ⟨hz, hv⟩)
  intro w hw
  -- Every w in the open intersection satisfies the model equations and lifts to Y.
  let p : {w // w ∈ fam.Y.V i ∧ fam.Y.F i w = 0} := ⟨w, hw.2, hF w hw.1 hw.2⟩
  let y := (fam.Y.e i).symm p
  have hy : (fam.Y.e i) y = p := (fam.Y.e i).apply_symm_apply p
  have hyw : fam.π y.1 = G w := by
    have h := he y.1 y.2 (by change (fam.Y.e i y).1 ∈ W; rw [hy]; exact hw.1)
    change fam.π y.1 = G (fam.Y.e i y).1 at h
    rw [hy] at h
    exact h
  change ‖G w‖ ^ 2 ≤ ‖G z‖ ^ 2
  rw [← hyw, ← heq]
  exact hmax (Set.mem_range_self _)

private theorem not_deformable {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (a : M) : ¬ DeformableToProjective n M := by
  rintro ⟨fam, t, ht, _, _, h, _⟩
  have he : fam.π (h a).1 = t := (h a).2
  exact ht (he.symm.trans (family_zero fam _))

theorem OMA.solution : type_of% @OMA.S_mo_331913.main := by
  have hc : IsClosedComplexManifold 0 (Fin 0 → ℂ) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hn := not_deformable (n := 0) (0 : Fin 0 → ℂ)
  constructor
  · intro sys
    exact ⟨0, Fin 0 → ℂ, inferInstance, inferInstance, hc,
      ⟨sys.kahlerSymmetry _ _ hc pointKahler, sys.kahlerDegeneration _ _ hc pointKahler⟩, hn⟩
  · exact ⟨0, Fin 0 → ℂ, inferInstance, inferInstance, hc, pointKahler, hn⟩
