import OMAStatements.S_mo_96459

-- Problem: mo-96459
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96459.main) := by ...). No sorry, no axiom, no native_decide.

open OMA.S_mo_96459

-- Key lemma: for a differentiable h, the derivative of the split section
-- (x,z) ↦ (h(x,z), z) is u(v,w) = (a v + b w, w). It is Fredholm because
-- (y,w) ↦ (0,w) is a quasi-inverse: the two composites differ from the identity by
-- (v,w) ↦ (-v,0) and (y,w) ↦ (b w - y,0). Both have range inside the finite-dimensional
-- factor E × 0 or F × 0.
theorem OMA.Sol96459.sectionMap_fderiv_isFredholm {E F Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : E × Z → F) (hh : Differentiable ℝ h) (p : E × Z) :
    (fderiv ℝ (sectionMap h) p).IsFredholm := by
  have hd : HasFDerivAt (sectionMap h)
      ((fderiv ℝ h p).prod (ContinuousLinearMap.snd ℝ E Z)) p :=
    (hh p).hasFDerivAt.prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse
    (v := (ContinuousLinearMap.inr ℝ E Z).comp (ContinuousLinearMap.snd ℝ F Z))
  constructor
  · apply LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mpr
    have : ((ContinuousLinearMap.inr ℝ E Z).comp (ContinuousLinearMap.snd ℝ F Z) :
          F × Z →ₗ[ℝ] E × Z) ∘ₗ
        (((fderiv ℝ h p).prod (ContinuousLinearMap.snd ℝ E Z)) : E × Z →ₗ[ℝ] F × Z) -
          LinearMap.id = (LinearMap.inl ℝ E Z) ∘ₗ (-(LinearMap.fst ℝ E Z)) := by
      apply LinearMap.ext
      rintro ⟨x, z⟩
      simp
    rw [this]
    exact LinearMap.HasFiniteRange.of_isNoetherian_rng.comp_left _
  · apply LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mpr
    set T := (((fderiv ℝ h p).prod (ContinuousLinearMap.snd ℝ E Z)) : E × Z →ₗ[ℝ] F × Z) ∘ₗ
        ((ContinuousLinearMap.inr ℝ E Z).comp (ContinuousLinearMap.snd ℝ F Z) :
          F × Z →ₗ[ℝ] E × Z) - LinearMap.id with hT
    have : T = (LinearMap.inl ℝ F Z) ∘ₗ ((LinearMap.fst ℝ F Z) ∘ₗ T) := by
      apply LinearMap.ext
      rintro ⟨y, z⟩
      simp [hT]
    rw [this]
    exact LinearMap.HasFiniteRange.of_isNoetherian_rng.comp_left _

-- (→): g x := H 1 (x,0) is differentiable, agrees with f (·,0) on A, and never vanishes,
--      since sectionMap (H 1) (x,0) = (H 1 (x,0), 0) ≠ 0.
-- (←): use the straight-line homotopy H t p = (1 - t) • f p + t • g p.1. It is fixed on
--      A × 0, ends at a section whose first component on Z = 0 is g (never zero), and every
--      slice derivative is Fredholm by the key lemma above.
theorem OMA.solution : type_of% @OMA.S_mo_96459.main := by
  intro E F Z _ _ _ _ _ _ _ _ _ A f hf
  constructor
  · rintro ⟨H, -, -, hHd, -, hHA, hH1⟩
    refine ⟨fun x => H 1 (x, 0), ?_, fun x hx => hHA 1 x hx, fun x hx => hH1 (x, 0) ?_⟩
    · exact (hHd 1).comp (differentiable_id.prodMk (differentiable_const _))
    · simp [sectionMap, hx]
  · rintro ⟨g, hg, hgA, hg0⟩
    have hdiff : ∀ t : ℝ, Differentiable ℝ (fun p : E × Z => (1 - t) • f p + t • g p.1) :=
      fun t => (hf.const_smul (1 - t)).add ((hg.comp differentiable_fst).const_smul t)
    refine ⟨fun t p => (1 - t) • f p + t • g p.1, ?_, ?_, hdiff, ?_, ?_, ?_⟩
    · have hfc := hf.continuous
      have hgc := hg.continuous
      show Continuous fun q : ℝ × (E × Z) => (1 - q.1) • f q.2 + q.1 • g q.2.1
      fun_prop
    · funext p
      simp
    · intro t p
      exact OMA.Sol96459.sectionMap_fderiv_isFredholm _ (hdiff t) p
    · intro t x hx
      simp only [hgA x hx]
      rw [← add_smul, sub_add_cancel, one_smul]
    · intro p hp
      simp only [sectionMap, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_self, zero_smul,
        one_smul, zero_add] at hp
      exact hg0 p.1 hp.1
