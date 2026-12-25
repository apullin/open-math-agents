import OMAStatements.S_mo_160788

-- Problem: mo-160788
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160788.main) := by ...). No sorry, no axiom, no native_decide.

-- Proof sketch (principal-symbol level, cf. Hormander ALPDO IV, Ch. 25 as cited in the
-- MathOverflow answer): on overlaps a i = g i j * a j with g i j nonzero, so nonvanishing
-- is frame independent; the elliptic set is open by continuity of a i on the open U i;
-- and over S the reciprocal b i = (a i)⁻¹ is smooth and transforms by (g i j)⁻¹.
theorem OMA.solution : type_of% @OMA.S_mo_160788.main := by
  intro E ι _ _ U g a hU hcov ha hg
  have key : ∀ i x, x ∈ U i → (x ∈ OMA.S_mo_160788.elliptic U a ↔ a i x ≠ 0) := by
    intro i x hx
    constructor
    · rintro ⟨j, hj, hne⟩
      obtain ⟨hgne, heq⟩ := hg i j x hx hj
      rw [heq]
      exact mul_ne_zero hgne hne
    · intro h
      exact ⟨i, hx, h⟩
  refine ⟨?_, key, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨i, hx, hne⟩
    have hcont : ContinuousAt (a i) x :=
      (ha i).continuousOn.continuousAt ((hU i).mem_nhds hx)
    filter_upwards [hcont.eventually_ne hne, (hU i).mem_nhds hx] with y hy1 hy2
    exact ⟨i, hy2, hy1⟩
  · intro S
    constructor
    · intro hS
      refine ⟨fun i x => (a i x)⁻¹, ?_, ?_, ?_⟩
      · intro i
        exact ((ha i).mono Set.inter_subset_right).fun_inv
          (fun x hx => (key i x hx.2).1 (hS hx.1))
      · intro i x hxS hxU
        exact mul_inv_cancel₀ ((key i x hxU).1 (hS hxS))
      · intro i j x _ hxi hxj
        obtain ⟨_, heq⟩ := hg i j x hxi hxj
        simp only [heq, mul_inv]
    · rintro ⟨b, _, hb2, _⟩ x hx
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, hi, left_ne_zero_of_mul_eq_one (hb2 i x hx hi)⟩
