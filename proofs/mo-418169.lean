import OMAStatements.S_mo_418169

-- Problem: mo-418169
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem local_on_slices {I X : Type} [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace X] (f : I × X → X)
    (h : ∀ i, IsLocalHomeomorph (fun x => f (i, x))) : IsLocalHomeomorph f := by
  rintro ⟨i, x⟩
  have hi : Topology.IsOpenEmbedding (Prod.mk i : X → I × X) := by
    refine ⟨isEmbedding_prodMkRight i, ?_⟩
    have he : Set.range (Prod.mk i : X → I × X) = Prod.fst ⁻¹' {i} := by
      ext ⟨j, y⟩
      simp [eq_comm]
    rw [he]
    exact (isOpen_discrete _).preimage continuous_fst
  have hf : IsLocalHomeomorph (f ∘ Prod.mk i) := h i
  exact (hf.isLocalHomeomorphOn (s := Set.univ)).of_comp_right
    hi.isLocalHomeomorph.isLocalHomeomorphOn (i, x) ⟨x, trivial, rfl⟩

private theorem finite_pair_fiber {R X : Type} [TopologicalSpace R] [TopologicalSpace X]
    {s t : R → X} (hs : IsLocalHomeomorph s) (hp : IsProperMap (fun r => (s r, t r)))
    (z : X × X) : {r : R | (s r, t r) = z}.Finite := by
  apply (hp.isCompact_preimage (isCompact_singleton (x := z))).finite
  apply hs.isLocalHomeomorphOn.isDiscrete_of_image
  apply Set.Subsingleton.isDiscrete
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  change (s a, t a) = z at ha
  change (s b, t b) = z at hb
  exact congrArg Prod.fst (ha.trans hb.symm)

theorem OMA.solution : type_of% @OMA.S_mo_418169.main := by
  constructor
  · intro G X _ _ _ _ _ _ _ _
    have hs : IsLocalHomeomorph (fun a : G × X => a.2) :=
      local_on_slices _ fun _ => (Homeomorph.refl X).isLocalHomeomorph
    have ht : IsLocalHomeomorph (fun a : G × X => a.1 • a.2) :=
      local_on_slices _ fun g => (Homeomorph.smul (α := X) g).isLocalHomeomorph
    have hp : IsProperMap (fun a : G × X => (a.2, a.1 • a.2)) :=
      isProperMap_of_comp_of_t2 (hs.continuous.prodMk ht.continuous) continuous_fst
        isProperMap_snd_of_compactSpace
    exact ⟨hs, ht, hp, finite_pair_fiber hs hp, fun _ => inferInstance⟩
  · intro R X _ _ s t hs hp x y
    simpa only [Prod.mk.injEq] using finite_pair_fiber hs hp (x, y)
