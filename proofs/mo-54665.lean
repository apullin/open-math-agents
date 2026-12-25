import OMAStatements.S_mo_54665

-- Problem: mo-54665
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Finset

private theorem subset_interval_sign {D : Type*} [Fintype D] [DecidableEq D]
    {I K : Finset D} (h : I ⊆ K) :
    (∑ J ∈ univ.filter (fun J => I ⊆ J ∧ J ⊆ K), (-1 : ℤ) ^ (J \ I).card) =
      if K = I then 1 else 0 := by
  calc
    _ = ∑ T ∈ (K \ I).powerset, (-1 : ℤ) ^ T.card := by
      refine sum_bij' (fun J _ => J \ I) (fun T _ => T ∪ I) ?_ ?_ ?_ ?_ ?_
      · exact fun J hj => mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hj).2.2 Subset.rfl)
      · intro T ht
        exact mem_filter.mpr ⟨mem_univ _, subset_union_right, union_subset
          (Subset.trans (mem_powerset.mp ht) sdiff_subset) h⟩
      · exact fun J hj => sdiff_union_of_subset (mem_filter.mp hj).2.1
      · intro T ht
        have := mem_powerset.mp ht
        ext x
        grind
      · intros; rfl
    _ = _ := by
      have he : K ⊆ I ↔ K = I := ⟨fun hk => Subset.antisymm hk h, by grind⟩
      simp only [sum_powerset_neg_one_pow_card, sdiff_eq_empty_iff_subset, he]

theorem OMA.solution : type_of% @OMA.S_mo_54665.main := by
  intro D A _ _ _ irr ind hind I
  symm
  simp_rw [hind, smul_sum]
  rw [sum_comm' (t' := univ.filter (fun K => I ⊆ K))
    (s' := fun K => univ.filter (fun J => I ⊆ J ∧ J ⊆ K)) (by
      intro J K
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h, h.1.trans h.2⟩, And.left⟩)]
  simp_rw [← sum_smul]
  rw [sum_eq_single I]
  · rw [subset_interval_sign (Subset.refl I), if_pos rfl, one_smul]
  · intro K hK hne
    rw [subset_interval_sign (mem_filter.mp hK).2, if_neg hne, zero_smul]
  · simp
