import OMAStatements.S_mo_242034

-- Problem: mo-242034
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MulAction

private theorem fixedCountBound (G X : Type) [Group G] [Fintype G] [MulAction G X]
    [∀ g : G, Fintype (fixedBy X g)] [Fintype (Quotient (orbitRel G X))]
    (ht : IsPretransitive G X) :
    (∑ g : G, Fintype.card (fixedBy X g)) ≤ Fintype.card G := by
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group]
  have h : Fintype.card (Quotient (orbitRel G X)) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr
      ((pretransitive_iff_subsingleton_quotient G X).mp ht)
  exact (Nat.mul_le_mul_right _ h).trans_eq (one_mul _)

theorem OMA.solution : type_of% @OMA.S_mo_242034.main := by
  classical
  intro G X _ _ _ _ ht hx
  by_contra! h
  have hlt : (∑ _g : G, (1 : ℕ)) < ∑ g : G, Fintype.card (fixedBy X g) := by
    refine Finset.sum_lt_sum (fun g _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
    · obtain ⟨x, hxg⟩ := h g
      exact Fintype.card_pos_iff.mpr ⟨⟨x, hxg⟩⟩
    · simp only [fixedBy_one_eq_univ, Fintype.card_congr (Equiv.Set.univ X)]
      exact hx
  exact (fixedCountBound G X ht).not_gt (by simpa using hlt)
