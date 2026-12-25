import OMAStatements.S_mo_288117

-- Problem: mo-288117
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace SurfaceCovers

variable {G : Type} [Group G]

lemma exists_cover (H : Subgroup G)
    (hf : ∃ f : H →* Multiplicative ℤ, Function.Surjective f) (m : ℕ) :
    ∃ K : Subgroup G, K ≤ H ∧ K.relIndex H = m := by
  obtain ⟨f, hsurj⟩ := hf
  let L := (AddSubgroup.zmultiples (m : ℤ)).toSubgroup.comap f
  refine ⟨L.map H.subtype, Subgroup.map_subtype_le L, ?_⟩
  change ((L.map H.subtype).comap H.subtype).index = m
  rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  unfold L
  rw [Subgroup.index_comap_of_surjective _ hsurj, AddSubgroup.index_toSubgroup,
    Int.index_zmultiples, Int.natAbs_natCast]

lemma cover_commensurable {K H : Subgroup G} (h : K ≤ H) (hi : K.relIndex H ≠ 0) :
    K.Commensurable H :=
  ⟨hi, (Subgroup.relIndex_eq_one.mpr h).trans_ne one_ne_zero⟩

end SurfaceCovers

open SurfaceCovers

theorem OMA.solution : type_of% @OMA.S_mo_288117.main := by
  intro G _ H1 H2 g1 g2 hg1 hg2 hf1 hf2 hsep k hk
  have h1 : 0 < g1 - 1 := by omega
  have h2 : 0 < g2 - 1 := by omega
  obtain ⟨K1, le1, i1⟩ := exists_cover H1 hf1 (k * (g2 - 1))
  obtain ⟨K2, le2, i2⟩ := exists_cover H2 hf2 (k * (g1 - 1))
  refine ⟨K1, K2, le1, le2, i1, i2, ?_, ?_, ?_, ?_⟩
  · rw [i1, Nat.mul_right_comm]
  · rw [i2]
  · exact Nat.add_le_add_right ((Nat.le_mul_of_pos_right k h1).trans
      (Nat.le_mul_of_pos_right _ h2)) 1
  · intro γ heq
    have c1 := cover_commensurable le1 (i1.trans_ne (Nat.mul_pos hk h2).ne')
    have c2 := cover_commensurable le2 (i2.trans_ne (Nat.mul_pos hk h1).ne')
    rw [← heq] at c1
    exact hsep γ (c1.symm.trans (c2.conj (ConjAct.toConjAct γ)))
