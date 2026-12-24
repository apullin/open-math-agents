import OMAStatements.S_mo_429410

-- Problem: mo-429410
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace Supplement

variable {G : Type*} [Group G] (N H : Subgroup G)

lemma card_intersection :
    Nat.card (H ⊓ N : Subgroup G) = Nat.card (N.subgroupOf H) := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (show H ⊓ N ≤ H from inf_le_left)).toEquiv, Subgroup.inf_subgroupOf_left]

lemma card_subgroupOf_eq_mul_index [Finite G] [N.Normal] {u d : ℕ}
    (hG : Nat.card G = Nat.card N * u) (hH : Nat.card H = d * u) :
    Nat.card (N.subgroupOf H) = d * (H ⊔ N).index := by
  have hi : N.index = u :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (N.card_mul_index.trans hG)
  have hrel := Subgroup.relIndex_mul_index (show N ≤ H ⊔ N from le_sup_right)
  rw [Subgroup.relIndex_sup_right, hi] at hrel
  apply Nat.eq_of_mul_eq_mul_right (show 0 < N.relIndex H from
    Nat.pos_of_ne_zero (N.subgroupOf H).index_ne_zero_of_finite)
  calc
    Nat.card (N.subgroupOf H) * N.relIndex H = Nat.card H :=
      (N.subgroupOf H).card_mul_index
    _ = d * u := hH
    _ = d * (H ⊔ N).index * N.relIndex H := by
      rw [mul_assoc, mul_comm (H ⊔ N).index, hrel]

end Supplement

theorem OMA.solution : type_of% @OMA.S_mo_429410.main := by
  intro G _ _ N H u hn hp hG hH hbound
  have hd := hbound (N.subgroupOf H) (hn.subgroupOf H) hp.comap_subtype
  have hsize := Supplement.card_subgroupOf_eq_mul_index N H hG hH
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  have hj : H ⊔ N = ⊤ := by
    by_contra h
    have := Subgroup.one_lt_index_of_ne_top h
    omega
  rw [Supplement.card_intersection N H, hsize, hj, Subgroup.index_top, mul_one]
  exact ⟨rfl, rfl⟩
