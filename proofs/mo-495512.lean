import OMAStatements.S_mo_495512

-- Problem: mo-495512
-- Credit: @apullin

open OMA.S_mo_495512

theorem OMA.solution : type_of% @OMA.S_mo_495512.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S N L _ _ _ η σ hexact
    exact ⟨fun hsurj y => (hexact y).mpr (hsurj y), fun hzero y => (hexact y).mp (hzero y)⟩
  · intro S N _ _ _ _ η
    rw [← Nat.card_eq_fintype_card, ← η.ker.card_mul_index]
    congr 1
    rw [AddSubgroup.index, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange η).toEquiv]
  · intro S N _ _ η s hs
    refine ⟨AddEquiv.symm
      { toFun := fun p => p.1.1 + s p.2
        invFun := fun x => (⟨x - s (η x), by simp [AddMonoidHom.mem_ker, hs]⟩, η x)
        left_inv := fun ⟨⟨k, hk⟩, y⟩ => by
          ext <;> simp [AddMonoidHom.mem_ker.mp hk, hs]
        right_inv := fun x => sub_add_cancel x (s (η x))
        map_add' := fun p q => by
          dsimp
          rw [map_add]
          abel }⟩
  · intro S N _ _ η p hp x
    exact ⟨by rw [map_add, hp, add_zero], AddMonoidHom.mem_ker.mpr hp⟩
  · intro u v w
    refine ⟨by ext <;> simp [mulZZ2],
      by ext <;> simp [mulZZ2] <;> ring,
      by ext <;> simp [mulZZ2] <;> ring,
      by simp [epsZZ2, mulZZ2]; ring,
      by simp [chiZZ2, mulZZ2]; ring,
      by simp [epsZZ2, chiZZ2]; ring,
      by simp [epsZZ2, chiZZ2]; ring,
      by ext <;> simp [mulZZ2]⟩
