import OMAStatements.S_mo_410253

-- Problem: mo-410253
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_410253

section

universe u v

variable (k : Type u) [Field k] (G : Type u) [Group G] [Fintype G]
    (V : Type v) [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V]

lemma reynolds_mem (v : V) : reynolds k G V v ∈ invSub k G V := by
  intro g
  change g • ((Fintype.card G : k)⁻¹ • ∑ h : G, h • v) =
    (Fintype.card G : k)⁻¹ • ∑ h : G, h • v
  rw [smul_comm g, Finset.smul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => (mul_smul g h v).symm

lemma reynolds_isProj (h : (Fintype.card G : k) ≠ 0) :
    LinearMap.IsProj (invSub k G V) (reynolds k G V) := by
  refine ⟨reynolds_mem k G V, ?_⟩
  intro v hv
  change ∀ g : G, g • v = v at hv
  change (Fintype.card G : k)⁻¹ • (∑ g : G, g • v) = v
  simp only [hv, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ h]

end

theorem OMA.solution : type_of% @OMA.S_mo_410253.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ G _ _ V _ _ _ _ h
    have P := reynolds_isProj k G V h
    exact ⟨P.map_mem, P.map_id, P.isIdempotentElem.eq,
      ⟨(Submodule.prodEquivOfIsCompl _ _ P.isCompl).symm⟩⟩
  · intro k _ G _ _ V W _ _ _ _ _ _ _ _ f h hf hsurj w hw
    obtain ⟨v, rfl⟩ := hsurj w
    refine ⟨reynolds k G V v, reynolds_mem k G V v, ?_⟩
    have hmap : f (reynolds k G V v) = reynolds k G W (f v) := by
      simp [reynolds, map_sum, hf]
    exact hmap.trans ((reynolds_isProj k G W h).map_id _ hw)
  · have vanishes : ∀ p : ZMod 2 × ZMod 2,
        (∀ g, swapF2 g p = p) → sumF2 p = 0 := by
      intro p hp
      have heq : p.2 = p.1 := congrArg Prod.fst (hp (Multiplicative.ofAdd 1))
      rw [sumF2, heq]
      exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
    refine ⟨?_, ?_, vanishes, ?_⟩
    · intro g p
      unfold swapF2
      split <;> simp [sumF2, add_comm]
    · exact fun x => ⟨(x, 0), add_zero x⟩
    · rintro ⟨p, hp, hs⟩
      exact zero_ne_one ((vanishes p hp).symm.trans hs)
