import OMAStatements.S_mo_316460

-- Problem: mo-316460
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316460.main) := by ...). No sorry, no axiom, no native_decide.

-- All four pillars are elementary abelian-group facts (Kummer-sequence bookkeeping from
-- https://mathoverflow.net/q/316460, comment 3): (1) first isomorphism theorem plus
-- Nat.card H = Nat.card K * index K; (2) pi descends to an onto map P/(pm)P -> k, which is
-- infinite; (3) H = range g = g(nP) = 0; (4) Bezout u*p + v*m = 1 makes m invertible.
theorem OMA.solution : type_of% @OMA.S_mo_316460.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P H B _ _ _ n g h hg hh
    have hker : g.ker = (n • AddMonoidHom.id P).range := by
      ext x
      simp [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, hg]
    have hK : h.ker = g.range := by
      ext z
      simp [AddMonoidHom.mem_ker, hh]
    have e : (P ⧸ (n • AddMonoidHom.id P).range) ≃+ g.range :=
      (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
        (QuotientAddGroup.quotientKerEquivRange g)
    constructor
    · rintro ⟨hP, hB⟩
      have h1 : Finite g.range := Finite.of_equiv _ e.toEquiv
      have h2 : Finite (H ⧸ h.ker) :=
        Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange h).symm.toEquiv
      have h3 : Finite h.ker := by rw [hK]; exact h1
      apply Nat.finite_of_card_ne_zero
      rw [← AddSubgroup.card_mul_index h.ker]
      exact mul_ne_zero Nat.card_pos.ne' AddSubgroup.index_ne_zero_of_finite
    · intro hinf
      have : Infinite g.range := Infinite.of_injective e e.injective
      exact Infinite.of_injective (Subtype.val : g.range → H) Subtype.val_injective
  · intro k P _ p m _ _ _ ι π _ hπ
    have hz : ∀ x ∈ ((p * m) • AddMonoidHom.id P).range, π x = 0 := by
      rintro x ⟨y, rfl⟩
      simp [nsmul_eq_mul, CharP.cast_eq_zero]
    let φ := QuotientAddGroup.lift _ π hz
    have hs : Function.Surjective φ := by
      intro t
      exact ⟨QuotientAddGroup.mk (ι t), hπ t⟩
    exact Infinite.of_surjective φ hs
  · intro P H B _ _ _ n g h hdiv hh hgn hB
    refine ⟨fun a b => ?_⟩
    have hz : ∀ z : H, z = 0 := by
      intro z
      obtain ⟨x, rfl⟩ := (hh z).mp (Subsingleton.elim _ _)
      obtain ⟨y, rfl⟩ := hdiv x
      exact hgn y
    rw [hz a, hz b]
  · intro G _ p m hpm hp
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hpm
    have key : ∀ x : G, x = u • (p • x) + v • (m • x) := by
      intro x
      have h0 : ((u * p + v * m : ℤ)) • x = x := by rw [huv, one_smul]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul] at h0
      exact h0.symm
    constructor
    · intro x y hxy
      have h1 : p • (x - y) = 0 := hp _
      have h2 : m • (x - y) = 0 := by
        simp only at hxy
        rw [smul_sub, hxy, sub_self]
      have h3 := key (x - y)
      rw [h1, h2, smul_zero, smul_zero, add_zero] at h3
      exact sub_eq_zero.mp h3
    · intro x
      refine ⟨v • x, ?_⟩
      have h3 := key x
      rw [hp x, smul_zero, zero_add] at h3
      show m • (v • x) = x
      rw [smul_comm]
      exact h3.symm
