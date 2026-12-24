import OMAStatements.S_arxiv_1810_03220

-- Problem: arxiv-1810.03220
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_arxiv_1810_03220
open scoped Matrix

private theorem relator_kernel {V K : Type} [AddCommGroup K]
    {Bl Exc : V → V → V} {codim : V → V → ℕ} {Db : V → K}
    (h : ∀ X Y, 2 ≤ codim X Y →
      Db (Bl X Y) = (codim X Y - 1) • Db Y + Db X ∧ Db (Exc X Y) = codim X Y • Db Y) :
    bittnerSub Bl Exc codim ≤ (FreeAbelianGroup.lift Db).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨X, Y, hc, rfl⟩
  obtain ⟨hb, he⟩ := h X Y hc
  have hs : (codim X Y - 1) • Db Y + Db Y = codim X Y • Db Y := by
    rw [← succ_nsmul, Nat.sub_add_cancel (show 1 ≤ codim X Y by omega)]
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub,
    FreeAbelianGroup.lift_apply_of, hb, he, ← hs]
  abel

private theorem singleton_sum (R I : Type) [CommRing R] [Fintype I] [DecidableEq I]
    (L : R) (d : Finset I → R) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset I => J.Nonempty),
      (1 - L) ^ (J.card - 1) * d J) - ∑ i : I, d {i} ∈ Ideal.span ({L - 1} : Set R) := by
  let q := Ideal.Quotient.mk (Ideal.span ({L - 1} : Set R))
  have hL : q L = q 1 := Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.Quotient.eq.mp
  rw [map_sum, map_sum]
  let s := Finset.univ.image (fun i : I => ({i} : Finset I))
  have hs : s ⊆ Finset.univ.filter (fun J : Finset I => J.Nonempty) := by
    intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    simp
  rw [← Finset.sum_subset hs]
  · unfold s
    rw [Finset.sum_image (by intro i _ j _ hij; simpa using hij)]
    simp
  · intro J hJ hn
    have hp := Finset.card_pos.mpr (Finset.mem_filter.mp hJ).2
    have hne : J.card ≠ 1 := by
      intro h
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    change q _ = 0
    rw [map_mul, map_pow, map_sub, hL, sub_self, zero_pow (by omega), zero_mul]

open Matrix

section

variable {R : Type} [CommRing R] {n : ℕ}
  (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)

private theorem dual_formula :
    sympDual M = (-sympJ R n) * Mᵀ * sympJ R n := by
  conv_rhs => rw [← fromBlocks_toBlocks M, fromBlocks_transpose]
  simp [sympDual, sympJ, fromBlocks_neg, fromBlocks_multiply]

private theorem form_cancel (R : Type) [CommRing R] (n : ℕ) :
    sympJ R n * (-sympJ R n) = 1 := by
  simp [sympJ, fromBlocks_neg, fromBlocks_multiply, fromBlocks_one]

private theorem dual_involutive : sympDual (sympDual M) = M := by
  simp [sympDual, fromBlocks_toBlocks]

private theorem cancel_form (R : Type) [CommRing R] (n : ℕ) :
    (-sympJ R n) * sympJ R n = 1 := by
  rw [neg_mul, ← mul_neg, form_cancel]

private theorem dual_mul : sympDual (M * N) = sympDual N * sympDual M := by
  rw [dual_formula, dual_formula, dual_formula, transpose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (sympJ R n) (-sympJ R n), form_cancel, one_mul]

private theorem dual_criterion :
    sympDual M * M = 1 ↔ Mᵀ * sympJ R n * M = sympJ R n := by
  rw [dual_formula, mul_assoc (-sympJ R n), mul_assoc (-sympJ R n)]
  constructor
  · intro h
    have e := congrArg (sympJ R n * ·) h
    rwa [← mul_assoc, form_cancel, one_mul, mul_one] at e
  · intro h
    rw [h, cancel_form]

end

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03220.main := by
  unfold MainClaim
  refine ⟨?_, singleton_sum, ?_⟩
  · intro V K _ pt P1 Bl Exc PB codim Db _ hbl hp B mkV L mkQ
    let f := QuotientAddGroup.lift B (FreeAbelianGroup.lift Db) (relator_kernel hbl)
    have hf (X : V) : f (mkV X) = Db X := FreeAbelianGroup.lift_apply_of Db X
    have hL : AddSubgroup.zmultiples L ≤ f.ker := by
      rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
      unfold L
      rw [map_sub, map_nsmul, hf, hf, hp, sub_self]
    let μ := QuotientAddGroup.lift _ f hL
    have hμ (X : V) : μ (mkQ (mkV X)) = Db X := hf X
    refine ⟨⟨μ, hμ, ?_⟩, ?_, ?_⟩
    · intro ν hν
      apply QuotientAddGroup.addMonoidHom_ext
      apply QuotientAddGroup.addMonoidHom_ext
      exact FreeAbelianGroup.lift_ext _ _ fun X => (hν X).trans (hμ X).symm
    · intro hgen
      refine ⟨μ, AddMonoidHom.range_eq_top.mp ?_, hμ⟩
      apply top_unique
      rw [← hgen, AddSubgroup.closure_le]
      rintro _ ⟨X, rfl⟩
      exact ⟨mkQ (mkV X), hμ X⟩
    · intro A C _ _ Lk φ ψ hφ ρ
      have hz : AddSubgroup.zmultiples L ≤ ρ.ker := by
        rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
        change ψ (QuotientAddGroup.mk (φ L)) = 0
        rw [(QuotientAddGroup.eq_zero_iff _).mpr hφ, map_zero]
      have congrMod (a b : FreeAbelianGroup V ⧸ B)
          (h : a - b ∈ AddSubgroup.zmultiples L) : ρ a = ρ b := by
        exact sub_eq_zero.mp ((map_sub ρ a b).symm.trans (AddMonoidHom.mem_ker.mp (hz h)))
      have blow (X Y : V) (hc : 2 ≤ codim X Y) :
          ρ (mkV (Bl X Y)) = ρ (mkV X) - ρ (mkV Y) + ρ (mkV (Exc X Y)) := by
        have he : mkV X - mkV Y = mkV (Bl X Y) - mkV (Exc X Y) := by
          unfold mkV
          rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
          exact QuotientAddGroup.eq_iff_sub_mem.mpr
            (AddSubgroup.subset_closure ⟨X, Y, hc, rfl⟩)
        rw [← map_sub, he, map_sub, sub_add_cancel]
      refine ⟨blow, ?_, ?_⟩
      · intro X r h
        rw [congrMod _ _ h, map_nsmul]
      · intro X Y X' Y' l hc hc' _ _ hb hy he he'
        have h := congrArg ρ hb
        rw [blow X Y hc, blow X' Y' hc', congrMod _ _ he, congrMod _ _ he', hy] at h
        exact sub_left_inj.mp (add_right_cancel h)
  · intro R _ n M N
    have h1 : sympDual (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1 := by
      rw [dual_formula, transpose_one, mul_one, cancel_form]
    refine ⟨h1, dual_mul M N, dual_involutive M, dual_formula M, dual_criterion M,
      by simp [IsSymp, h1], ?_, ?_⟩
    · intro hM hN
      rw [IsSymp, dual_mul]
      constructor
      · rw [mul_assoc, ← mul_assoc (sympDual M), hM.1, one_mul, hN.1]
      · rw [mul_assoc, ← mul_assoc N, hN.2, one_mul, hM.2]
    · intro h
      rw [IsSymp, dual_involutive]
      exact ⟨h.2, h.1⟩
