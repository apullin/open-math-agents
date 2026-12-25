import OMAStatements.S_mo_165609

-- Problem: mo-165609
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165609.main) := by ...). No sorry, no axiom, no native_decide.
-- (1) rank-nullity twice: dim ker A + dim range A = dim V = dim (V / range A) + dim range A.
-- (2) Wang-sequence telescoping: split off the last term of the first sum (castSucc)
--     and the first term of the second sum (succ); the remaining sums cancel.
-- (3) M = top would contain the witness x, forcing p x = 0.
-- (4) finite computations in ZMod 2 (characteristic two).

theorem OMA.solution : type_of% @OMA.S_mo_165609.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V _ _ _ A
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range A)
    omega
  · intro n r
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (n+2) => (-1 : ℤ) ^ k.val * (if h : k.val < n + 1 then (r ⟨k.val, h⟩ : ℤ) else 0))]
    rw [Fin.sum_univ_succ (f := fun k : Fin (n+2) => (-1 : ℤ) ^ k.val * (if h : 1 ≤ k.val then (r ⟨k.val - 1, by omega⟩ : ℤ) else 0))]
    simp [pow_succ, Fin.is_le]
  · rintro Ω _ p M hM ⟨x, hx⟩ rfl
    exact hx (hM x (AddSubgroup.mem_top x))
  · refine ⟨by norm_num, by norm_num, ZMod.card 2, ?_, ?_⟩
    · simp [Fintype.card_fun, ZMod.card]
    · intro x
      funext i
      exact CharTwo.add_self_eq_zero (x i)
