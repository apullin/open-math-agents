import OMAStatements.S_mo_237046

-- Problem: mo-237046
-- Credit: @apullin

open OMA.S_mo_237046

private theorem nef_of_effective {α : Type*} (s : Finset α) (B : α → α → ℤ)
    (K : α → ℤ) (m : ℕ) (a : α → ℕ) (hm : 1 ≤ m)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ B i j)
    (hadj : ∀ i ∈ s, ∃ p : ℕ, 2 * (p : ℤ) - 2 = K i + B i i)
    (hmin : ∀ i ∈ s, ¬ (K i = -1 ∧ B i i = -1))
    (heff : ∀ j ∈ s, (m : ℤ) * K j = ∑ i ∈ s, (a i : ℤ) * B i j) :
    ∀ j ∈ s, 0 ≤ K j := by
  intro j hj
  by_contra! hneg
  have hdiag : B j j < 0 := by
    by_contra! h
    have hsum : 0 ≤ (m : ℤ) * K j := by
      rw [heff j hj]
      refine Finset.sum_nonneg fun i hi => mul_nonneg (Int.natCast_nonneg _) ?_
      by_cases hij : i = j
      · subst i
        exact h
      · exact hoff i hi j hj hij
    exact (mul_neg_of_pos_of_neg (show (0 : ℤ) < m by omega) hneg).not_ge hsum
  obtain ⟨p, hp⟩ := hadj j hj
  apply hmin j hj
  omega

private theorem step_bound (N : ℕ) (f : ℕ → ℕ)
    (h : ∀ i < N, f (i + 1) + 1 = f i) : f N + N = f 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    omega

private theorem jump_mem {k : Type*} [Field k] (t : k) (v : Fin 2 → k) :
    v ∈ LinearMap.ker (Matrix.mulVecLin (jumpMat k t)) ↔ v 0 = 0 ∧ t * v 1 = 0 := by
  simp [LinearMap.mem_ker, jumpMat, funext_iff, Fin.forall_fin_two, Matrix.mulVec_diagonal]

private theorem jump_zero (k : Type*) [Field k] :
    Module.finrank k (LinearMap.ker (Matrix.mulVecLin (jumpMat k 0))) = 1 := by
  have hker : LinearMap.ker (Matrix.mulVecLin (jumpMat k 0)) =
      Submodule.span k {(![0, 1] : Fin 2 → k)} := by
    ext v
    rw [jump_mem, Submodule.mem_span_singleton]
    simp [funext_iff, Fin.forall_fin_two, eq_comm]
  rw [hker]
  apply finrank_span_singleton
  simp [funext_iff, Fin.forall_fin_two]

private theorem jump_nonzero {k : Type*} [Field k] (t : k) (ht : t ≠ 0) :
    Module.finrank k (LinearMap.ker (Matrix.mulVecLin (jumpMat k t))) = 0 := by
  have hker : LinearMap.ker (Matrix.mulVecLin (jumpMat k t)) = ⊥ := by
    ext v
    rw [jump_mem, Submodule.mem_bot]
    simp [ht, funext_iff, Fin.forall_fin_two]
  rw [hker, finrank_bot]

theorem OMA.solution : type_of% @OMA.S_mo_237046.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α s B K m a hm hoff hadj hmin heff
    have hnef := nef_of_effective s B K m a hm hoff hadj hmin heff
    exact ⟨hnef, Finset.sum_nonneg fun j hj =>
      mul_nonneg (Int.natCast_nonneg _) (hnef j hj)⟩
  · intros
    omega
  · intro ρ N f hzero hstep
    have := step_bound N f hstep
    omega
  · intro g
    refine ⟨by omega, ⟨?_, ?_⟩, ?_⟩
    · intro hg
      refine ⟨1, le_rfl, ?_⟩
      simp [curvePlurigenus, Nat.ne_of_gt hg]
      split <;> omega
    · rintro ⟨m, _, h⟩
      by_contra! hg
      simp [curvePlurigenus, show g = 0 by omega] at h
    · intro hg m hm
      rw [curvePlurigenus, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨Nat.mul_pos (by omega) (by omega), rfl⟩
  · intro k inst
    refine ⟨jump_zero k, jump_nonzero, fun t => ?_⟩
    by_cases ht : t = 0
    · subst t
      exact le_rfl
    · rw [jump_nonzero t ht]
      exact Nat.zero_le _
