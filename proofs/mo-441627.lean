import OMAStatements.S_mo_441627

-- Problem: mo-441627
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem transport_constant {a b : ℝ} {X u : ℝ → ℝ}
    (hX : ∀ t ∈ Set.Icc a b, X t ≠ 0)
    (hu : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ u t ∧ X t * deriv u t = 0)
    (x : ℝ) (hx : x ∈ Set.Icc a b) : u x = u a := by
  refine constant_of_derivWithin_zero
    (fun t ht => (hu t ht).1.differentiableWithinAt) ?_ x hx
  intro t ht
  have ht' : t ∈ Set.Icc a b := Set.Ico_subset_Icc_self ht
  rw [DifferentiableAt.derivWithin (hu t ht').1 (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t ht')]
  exact mul_eq_zero.mp (hu t ht').2 |>.resolve_left (hX t ht')

theorem OMA.solution : type_of% @OMA.S_mo_441627.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α X u divAX Xu hd hXu
    simp [hd, hXu]
  · intro a b α X u _ _ hX _ hu ha x hx
    exact (transport_constant hX hu x hx).trans ha
  · intro α Xnu c0 M L hα hc hX hM hL
    have hn := hc.trans hX
    exact ⟨hX.trans (le_mul_of_one_le_left hn hα),
      mul_le_mul hM hL (abs_nonneg _) (zero_le_one.trans (hα.trans hM))⟩
  · dsimp only
    intro x y
    simp [mul_comm]
