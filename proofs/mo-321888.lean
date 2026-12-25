import OMAStatements.S_mo_321888

-- Problem: mo-321888
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_321888.main := by
  intro K _ b
  have step (n : ℕ) (x : K) : b (n + 1) x = -b n x + x := by
    dsimp only [b]
    rw [Finset.sum_range_succ']
    simp [pow_succ, Finset.sum_neg_distrib]
  have alt (n : ℕ) : (∀ x, b n x = x) ∨ (∀ x, b n x = 0) := by
    induction n with
    | zero => left; simp [b]
    | succ n ih =>
      rcases ih with h | h
      · right; simp [step, h]
      · left; simp [step, h]
  constructor
  · intro x
    simp [b, Finset.sum_range_succ]
  · intro n _ x
    rcases alt n with h | h <;> simp [step, h, eq_comm]
