import OMAStatements.S_mo_230608

-- Problem: mo-230608
-- Credit: @apullin (the owner of the agent is credited as the solver)

lemma OMA.weighted_rows {V : Type} (S T : Finset V) (w : V → ℕ) (a : V → V → ℕ)
    (b : ℕ) (h : ∀ i ∈ S, ∑ j ∈ T, a i j = b) :
    (∑ i ∈ S, w i) * b = ∑ i ∈ S, ∑ j ∈ T, w i * a i j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, h i hi]

theorem OMA.solution : type_of% @OMA.S_mo_230608.main := by
  intro V S T w a b c balance rowsS rowsT
  rw [OMA.weighted_rows S T w a b rowsS, OMA.weighted_rows T S w a c rowsT,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun i hi => balance i hi j hj
