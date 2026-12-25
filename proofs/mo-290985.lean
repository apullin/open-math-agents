import OMAStatements.S_mo_290985

-- Problem: mo-290985
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_290985

private lemma triangular_row (q : ℂ) (n : ℕ) :
    (1 - q) * (q ^ tri n * ∑ k ∈ Finset.range (n + 1), q ^ k) =
      q ^ tri n - q ^ tri (n + 1) := by
  rw [mul_left_comm, mul_neg_geom_sum, mul_sub, mul_one, ← pow_add, tri]

theorem OMA.solution : type_of% @OMA.S_mo_290985.main := by
  intro q N
  rw [Finset.mul_sum]
  simp_rw [triangular_row]
  rw [Finset.sum_range_sub' (fun n => q ^ tri n), tri, pow_zero]
