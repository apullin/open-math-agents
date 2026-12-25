import OMAStatements.S_mo_393722

-- Problem: mo-393722
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_393722.main := by
  intro X Y _ _ m v d w
  have energy : (∑ x, v x * w x) = ∑ y, (d y)^2 := by
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sq]
    change _ = (∑ x, m x y * v x) * d y
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨energy, ?_, ?_⟩
  · intro hw
    have h : ∑ y, (d y)^2 = 0 := by rw [← energy]; simp [hw]
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (d y))).mp h
    simpa using hs
  · intro hd x
    simp [w, hd]
