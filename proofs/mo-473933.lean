import OMAStatements.S_mo_473933

-- Problem: mo-473933
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Filter Topology OMA.S_mo_473933


theorem OMA.solution : type_of% @OMA.S_mo_473933.main := by
  intro H w q a b c k s W C J
  have h : ∀ n, W n - C n = J n := by
    intro n
    unfold W C J
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold second third
    ring
  refine ⟨h, fun u hu => ?_⟩
  rw [funext h]
  refine ⟨hu, fun v => ⟨fun hw => ?_, fun hc => ?_⟩⟩
  · simpa only [← h, sub_sub_cancel, add_sub_cancel_left] using hw.sub hu
  · simpa only [← h, sub_add_cancel] using hu.add hc
