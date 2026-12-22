import OMAStatements.S_mo_407410

-- Problem: mo-407410
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_407410.main := by
  intro v K hK hd hv
  have hb : BddAbove ((norm ∘ v) '' (Metric.ball 0 1 \ {0})) := by
    rw [Set.image_comp]
    exact (hK.image continuous_norm).bddAbove.mono (Set.image_mono hv.image_subset)
  refine ⟨_, Complex.differentiableOn_update_limUnder_of_bddAbove
    (Metric.ball_mem_nhds _ zero_lt_one) hd hb, ?_⟩
  intro z hz
  exact Function.update_of_ne (show z ≠ 0 from hz.2) _ _
