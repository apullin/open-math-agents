import OMAStatements.S_mo_283210

-- Problem: mo-283210
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_283210.main := by
  constructor
  · intro V _ ι C hC x ρ hx
    obtain ⟨U, hU, hfin⟩ := hC ρ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hx.eventually hU)
    refine ⟨hfin.toFinset, N, ?_⟩
    intro n hn i hi
    exact hfin.mem_toFinset.mpr ⟨x n, hi, hN n hn⟩
  · refine ⟨fun n => {1 / ((n : ℝ) + 1)}, ?_, fun n => 1 / ((n : ℝ) + 1),
      tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => rfl⟩
    intro i j hij
    simp [one_div, hij]
