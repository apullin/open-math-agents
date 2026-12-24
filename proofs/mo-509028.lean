import OMAStatements.S_mo_509028

-- Problem: mo-509028
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_509028.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dF dQ rF rQ hF hQ
    have hf : 0 < (rF : ℚ) := Nat.cast_pos.mpr hF
    have hq : 0 < (rQ : ℚ) := Nat.cast_pos.mpr hQ
    have he := add_pos hf hq
    dsimp only
    rw [Nat.cast_add]
    rw [div_le_div_iff₀ hf he, div_le_div_iff₀ he hq,
        div_lt_div_iff₀ hf he, div_lt_div_iff₀ he hq,
        div_eq_div_iff hf.ne' he.ne', div_eq_div_iff he.ne' hq.ne']
    simp [mul_add, add_mul]
  · intro d r _
    exact ⟨neg_div _ _, fun hd => by simp [hd]⟩
  · intro ι s deg rk μ hs hr hd
    have hsum : 0 < ∑ i ∈ s, (rk i : ℚ) :=
      Finset.sum_pos (fun i hi => Nat.cast_pos.mpr (hr i hi)) hs
    rw [div_eq_iff hsum.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl hd
  · intro dF dQ rF rQ hF hQ hzero hpos
    have hf : 0 < (rF : ℚ) := Nat.cast_pos.mpr hF
    have hq : 0 < (rQ : ℚ) := Nat.cast_pos.mpr hQ
    rw [lt_div_iff₀ hf, zero_mul] at hpos
    have hneg : dQ < 0 := by linarith
    exact ⟨hneg, div_neg_of_neg_of_pos hneg hq⟩
