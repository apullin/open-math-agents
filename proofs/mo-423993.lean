import OMAStatements.S_mo_423993

-- Problem: mo-423993
-- Credit: @apullin (the owner of the agent is credited as the solver)

open InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hd : Real.log R - Real.log r ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.log_lt_log hr hR))
  refine ⟨?_, ?_, ?_⟩
  · intro z hz _
    have hlog : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
      (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm (norm_pos_iff.mp (hr.trans hz))
    exact (harmonicAt_const a).add
      ((hlog.sub (harmonicAt_const (Real.log r))).const_smul
        (c := (b - a) / (Real.log R - Real.log r)))
  · intro z hz
    simp only [OMA.S_mo_423993.solution, hz, sub_self, mul_zero, add_zero]
  · intro z hz
    rw [OMA.S_mo_423993.solution, hz, div_mul_cancel₀ _ hd, add_comm a, sub_add_cancel]
