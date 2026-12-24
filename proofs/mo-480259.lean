import OMAStatements.S_mo_480259

-- Problem: mo-480259
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_480259.main := by
  intro a ha
  refine ⟨PowerSeries.mk (fun k => a (k + 1) (Fin.last k)), ?_, ?_⟩
  · intro n i
    rw [PowerSeries.coeff_mk]
    exact ha (i.val + 1) n (Fin.last i.val) i rfl
  · intro g hg
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk]
    exact hg (k + 1) (Fin.last k)
