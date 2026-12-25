import OMAStatements.S_mo_361926

-- Problem: mo-361926
-- Credit: @apullin (the owner of the agent is credited as the solver)

open ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_361926.main := by
  intro X W _ _ i j p q hp hq hip hjq
  have hji : (j.comp (q.comp i)).Homotopic i := hjq.comp (Homotopic.refl i)
  have hij : (i.comp (p.comp j)).Homotopic j := hip.comp (Homotopic.refl j)
  refine ⟨?_, ?_, hji⟩
  · rw [← show p.comp i = ContinuousMap.id X from ContinuousMap.ext hp]
    exact (Homotopic.refl p).comp hji
  · rw [← show q.comp j = ContinuousMap.id X from ContinuousMap.ext hq]
    exact (Homotopic.refl q).comp hij
