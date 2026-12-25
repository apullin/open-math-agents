import OMAStatements.S_mo_381563

-- Problem: mo-381563
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_381563.main := by
  intro R M I _ _ _ _ N P ES
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m l
    simp
  · intro c hc d hd m l
    simp only [Pi.add_apply, map_add, hc m l, hd m l]
  · intro r c hc m l
    simp only [Pi.smul_apply, map_smul, hc m l]
  · intro f hN hP c hc m l
    rw [hN, hc m l, hP]
  · intro m i j square hij hji c hc
    have path (a b : I) (h : ∀ x, N m a (P b x) = P b (N m a x)) :
        N m a (N (m * a) b (c (m * a * b))) = P b (P a (c m)) := by
      rw [hc (m * a) b, h, hc m a]
    rw [← path i j hij, square, mul_right_comm m i j, path j i hji]
