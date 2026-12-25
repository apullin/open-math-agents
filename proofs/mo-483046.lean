import OMAStatements.S_mo_483046

-- Problem: mo-483046
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_483046.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro t p
    by_contra! h
    rcases h with ⟨hy, hx, ht⟩
    have ht0 : t = 0 := neg_eq_zero.mp ht
    have hp := p.property
    simp [hx, hy, ht0] at hp
  · intro t ht
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x₁, y₁, z₁⟩, h₁⟩ ⟨⟨x₂, y₂, z₂⟩, h₂⟩ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hz : z₁ = z₂ := by
        apply mul_left_cancel₀ ht
        linear_combination h₂ - h₁
      subst hz
      rfl
    · rintro ⟨x, y⟩
      refine ⟨⟨(x, y, t⁻¹ * (x * y - 1)), ?_⟩, rfl⟩
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
      ring
  · refine ⟨{
      toFun := fun p =>
        (⟨p.val.1, fun hx => by
          have hp := p.property
          simp [hx] at hp⟩, p.val.2.2)
      invFun := fun q =>
        ⟨(q.1.val, q.1.val⁻¹, q.2), by
          dsimp only
          rw [mul_inv_cancel₀ q.1.property, zero_mul, add_zero]⟩
      left_inv := fun ⟨⟨x, y, z⟩, hp⟩ => by
        have hp' : x * y = 1 := by simpa using hp
        have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hp'
        have hy : y = x⁻¹ := by
          apply mul_left_cancel₀ hx
          rw [hp', mul_inv_cancel₀ hx]
        subst hy
        rfl
      right_inv := fun ⟨⟨x, hx⟩, z⟩ => rfl
    }⟩
