import OMAStatements.S_mo_484191

-- Problem: mo-484191
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_484191

private theorem classify (f : (ℂ × ℂ) →ₗ[ℂ] ℂ) (hf : Mult f) :
    (∀ x, f x = 0) ∨ (∀ x, f x = x.1) ∨ (∀ x, f x = x.2) := by
  -- Multiplication by a coordinate idempotent extracts one scalar.
  have coord (e x : ℂ × ℂ) (z : ℂ) (he : f e ≠ 0) (hx : x * e = z • e) :
      f x = z := by
    apply mul_right_cancel₀ he
    rw [← hf, hx, map_smul, smul_eq_mul]
  by_cases h₁ : f (1, 0) = 0
  · by_cases h₂ : f (0, 1) = 0
    · left
      intro x
      have h : f 1 = 0 := by
        rw [show (1 : ℂ × ℂ) = (1, 0) + (0, 1) from by ext <;> simp,
          map_add, h₁, h₂, zero_add]
      simpa [h] using hf x 1
    · exact Or.inr (Or.inr fun x => coord _ x x.2 h₂ (by ext <;> simp))
  · exact Or.inr (Or.inl fun x => coord _ x x.1 h₁ (by ext <;> simp))

theorem OMA.solution : type_of% @OMA.S_mo_484191.main := by
  refine ⟨classify, ?_⟩
  rintro ⟨s, t, r, p, q, hr, hp, hq, rs, rt, ps, pt, qs, qt⟩
  have R := classify r hr
  have P := classify p hp
  have Q := classify q hq
  have h : (1 : ℂ) ≠ 0 := one_ne_zero
  -- On s 1 and t 1 we need three distinct nonzero rows, but only two projections.
  specialize rs 1
  specialize rt 1
  specialize ps 1
  specialize pt 1
  specialize qs 1
  specialize qt 1
  grind only
