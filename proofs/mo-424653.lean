import OMAStatements.S_mo_424653

-- Problem: mo-424653
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_424653.main := by
  intro K _ n m hn hm ζ η s t hζ hη
  have undo (k : ℕ) (hk : 0 < k) (u x : K) (hu : u ^ k = 1) :
      u⁻¹ * (u * x) = x := by
    have hu₀ : u ≠ 0 := (pow_ne_zero_iff hk.ne').mp (by simp [hu])
    exact inv_mul_cancel_left₀ hu₀ x
  refine ⟨?_, undo n hn ζ s hζ, undo m hm η t hη⟩
  simp only [mul_pow, hζ, hη, one_mul]
