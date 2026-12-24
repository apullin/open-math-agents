import OMAStatements.S_mo_313423

-- Problem: mo-313423
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace MotivicBounds

theorem summable_of_growth (w s : ℝ) (α : ℕ → ℂ) (hs : w + 1 < s)
    (hα : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ (n : ℝ) ^ w) :
    Summable (fun n : ℕ ↦ ‖α n‖ * (n : ℝ) ^ (-s)) := by
  have h : w + -s < -1 := by linarith
  apply (Real.summable_nat_rpow.mpr h).of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_add hn']
  exact mul_le_mul_of_nonneg_right (hα n hn) (by positivity)

theorem integer_window (k : ℕ) (m : ℤ)
    (hl : ((2 * k : ℤ) + 1 : ℚ) / 2 < (m : ℚ))
    (hu : (m : ℚ) ≤ (k : ℚ) + 1) : m = (k : ℤ) + 1 := by
  push_cast at hl
  have h : (k : ℚ) < m := by linarith
  exact le_antisymm (by exact_mod_cast hu) (Int.add_one_le_of_lt (by exact_mod_cast h))

end MotivicBounds

theorem OMA.solution : type_of% @OMA.S_mo_313423.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i s
    refine ⟨sub_sub_cancel _ _, ?_⟩
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    constructor <;> intro h <;> linarith
  · intro k
    refine ⟨?_, ?_, MotivicBounds.integer_window k⟩ <;> push_cast <;> ring
  · intro i s α
    exact MotivicBounds.summable_of_growth _ s α
  · intro i k s
    ring
  · intro f g s₀ hf hg _ _
    exact meromorphicOrderAt_mul hf hg
