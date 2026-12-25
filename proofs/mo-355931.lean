import OMAStatements.S_mo_355931

-- Problem: mo-355931
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MeasureTheory

private lemma weighted_dilation (p lam : ℝ) (g : ℝ → ℝ) (h : 0 < lam) :
    (∫ x : ℝ, |x| ^ p * g (x / lam)) =
      lam ^ (p + 1) * ∫ x : ℝ, |x| ^ p * g x := by
  have scale (x : ℝ) : lam ^ p * |x / lam| ^ p = |x| ^ p := by
    rw [← Real.mul_rpow h.le (abs_nonneg _), abs_div, abs_of_pos h,
      mul_div_cancel₀ _ h.ne']
  calc
    _ = lam ^ p * ∫ x : ℝ, |x / lam| ^ p * g (x / lam) := by
      rw [← integral_const_mul]
      simp_rw [← mul_assoc, scale]
    _ = _ := by
      rw [Measure.integral_comp_div (fun x : ℝ => |x| ^ p * g x) lam,
        abs_of_pos h, smul_eq_mul, ← mul_assoc, Real.rpow_add_one h.ne']

private lemma critical_exponent (s lam : ℝ) (h : 0 < lam) (hne : lam ≠ 1) :
    lam ^ (2 * s + 1) = 1 ↔ s = -1 / 2 := by
  have inj := Real.rpow_right_inj (y := 2 * s + 1) (z := 0) h hne
  rw [Real.rpow_zero] at inj
  rw [inj]
  constructor <;> intro h' <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_355931.main := by
  exact ⟨fun s => weighted_dilation (2 * s), critical_exponent⟩
