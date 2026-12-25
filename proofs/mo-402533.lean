import OMAStatements.S_mo_402533

-- Problem: mo-402533
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_402533

private theorem blowup_bound_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x₀ : E) {r : ℝ} (hr : 0 < r) (α C : ℝ) (x y : E) :
    |blowup E u x₀ r α x - blowup E u x₀ r α y| ≤ C * ‖x - y‖ ^ α ↔
    |u (x₀ + r • x) - u (x₀ + r • y)| ≤ C * ‖(x₀ + r • x) - (x₀ + r • y)‖ ^ α := by
  have hp : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  unfold blowup
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), mul_assoc, mul_comm (‖x - y‖ ^ α)]

private theorem affine_onto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Function.Surjective (fun x : E => x₀ + r • x) := by
  intro z
  exact ⟨r⁻¹ • (z - x₀), by simp [smul_inv_smul₀ hr.ne']⟩

theorem OMA.solution : type_of% @OMA.S_mo_402533.main := by
  intro E _ _ u x₀ r α C hr
  constructor
  · intro h x y
    exact (blowup_bound_iff u x₀ hr α C x y).mpr (h _ _)
  · intro h a b
    obtain ⟨x, rfl⟩ := affine_onto x₀ hr a
    obtain ⟨y, rfl⟩ := affine_onto x₀ hr b
    exact (blowup_bound_iff u x₀ hr α C x y).mp (h x y)
