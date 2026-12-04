import OMAStatements.S_mo_261818

-- Problem: mo-261818
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261818.main) := by ...). No sorry, no axiom, no native_decide.

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_261818.main := by
  intro x hx
  set f : ℝ → ℝ := fun y => 1 + 1 / y
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsqrt5 : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hφ_gt_one : 1 < φ := by
    dsimp [φ]
    linarith
  have hφ_pos : 0 < φ := by linarith
  have hφ_fixed : 1 + 1 / φ = φ := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : φ ≠ 0 := ne_of_gt hφ_pos
    field_simp [hne]
    dsimp [φ]
    nlinarith [hsq]
  have hiter_pos : ∀ n : ℕ, 0 < f^[n] x := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      dsimp [f]
      positivity
  have hiter_gt_one : ∀ n : ℕ, 1 < f^[n + 1] x := by
    intro n
    rw [Function.iterate_succ_apply']
    dsimp [f]
    have hpos : 0 < f^[n] x := hiter_pos n
    have : 0 < 1 / f^[n] x := by positivity
    linarith
  have hstep : ∀ y : ℝ, 1 < y → |f y - φ| ≤ φ⁻¹ * |y - φ| := by
    intro y hy
    have hy_pos : 0 < y := by linarith
    have hsub : f y - φ = -(y - φ) / (y * φ) := by
      dsimp [f]
      have h : (1 + 1 / y) - (1 + 1 / φ) = -(y - φ) / (y * φ) := by
        field_simp [ne_of_gt hy_pos, ne_of_gt hφ_pos]
        ring
      rwa [hφ_fixed] at h
    rw [hsub, abs_div, abs_neg, abs_of_pos (mul_pos hy_pos hφ_pos)]
    have hle : φ ≤ y * φ := by nlinarith
    calc |y - φ| / (y * φ)
        ≤ |y - φ| / φ := div_le_div_of_nonneg_left (abs_nonneg _) hφ_pos hle
      _ = φ⁻¹ * |y - φ| := by rw [div_eq_inv_mul]
  have hbound : ∀ m : ℕ, |f^[m + 1] x - φ| ≤ (φ⁻¹) ^ m * |f^[1] x - φ| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      calc |f (f^[m + 1] x) - φ|
          ≤ φ⁻¹ * |f^[m + 1] x - φ| := hstep _ (hiter_gt_one m)
        _ ≤ φ⁻¹ * ((φ⁻¹) ^ m * |f^[1] x - φ|) :=
            mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr (le_of_lt hφ_pos))
        _ = (φ⁻¹) ^ (m + 1) * |f^[1] x - φ| := by
            rw [pow_succ']
            ring
  have hinv_lt_one : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ_gt_one
  have hinv_nonneg : 0 ≤ φ⁻¹ := inv_nonneg.mpr (le_of_lt hφ_pos)
  have hlim_bound : Tendsto (fun m : ℕ => (φ⁻¹) ^ m * |f^[1] x - φ|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt_one).mul_const |f^[1] x - φ|
  have hlim_abs : Tendsto (fun m : ℕ => |f^[m + 1] x - φ|) atTop (𝓝 0) :=
    squeeze_zero (fun m => abs_nonneg _) hbound hlim_bound
  have hlim_shift : Tendsto (fun m : ℕ => f^[m + 1] x) atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hlim_abs
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hlim_shift
