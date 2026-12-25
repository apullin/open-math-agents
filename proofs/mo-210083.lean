import OMAStatements.S_mo_210083

-- Problem: mo-210083
-- Credit: @apullin (the owner of the agent is credited as the solver)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scaled_mem_ball (p x : E) (k R : ℝ) (hk : 0 < k) :
    k • (x - p) + p ∈ Metric.ball p (k * R) ↔ x ∈ Metric.ball p R := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm,
    add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hk.le, mul_lt_mul_iff_right₀ hk]

private theorem scaled_displacement (p x : E) (k : ℝ) :
    ‖k • (x - p) + p - x‖ = |k - 1| * ‖x - p‖ := by
  have h : k • (x - p) + p - x = (k - 1) • (x - p) := by
    rw [sub_smul, one_smul]
    abel
  rw [h, norm_smul, Real.norm_eq_abs]

theorem OMA.solution : type_of% @OMA.S_mo_210083.main := by
  intro E _ _ p R ε hR hε
  let k := (R + ε) / R
  have hk : 0 < k := div_pos (add_pos hR hε) hR
  let φ := fun x : E => k • (x - p) + p
  let ψ := fun y : E => k⁻¹ • (y - p) + p
  have hinv (y : E) : φ (ψ y) = y := by
    simp [φ, ψ, smul_inv_smul₀ hk.ne']
  refine ⟨φ, ψ, ?_, ?_, ?_, hinv, ?_, ?_, ?_⟩
  · unfold φ
    fun_prop
  · unfold ψ
    fun_prop
  · intro x
    simp [φ, ψ, inv_smul_smul₀ hk.ne']
  · have hmem (x : E) : φ x ∈ Metric.ball p (R + ε) ↔ x ∈ Metric.ball p R := by
      have hscale : k * R = R + ε := div_mul_cancel₀ _ hR.ne'
      rw [← hscale]
      exact scaled_mem_ball p x k R hk
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
    · intro hy
      exact ⟨ψ y, (hmem (ψ y)).mp (by rwa [hinv]), hinv y⟩
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hdiff : k - 1 = ε / R := by
      simp [k, add_div, hR.ne']
    unfold φ
    rw [scaled_displacement, hdiff, abs_of_pos (div_pos hε hR)]
    exact (mul_lt_mul_of_pos_left hx (div_pos hε hR)).trans_eq (div_mul_cancel₀ _ hR.ne')
  · intro x
    exact (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).const_smul k).add_const p
