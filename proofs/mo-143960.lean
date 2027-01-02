import OMAStatements.S_mo_143960

-- Problem: mo-143960
-- Credit: @apullin (the owner of the agent is credited as the solver)

lemma trace_deriv_zero {f g : ℝ → ℝ} {u w : ℝ}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g w 0)
    (h : ∀ t, f t + g t = 0) : u + w = 0 := by
  apply (hf.add hg).unique
  rw [show f + g = 0 from funext h]
  exact hasDerivAt_zero _

lemma quadratic_partials (x y : ℝ) :
    HasDerivAt (fun t => (x + t) ^ 2 - y ^ 2) (2 * x) 0 ∧
    HasDerivAt (fun t => x ^ 2 - (y + t) ^ 2) (-2 * y) 0 ∧
    HasDerivAt (fun t => -2 * (x + t) * y) (-2 * y) 0 ∧
    HasDerivAt (fun t => -2 * x * (y + t)) (-2 * x) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x + t) 1 0 := (hasDerivAt_id' _).const_add x
  have hy : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id' _).const_add y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (hx.pow 2).sub_const (y ^ 2)
  · simpa using (hy.pow 2).const_sub (x ^ 2)
  · simpa using (hx.const_mul (-2)).mul_const y
  · simpa using hy.const_mul (-2 * x)

theorem OMA.solution : type_of% @OMA.S_mo_143960.main := by
  intro Txx Txy Tyx Tyy x y ux uy vx vy wx wy a b ax ay bx by_
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ huy _ _ _ hwy _ htrace h₁ h₂
    have ht := trace_deriv_zero huy hwy (fun t => htrace (x, y + t))
    have hx : ux = -vy := eq_neg_of_add_eq_zero_left h₁
    have hy : uy = vx := by linarith only [ht, h₂]
    refine ⟨hx, hy, ?_, ?_⟩
    · apply Complex.ext <;> simp [hx, hy]
    · apply Complex.ext
      · simp only [OMA.S_mo_143960.Tzz]
        linarith only [htrace (x, y)]
      · rfl
  · intro hsym htrace h₁ h₂ ha hb
    rw [← hsym, ha, hb]
    linear_combination by_ * htrace + a * h₁ + b * h₂
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := quadratic_partials x y
    exact ⟨h₁, h₂, h₃, h₄, by ring, by ring, by ring⟩
  · norm_num
