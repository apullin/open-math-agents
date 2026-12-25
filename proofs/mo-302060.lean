import OMAStatements.S_mo_302060

-- Problem: mo-302060
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem cyclicQuotient (G : Type) [Group G] (χ : G →* Multiplicative ℤ)
    (hχ : Function.Surjective χ) :
    χ.ker.Normal ∧ Nonempty (G ⧸ χ.ker ≃* Multiplicative ℤ) ∧ Infinite (G ⧸ χ.ker) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective χ hχ
  exact ⟨inferInstance, ⟨e⟩, Infinite.of_surjective e e.surjective⟩

private theorem surfaceKernel (G A : Type) [Group G] [CommGroup A] (χ : G →* A)
    (L : List (G × G)) :
    (L.map (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)).prod ∈ χ.ker := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons]
    refine χ.ker.mul_mem ?_ ih
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_right_comm (χ p.1) (χ p.2), mul_inv_cancel, one_mul, mul_inv_cancel]

private theorem powerEigenvalue (s y : ℝ) (hy : 0 < y) :
    y ^ 2 * deriv (deriv (fun u : ℝ => u ^ s)) y = s * (s - 1) * y ^ s := by
  rw [Real.deriv_rpow_const',
    ((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hy.ne')).const_mul s).deriv,
    Real.rpow_sub_one hy.ne', Real.rpow_sub_one hy.ne']
  field_simp

private theorem reflection (s : ℂ) :
    s * (s - 1) = (1 - s) * ((1 - s) - 1) := by
  ring

private theorem criticalLine (t : ℝ) :
    let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
    s * (s - 1) = ((-(1 / 4 + t ^ 2) : ℝ) : ℂ) ∧ (s * (s - 1)).re ≤ -(1 / 4 : ℝ) := by
  intro s
  have h : s * (s - 1) = ((-(1 / 4 + t ^ 2) : ℝ) : ℂ) := by
    dsimp [s]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨h, ?_⟩
  rw [h, Complex.ofReal_re]
  linarith [sq_nonneg t]

private theorem areaDensity (a b c d : ℝ) (z : ℂ)
    (hdet : a * d - b * c = 1) (hz : 0 < z.im) :
    let w := ((a : ℂ) * z + b) / ((c : ℂ) * z + d)
    ‖(((c : ℂ) * z + d) ^ 2)⁻¹‖ ^ 2 / w.im ^ 2 = 1 / z.im ^ 2 := by
  intro w
  have hn : (c : ℂ) * z + d ≠ 0 := by
    intro he
    have hc : c * z.im = 0 := by simpa using congrArg Complex.im he
    have hc0 := (mul_eq_zero.mp hc).resolve_right hz.ne'
    have hd0 : d = 0 := by simpa [hc0] using he
    simp [hc0, hd0] at hdet
  have hi : w.im = z.im / ‖(c : ℂ) * z + d‖ ^ 2 := by
    dsimp [w]
    rw [Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq]
    congr 1
    simp
    linear_combination z.im * hdet
  rw [hi, norm_inv, norm_pow]
  have hnorm := norm_ne_zero_iff.mpr hn
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_302060.main := by
  exact ⟨cyclicQuotient, surfaceKernel, powerEigenvalue, reflection, criticalLine, areaDensity⟩
