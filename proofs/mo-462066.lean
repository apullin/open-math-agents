import OMAStatements.S_mo_462066

-- Problem: mo-462066
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem latticeImage (a b c d : ℤ) (h : a * d - b * c = -1) (z : ℂ)
    (hd : (c : ℂ) * star z + d ≠ 0) :
    (fun w : ℂ => ((c : ℂ) * star z + d)⁻¹ * star w) ''
        (Submodule.span ℤ ({1, z} : Set ℂ) : Set ℂ) =
      (Submodule.span ℤ ({1, ((a : ℂ) * star z + b) / (c * star z + d)} : Set ℂ) : Set ℂ) := by
  have hc : (a : ℂ) * d - b * c = -1 := by exact_mod_cast h
  ext w
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_span_pair, zsmul_eq_mul, mul_one]
  -- In the new basis, the inverse change of coordinates is integral since det = -1.
  constructor
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    refine ⟨-a * x + b * y, c * x - d * y, ?_⟩
    simp only [star_add, star_mul, star_intCast]
    push_cast
    field_simp
    linear_combination -((x : ℂ) + y * star z) * hc
  · rintro ⟨x, y, rfl⟩
    refine ⟨_, ⟨d * x + b * y, c * x + a * y, rfl⟩, ?_⟩
    simp only [star_add, star_mul, star_intCast]
    push_cast
    field_simp
    ring

private theorem height (a b c d : ℤ) (h : a * d - b * c = -1) (z : ℂ) (hz : 0 < z.im) :
    let D := (c : ℂ) * star z + d
    let w := ((a : ℂ) * star z + b) / D
    D ≠ 0 ∧ 0 < w.im ∧ w.im = z.im / Complex.normSq D := by
  let N := (a : ℂ) * star z + b
  intro D w
  -- The numerator of the imaginary part is positive even before dividing.
  have hm : N.im * D.re - N.re * D.im = z.im := by
    have hr : (a : ℝ) * d - b * c = -1 := by exact_mod_cast h
    simp [N, D, Complex.star_def, Complex.mul_re, Complex.mul_im]
    linear_combination -z.im * hr
  have hd : D ≠ 0 := by
    intro he
    rw [he] at hm
    exact hz.ne (by simpa using hm)
  have hw : w.im = z.im / Complex.normSq D := by
    change (N / D).im = _
    rw [Complex.div_im, ← sub_div, hm]
  exact ⟨hd, by rw [hw]; exact div_pos hz (Complex.normSq_pos.mpr hd), hw⟩

theorem OMA.solution : type_of% @OMA.S_mo_462066.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    constructor
    · simpa [Complex.star_def] using τ.im_pos
    · simpa using latticeImage (-1) 0 0 1 (by decide) τ (by simp)
  · intro ε h τ
    rw [Matrix.det_fin_two] at h
    obtain ⟨hd, hp, he⟩ := height _ _ _ _ h τ τ.im_pos
    exact ⟨hd, hp, he, latticeImage _ _ _ _ h τ hd⟩
  · rintro _ rfl
    simp [Matrix.det_fin_two]
