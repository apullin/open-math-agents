import OMAStatements.S_mo_278970

-- Problem: mo-278970
-- Credit: @apullin (the owner of the agent is credited as the solver)

-- The exponent of 3 in a nonzero sum of two squares must be even.
private theorem noScaledSquares (D : ℕ) (hD : D ≠ 0) :
    ¬ ∃ x y : ℕ, 3 * D ^ 2 = x ^ 2 + y ^ 2 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm : 3 ∈ (3 * D ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_right _ _, by positivity⟩
  have he := Nat.eq_sq_add_sq_iff.mp h 3 hm rfl
  rw [padicValNat.mul (by decide) (by positivity), padicValNat_self, padicValNat.pow] at he
  obtain ⟨k, hk⟩ := he
  omega

private theorem noRationalPoint : ¬ ∃ x y : ℚ, x ^ 2 + y ^ 2 = 3 := by
  rintro ⟨x, y, h⟩
  apply noScaledSquares (x.den * y.den) (mul_ne_zero x.den_ne_zero y.den_ne_zero)
  refine ⟨x.num.natAbs * y.den, y.num.natAbs * x.den, ?_⟩
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_natAbs,
    Int.cast_abs, mul_pow, sq_abs]
  rw [← x.mul_den_eq_num, ← y.mul_den_eq_num, ← h]
  ring

-- Intersect the line of slope t through (-√3, 0) with the circle again.
private noncomputable def conicPoint (t : ℚ) : ℝ × ℝ :=
  ((2 / (1 + (t : ℝ) ^ 2) - 1) * Real.sqrt 3,
   (2 * (t : ℝ) / (1 + (t : ℝ) ^ 2)) * Real.sqrt 3)

private theorem conicPoint_mem (t : ℚ) :
    (conicPoint t).1 ^ 2 + (conicPoint t).2 ^ 2 = 3 ∧
    ∃ a b c d : ℚ, (conicPoint t).1 = a + b * Real.sqrt 3 ∧
      (conicPoint t).2 = c + d * Real.sqrt 3 := by
  dsimp only [conicPoint]
  constructor
  · rw [mul_pow, mul_pow (_ / _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp
    ring
  · refine ⟨0, 2 / (1 + t ^ 2) - 1, 0, 2 * t / (1 + t ^ 2), ?_⟩
    simp

private theorem conicPoint_injective : Function.Injective conicPoint := by
  let slope (p : ℝ × ℝ) := p.2 / (Real.sqrt 3 + p.1)
  have hs (t : ℚ) : slope (conicPoint t) = (t : ℝ) := by
    dsimp only [slope, conicPoint]
    rw [sub_mul, one_mul, add_sub_cancel]
    field_simp
  intro s t h
  apply Rat.cast_injective (α := ℝ)
  rw [← hs s, ← hs t, h]

theorem OMA.solution : type_of% @OMA.S_mo_278970.main := by
  refine ⟨noRationalPoint, (Set.infinite_range_of_injective conicPoint_injective).mono ?_⟩
  rintro _ ⟨t, rfl⟩
  exact conicPoint_mem t
