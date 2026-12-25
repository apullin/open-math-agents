import OMAStatements.S_mo_218085

-- Problem: mo-218085
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem trace_bound (a q : ℝ)
    (h : ∀ x : ℝ, x ^ 2 - a * x + q = 0 → x ^ 2 = q) :
    a ^ 2 ≤ 4 * q := by
  by_contra! hbad
  let d := Real.sqrt (a ^ 2 - 4 * q)
  have hd : d ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
  have hp := h ((a + d) / 2) (by linarith only [hd])
  have hm := h ((a - d) / 2) (by linarith only [hd])
  linarith

private theorem root_norm (a q : ℝ) (ha : a ^ 2 ≤ 4 * q) (z : ℂ)
    (hz : z ^ 2 - (a : ℂ) * z + (q : ℂ) = 0) : Complex.normSq z = q := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [pow_two] at hr hi
  rw [Complex.normSq_apply]
  have h : (2 * z.re - a) * z.im = 0 := by linarith
  rcases mul_eq_zero.mp h with hx | hy
  · rw [← show 2 * z.re = a from sub_eq_zero.mp hx] at hr
    linarith
  · rw [hy] at hr ⊢
    have hx : 2 * z.re - a = 0 := by
      nlinarith [sq_nonneg (2 * z.re - a)]
    rw [← sub_eq_zero.mp hx] at hr
    linarith

private theorem trace_count (n : ℕ) :
    {a : ℤ | a ^ 2 ≤ (n : ℤ)}.ncard = 2 * Nat.sqrt n + 1 := by
  have he : {a : ℤ | a ^ 2 ≤ (n : ℤ)} = Set.Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ) := by
    ext a
    rw [Set.mem_setOf_eq, Set.mem_Icc, ← abs_le, ← Int.natCast_natAbs,
      Int.ofNat_le, Nat.le_sqrt', ← Int.natAbs_pow_two a]
    exact_mod_cast Iff.rfl
  rw [he, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_218085.main := by
  constructor
  · intro q a _
    constructor
    · intro h
      suffices (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) by exact_mod_cast this
      apply trace_bound
      intro x hx
      have hz : (x : ℂ) ^ 2 - (a : ℂ) * x + (q : ℂ) = 0 := by
        exact_mod_cast congrArg Complex.ofReal hx
      simpa only [Complex.normSq_ofReal, pow_two] using h x hz
    · intro ha
      have hb : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast ha
      simpa only [Complex.ofReal_intCast, Complex.ofReal_natCast] using root_norm a q hb
  · intro q
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using trace_count (4 * q)
