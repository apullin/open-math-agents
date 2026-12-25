import OMAStatements.S_mo_74156

-- Problem: mo-74156
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_74156

private theorem euler_iterate (n k : ℕ) (u : ℕ → ℚ) :
    eulerOp^[n] u k = (k : ℚ) ^ n * u k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (k : ℚ) * eulerOp^[n] u k = _
    rw [ih, pow_succ', mul_assoc]

private theorem coeff_shift (n k : ℕ) :
    ((k : ℚ) + 1) ^ n * iFuncCoeff n (k + 1) = iFuncCoeff n k := by
  simp only [iFuncCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_pow]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]

private theorem pullback (m : ℕ) (f : ℝ → ℝ) (f' t : ℝ)
    (hf : HasDerivAt f f' (t ^ m)) :
    t * deriv (fun s : ℝ => f (s ^ m)) t = (m : ℝ) * (t ^ m * f') := by
  have hd : HasDerivAt (fun s : ℝ => f (s ^ m)) (f' * (m * t ^ (m - 1))) t :=
    hf.comp t (hasDerivAt_pow m t)
  rw [hd.deriv]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_74156.main := by
  intro n k m a b c u f f' t
  refine ⟨euler_iterate n k u, ?_, ?_, pullback m f f' t, ?_, ?_⟩
  · rw [euler_iterate, Nat.cast_add_one]
    exact coeff_shift n k
  · intro hn
    rw [euler_iterate, Nat.cast_zero, zero_pow (Nat.ne_of_gt hn), zero_mul]
  · intro h
    unfold hyp2F1Op
    linear_combination h k
  · linear_combination coeff_shift 2 k
