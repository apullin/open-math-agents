import OMAStatements.S_mo_437442

-- Problem: mo-437442
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma term_lower_bound (p : Nat.Primes) :
    (Real.log 2 / Real.exp 1) * (1 / (p : ℝ)) ≤
      -Real.log (1 - 1 / Real.sqrt (Real.exp 1 * (p : ℝ))) * Real.log (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hu2 : (2 : ℝ) ≤ Real.exp 1 * (p : ℝ) := by nlinarith
  have hs1 : (1 : ℝ) < Real.sqrt (Real.exp 1 * (p : ℝ)) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hsu : Real.sqrt (Real.exp 1 * (p : ℝ)) ≤ Real.exp 1 * (p : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  set x : ℝ := 1 / Real.sqrt (Real.exp 1 * (p : ℝ))
  have hx_lt_one : x < 1 := div_lt_one (by linarith) |>.mpr hs1
  have hxu : 1 / (Real.exp 1 * (p : ℝ)) ≤ x :=
    one_div_le_one_div_of_le (by linarith) hsu
  have hlog1 : x ≤ -Real.log (1 - x) := by
    have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hx_lt_one)
    linarith
  have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log zero_lt_two hp2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmul :
      (1 / (Real.exp 1 * (p : ℝ))) * Real.log 2 ≤ (-Real.log (1 - x)) * Real.log (p : ℝ) := by
    refine mul_le_mul (hxu.trans hlog1) hlogp hlog2_pos.le ?_
    have : 0 ≤ 1 / (Real.exp 1 * (p : ℝ)) := by positivity
    linarith
  calc (Real.log 2 / Real.exp 1) * (1 / (p : ℝ))
      = (1 / (Real.exp 1 * (p : ℝ))) * Real.log 2 := by ring
    _ ≤ -Real.log (1 - x) * Real.log (p : ℝ) := hmul

theorem OMA.solution : type_of% @OMA.S_mo_437442.main := by
  intro h
  have hc_pos : 0 < Real.log 2 / Real.exp 1 :=
    div_pos (Real.log_pos one_lt_two) (Real.exp_pos 1)
  have h1 : Summable (fun p : Nat.Primes => (Real.log 2 / Real.exp 1) * (1 / (p : ℝ))) :=
    h.of_nonneg_of_le (fun p => by
      have : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
      positivity) term_lower_bound
  have h2 : Summable (fun p : Nat.Primes => (1 / (p : ℝ))) :=
    (summable_mul_left_iff hc_pos.ne').mp h1
  exact Nat.Primes.not_summable_one_div h2
