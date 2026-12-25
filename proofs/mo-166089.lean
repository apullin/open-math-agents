import OMAStatements.S_mo_166089

-- Problem: mo-166089
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma pole_term (z : ℂ) (n : ℕ) :
    ((-1 : ℂ) ^ n / ((n.factorial : ℂ) * ((n + 1).factorial : ℂ))) *
      iteratedDeriv n (fun w : ℂ => w⁻¹) z = z⁻¹ ^ (n + 1) / (n + 1).factorial := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv,
    show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [← mul_assoc, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow]
  simp [mul_div_mul_left _ _ hn, div_mul_eq_mul_div]

private lemma exp_tail (w : ℂ) :
    HasSum (fun n : ℕ => w ^ (n + 1) / (n + 1).factorial) (Complex.exp w - 1) := by
  rw [Complex.exp_eq_exp_ℂ]
  simpa using (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp w)

theorem OMA.solution : type_of% @OMA.S_mo_166089.main := by
  intro z _
  exact (exp_tail z⁻¹).congr_fun (pole_term z)
