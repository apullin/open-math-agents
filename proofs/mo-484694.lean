import OMAStatements.S_mo_484694

-- Problem: mo-484694
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_484694

private lemma norm_step_iterate {K : Type} [NormedField K] (σ : K →+* K)
    (hσ : ∀ y, ‖σ y‖ = ‖y‖) (a x : K) (n : ℕ) :
    ‖(step σ a)^[n] x‖ = ‖a‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, norm_mul, hσ, ih, pow_succ', mul_assoc]

private lemma ratio_eq_one {r d c C : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h : ∀ n : ℕ, c ≤ r ^ n * d ∧ r ^ n * d ≤ C) : r = 1 := by
  rcases lt_trichotomy r 1 with hr | hr | hr
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hc hd) hr
    exact ((h n).1.not_gt ((lt_div_iff₀ hd).mp hn)).elim
  · exact hr
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / d) hr
    exact ((h n).2.not_gt ((div_lt_iff₀ hd).mp hn)).elim

theorem OMA.solution : type_of% @OMA.S_mo_484694.main := by
  intro K _ σ a hσ
  constructor
  · intro b hb
    rw [norm_div, step, norm_mul, hσ, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hb)]
  constructor
  · intro ha
    refine ⟨1, one_ne_zero, 1, 1, zero_lt_one, fun n => ?_⟩
    simp [norm_step_iterate σ hσ, ha]
  · rintro ⟨x, hx, c, C, hc, h⟩
    apply ratio_eq_one (C := C) (norm_pos_iff.mpr hx) hc
    simpa only [norm_step_iterate σ hσ] using h
