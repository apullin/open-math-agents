import OMAStatements.S_mo_157376

-- Problem: mo-157376
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Filter OMA.S_mo_157376

private lemma coef_recurrence (m : ℕ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) * coef m φ (n + 1) x = deriv^[m] (coef m φ n) x := by
  unfold coef
  simp only [← iteratedDeriv_eq_iterate, div_eq_mul_inv, iteratedDeriv_mul_const_field,
    Nat.mul_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [add_comm (m * n), iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  simp only [iteratedDeriv_eq_iterate]
  field_simp

private lemma factorial_bounds (m n : ℕ) (hm : 1 ≤ m) :
    n.factorial ^ m ≤ (m * n).factorial ∧
    (m * n).factorial ≤ (m ^ m) ^ n * n.factorial ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.factorial_succ, mul_pow]
    constructor
    · rw [mul_comm ((n + 1) ^ m)]
      exact (Nat.mul_le_mul ih.1 (Nat.pow_le_pow_left
        (Nat.succ_le_succ (Nat.le_mul_of_pos_left n hm)) m)).trans
          Nat.factorial_mul_pow_le_factorial
    · rw [← Nat.factorial_mul_ascFactorial]
      refine (Nat.mul_le_mul ih.2 (Nat.ascFactorial_le_pow_add _ _)).trans ?_
      rw [← Nat.mul_succ, mul_pow, pow_succ (m ^ m)]
      exact le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)

private lemma coef_upper (m : ℕ) (φ : ℝ → ℝ) (C A x : ℝ) (hm : 1 ≤ m) (hA : 0 ≤ A)
    (h : ∀ k : ℕ, |iteratedDeriv k φ x| ≤ C * A ^ k * (k.factorial : ℝ)) (n : ℕ) :
    |coef m φ n x| ≤ C * ((m : ℝ) ^ m * A ^ m) ^ n * (n.factorial : ℝ) ^ (m - 1) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hu : ((m * n).factorial : ℝ) ≤ ((m : ℝ) ^ m) ^ n * (n.factorial : ℝ) ^ m := by
    exact_mod_cast (factorial_bounds m n hm).2
  rw [coef, abs_div, abs_of_pos hf, div_le_iff₀ hf]
  refine (h (m * n)).trans ((mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ C * A ^ (m * n))).trans ?_)
  rw [mul_assoc _ ((n.factorial : ℝ) ^ (m - 1)), ← pow_succ, Nat.sub_add_cancel hm,
    pow_mul A, mul_pow]
  exact le_of_eq (by ring)

private lemma coef_pole (m n : ℕ) (x : ℝ) :
    coef m phi0 n x = ((m * n).factorial : ℝ) /
      ((n.factorial : ℝ) * (1 - x) ^ (m * n + 1)) := by
  unfold coef phi0
  rw [iteratedDeriv_comp_const_sub _ Inv.inv, iteratedDeriv_eq_iterate]
  dsimp only
  rw [iter_deriv_inv,
    smul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_mul, show (-1 - ↑(m * n) : ℤ) = -↑(m * n + 1 : ℕ) by push_cast; ring,
    zpow_neg, zpow_natCast]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma factorial_dominates (C B δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * B ^ n < (n.factorial : ℝ) ^ δ := by
  have ht := ((FloorSemiring.tendsto_pow_div_factorial_atTop (|B| ^ δ⁻¹)).rpow_const
    (Or.inr hδ.le)).const_mul |C|
  rw [Real.zero_rpow hδ.ne', mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hb : 0 ≤ |B| ^ δ⁻¹ := by positivity
  rw [Real.div_rpow (pow_nonneg hb _) hf.le, ← Real.rpow_natCast_mul hb,
    mul_comm (n : ℝ), Real.rpow_mul_natCast hb, Real.rpow_inv_rpow (abs_nonneg B) hδ.ne',
    ← mul_div_assoc, div_lt_one (Real.rpow_pos_of_pos hf δ)] at hn
  apply lt_of_le_of_lt (le_abs_self _)
  rwa [abs_mul, abs_pow]

private lemma coef_sharp (m : ℕ) (x s : ℝ) (hm : 1 ≤ m) (hx : x < 1)
    (hs : s < (m : ℝ) - 1) :
    ¬ ∃ C B : ℝ, ∀ᶠ n in atTop, |coef m phi0 n x| ≤ C * B ^ n * (n.factorial : ℝ) ^ s := by
  rintro ⟨C, B, h⟩
  have hd : 0 < 1 - x := sub_pos.mpr hx
  have hg := factorial_dominates (C * (1 - x)) (B * (1 - x) ^ m)
    ((m : ℝ) - 1 - s) (sub_pos.mpr hs)
  obtain ⟨n, hn, hlt⟩ := (h.and hg).exists
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [coef_pole] at hn
  have hle := (div_le_iff₀ (by positivity :
    0 < (n.factorial : ℝ) * (1 - x) ^ (m * n + 1))).mp ((le_abs_self _).trans hn)
  apply hlt.not_ge
  rw [Real.rpow_sub hf, div_le_iff₀ (Real.rpow_pos_of_pos hf s),
    Real.rpow_sub hf, Real.rpow_one, div_le_iff₀ hf, Real.rpow_natCast]
  calc
    _ ≤ ((m * n).factorial : ℝ) := by exact_mod_cast (factorial_bounds m n hm).1
    _ ≤ _ := hle.trans (le_of_eq (by rw [pow_succ, pow_mul, mul_pow]; ring))

private lemma coef_diverges (m : ℕ) (x t : ℝ) (hm : 2 ≤ m) (hx : x < 1) (ht : t ≠ 0) :
    ¬ Summable (fun n : ℕ => coef m phi0 n x * t ^ n) := by
  intro h
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply coef_sharp m x 0 (by omega) hx (by linarith)
  refine ⟨1, |t|⁻¹, ?_⟩
  filter_upwards [h.tendsto_atTop_zero.abs.eventually_lt_const
    (show |(0 : ℝ)| < 1 by simp)] with n hn
  rw [Real.rpow_zero, mul_one, one_mul, inv_pow, ← one_div,
    le_div_iff₀ (pow_pos (abs_pos.mpr ht) n)]
  simpa only [abs_mul, abs_pow] using hn.le

theorem OMA.solution : type_of% @OMA.S_mo_157376.main := by
  refine ⟨?_, coef_recurrence, coef_upper, ?_, coef_sharp, coef_diverges⟩
  · intro m φ x
    simp [coef]
  · exact fun m n x _ => coef_pole m n x
