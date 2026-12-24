import OMAStatements.S_mo_350101

-- Problem: mo-350101
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma cell_log_sq {a t b : ℝ} (ha : 1 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hb : b ≤ a ^ 2) : Real.log b ^ 2 ≤ 4 * Real.log t ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := ha0.trans_le (hat.trans htb)
  have hlog := Real.log_le_log hb0 hb
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have h : Real.log b ≤ 2 * Real.log t :=
    hlog.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hat) (by norm_num))
  have hnb := Real.log_nonneg (ha.trans (hat.trans htb))
  calc
    Real.log b ^ 2 ≤ (2 * Real.log t) ^ 2 := pow_le_pow_left₀ hnb h 2
    _ = 4 * Real.log t ^ 2 := by ring

theorem OMA.solution : type_of% @OMA.S_mo_350101.main := by
  intro I F a t b C D hI ha hat htb hb hC hEa hEb hFa hFb
  have hlog := cell_log_sq ha hat htb hb
  have hab := Real.log_le_log (zero_lt_one.trans_le ha) (hat.trans htb)
  have hleft := (pow_le_pow_left₀ (Real.log_nonneg ha) hab 2).trans hlog
  apply abs_le.mpr
  constructor
  · linarith only [hI hat, (abs_le.mp hEa).1, (abs_le.mp hFa).1,
      mul_le_mul_of_nonneg_left hleft hC]
  · linarith only [hI htb, (abs_le.mp hEb).2, (abs_le.mp hFb).2,
      mul_le_mul_of_nonneg_left hlog hC]
