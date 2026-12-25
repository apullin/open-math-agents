import OMAStatements.S_mo_124515

-- Problem: mo-124515
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_124515.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r lam w m hl hw i
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ hl, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (m i))).trans
      (Finset.single_le_sum (f := fun j => w j * (m j) ^ 2)
        (fun j _ => mul_nonneg (hl.le.trans (hw j)) (sq_nonneg _)) (Finset.mem_univ i))
  · intro a b c α d ha hb hc hα hd
    -- The extra unit in C absorbs the constant term after taking logs.
    let t := d * b * Real.log a - Real.log c
    refine ⟨d * α * b + 1, max 2 (Real.exp t), by positivity,
      lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    intro h B hh hB hupper
    have ht := (le_max_right _ _).trans hh
    have hp := (Real.exp_pos t).trans_le ht
    have hlarge : d * b * Real.log a - Real.log c ≤ Real.log h := Real.le_log_iff_exp_le hp |>.2 ht
    have hlog := Real.log_le_log (zero_lt_one.trans_le hB) hupper
    rw [Real.log_mul ha.ne' (by positivity), Real.log_rpow hp] at hlog
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hp, Real.log_mul hc.ne' (by positivity),
      Real.log_rpow (Real.exp_pos _), Real.log_exp]
    linarith only [hlarge, mul_le_mul_of_nonneg_left hlog (mul_pos hd hb).le]
  · intro b κ C hb hk _hC
    have hg := (tendsto_rpow_atTop (sub_pos.mpr hk)).comp Real.tendsto_log_atTop
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hg.eventually (Filter.eventually_gt_atTop (C / b)))
    refine ⟨max 2 M, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    intro h hh
    have hh1 : 1 < h := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hh)
    have hl := Real.log_pos hh1
    have hpow : C / b < Real.log h ^ (κ - 1) := hM h ((le_max_right _ _).trans hh)
    rw [Real.rpow_sub_one hl.ne', div_lt_div_iff₀ hb hl] at hpow
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hh1), Real.exp_lt_exp]
    linarith only [hpow]
  · intro d r z δ hδ hr
    rw [norm_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin d => δ)
      (g := fun i => ‖z - r i‖) (fun _ _ => hδ) (fun i _ => hr i)
