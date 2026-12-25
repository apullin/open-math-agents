import OMAStatements.S_mo_431728

-- Problem: mo-431728
-- Credit: @apullin

open OMA.S_mo_431728 Filter Set
open scoped Topology

lemma puncture_nonconvex (n : ℕ) (hn : 1 ≤ n) :
    ¬ Convex ℝ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 \ {0}) := by
  let p := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 / 2 : ℂ)
  have hp : ‖p‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_single, norm_div, norm_one]
    norm_num
  have hne : p ≠ 0 := norm_pos_iff.mp (by rw [hp]; norm_num)
  have hb : p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hp]
    norm_num
  have hneg : -p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa [Metric.mem_ball] using hb
  intro h
  have hm := h (show p ∈ _ \ {(0 : EuclideanSpace ℂ (Fin n))} from ⟨hb, hne⟩)
    ⟨hneg, neg_ne_zero.mpr hne⟩ (a := (1 / 2 : ℝ)) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using hm

lemma log_ratio_integral (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..r, 2 / (1 - t ^ 2) = Real.log ((1 + r) / (1 - r)) := by
  have hpos (x : ℝ) (hx : x ∈ uIcc 0 r) : 0 < 1 + x ∧ 0 < 1 - x ∧ 0 < 1 - x ^ 2 := by
    rw [uIcc_of_le hr] at hx
    have ha : 0 < 1 + x := by linarith [hx.1]
    have hb : 0 < 1 - x := by linarith [hx.2]
    exact ⟨ha, hb, by nlinarith [mul_pos ha hb]⟩
  have hc : ContinuousOn (fun x : ℝ => 2 / (1 - x ^ 2)) (uIcc 0 r) :=
    continuousOn_const.div (by fun_prop) fun x hx => (hpos x hx).2.2.ne'
  have hd (x : ℝ) (hx : x ∈ uIcc 0 r) :
      HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
    obtain ⟨ha, hb, hc'⟩ := hpos x hx
    have h := (((hasDerivAt_id' x).const_add 1).fun_div
      ((hasDerivAt_id' x).const_sub 1) hb.ne').log (div_pos ha hb).ne'
    convert h using 1
    field_simp
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable (μ := MeasureTheory.volume))

lemma log_ratio_limit :
    Tendsto (fun r : ℝ => Real.log ((1 + r) / (1 - r))) (𝓝[<] 1) atTop := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hd : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    · exact Eventually.mono self_mem_nhdsWithin fun r hr => sub_pos.mpr hr
  simp only [div_eq_mul_inv]
  exact Real.tendsto_log_atTop.comp
    ((tendsto_const_nhds.add hid).pos_mul_atTop (by norm_num : (0 : ℝ) < 1 + 1)
      (tendsto_inv_nhdsGT_zero.comp hd))

-- In the rotating frame the imaginary component of velocity equals the radius.
lemma spiral_velocity (t : ℝ) (ht : 0 ≤ t) :
    deriv puncSpiral t =
      (↑(1 / (t + 2) ^ 2 : ℝ) + ↑(1 - 1 / (t + 2) : ℝ) * Complex.I) *
        Complex.exp (↑t * Complex.I) := by
  have hr : HasDerivAt (fun y : ℝ => 1 - 1 / (y + 2)) (1 / (t + 2) ^ 2) t := by
    simpa [neg_div] using (((hasDerivAt_const t (1 : ℝ)).fun_div
      ((hasDerivAt_id' t).add_const 2) (by dsimp; positivity)).const_sub 1)
  have he := ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
  refine (hr.ofReal_comp.mul he).deriv.trans ?_
  simp only [Complex.ofReal_one, one_mul]
  ring

lemma spiral_bounds (t : ℝ) (ht : 0 ≤ t) :
    1 / 2 ≤ ‖puncSpiral t‖ ∧ ‖puncSpiral t‖ < 1 ∧ 1 / 2 ≤ ‖deriv puncSpiral t‖ := by
  have h : 1 / 2 ≤ 1 - 1 / (t + 2) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ t + 2 by linarith)]
  have hn : ‖puncSpiral t‖ = 1 - 1 / (t + 2) := by
    rw [puncSpiral, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [hn, spiral_velocity t ht, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨h, sub_lt_self _ (by positivity), h.trans ?_⟩
  simpa only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im,
    Complex.ofReal_re] using Complex.im_le_norm
    (↑(1 / (t + 2) ^ 2 : ℝ) + ↑(1 - 1 / (t + 2) : ℝ) * Complex.I)

lemma spiral_length (T : ℝ) (hT : 0 ≤ T) :
    T / 2 ≤ ∫ t in (0 : ℝ)..T, ‖deriv puncSpiral t‖ := by
  have hc : ContinuousOn (deriv puncSpiral) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    have hn : ∀ t ∈ Icc (0 : ℝ) T, t + 2 ≠ 0 := fun t ht => by linarith [ht.1]
    refine ContinuousOn.congr (f := fun t : ℝ =>
      (↑(1 / (t + 2) ^ 2 : ℝ) + ↑(1 - 1 / (t + 2) : ℝ) * Complex.I) *
        Complex.exp (↑t * Complex.I)) ?_ (fun t ht => spiral_velocity t ht.1)
    fun_prop (disch := intros; simp_all)
  calc
    T / 2 = ∫ _ in (0 : ℝ)..T, (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hT intervalIntegrable_const
      hc.norm.intervalIntegrable fun t ht => (spiral_bounds t ht.1).2.2

theorem OMA.solution : type_of% @OMA.S_mo_431728.main := by
  exact ⟨fun _ => convex_ball _ _, puncture_nonconvex, log_ratio_integral,
    log_ratio_limit, spiral_bounds, spiral_length⟩
