import OMAStatements.S_mo_107970

-- Problem: mo-107970
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_107970 Filter Topology

private lemma sqrt_deriv (c u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun x => Real.sqrt (x ^ 2 + c ^ 2))
      (u / Real.sqrt (u ^ 2 + c ^ 2)) u := by
  have h := (((hasDerivAt_id' u).pow 2).add_const (c ^ 2)).sqrt (by dsimp; positivity)
  convert! h using 1
  norm_num [Pi.pow_apply]
  ring

private lemma potential_deriv (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    HasDerivAt (ehPot c) (Real.sqrt (u ^ 2 + c ^ 2) / u) u := by
  have hs := sqrt_deriv c u hu
  have hlog := ((hasDerivAt_id' u).div (hs.add_const c)
    (by dsimp; positivity)).log (by dsimp; positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ u ^ 2 + c ^ 2 by positivity)
  have hp : 0 < Real.sqrt (u ^ 2 + c ^ 2) := by positivity
  convert! hs.add (hlog.const_mul c) using 1
  simp only [Pi.div_apply]
  field_simp
  linear_combination Real.sqrt (u ^ 2 + c ^ 2) * hsq

private lemma potential_second (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    deriv (deriv (ehPot c)) u = -(c ^ 2) / (u ^ 2 * Real.sqrt (u ^ 2 + c ^ 2)) := by
  have heq : deriv (ehPot c) =ᶠ[𝓝 u] fun x => Real.sqrt (x ^ 2 + c ^ 2) / x := by
    filter_upwards [lt_mem_nhds hu] with x hx
    exact (potential_deriv c x hc hx).deriv
  have hd := (sqrt_deriv c u hu).div (hasDerivAt_id' u) hu.ne'
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  have hp : 0 < Real.sqrt (u ^ 2 + c ^ 2) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

private lemma calabi_deriv (n : ℕ) (c u : ℝ) (hn : 2 ≤ n) (hc : 0 ≤ c) (hu : 0 < u) :
    deriv (fun v => v * calabiPsi n c v) u =
      u ^ (n - 1) * (u ^ n + c ^ n) ^ ((1 : ℝ) / n - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd := (((hasDerivAt_id' u).pow n).add_const (c ^ n)).rpow_const
    (p := (1 : ℝ) / n) (Or.inl (by simp only [Pi.pow_apply]; positivity))
  have heq : (fun v => v * calabiPsi n c v) =ᶠ[𝓝 u]
      (fun v => (v ^ n + c ^ n) ^ ((1 : ℝ) / n)) := by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact mul_div_cancel₀ _ hv.ne'
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  simp only [Pi.pow_apply]
  field_simp

private lemma calabi_det (n : ℕ) (c u : ℝ) (hn : 2 ≤ n) (hc : 0 ≤ c) (hu : 0 < u) :
    calabiPsi n c u ^ (n - 1) * deriv (fun v => v * calabiPsi n c v) u = 1 := by
  have hp : 0 < u ^ n + c ^ n := by positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [calabi_deriv n c u hn hc hu]
  unfold calabiPsi
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity),
    ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, Nat.cast_sub (by omega),
    Nat.cast_one]
  have hexp : (1 : ℝ) / n * (n - 1 : ℝ) + (1 / n - 1) = 0 := by
    field_simp
    ring
  rw [hexp, Real.rpow_zero]

private lemma metric_ode (a r : ℝ) (hr : 0 < r) :
    r * deriv (ehF a) r + 4 * ehF a r = 4 := by
  have hd := (((hasDerivAt_const r a).div (hasDerivAt_id' r) hr.ne').pow 4).const_sub 1
  unfold ehF
  rw [show deriv (fun x => 1 - (a / x) ^ 4) r = _ from hd.deriv]
  norm_num [Pi.div_apply]
  field_simp
  ring

private lemma metric_limit (a : ℝ) : Tendsto (ehF a) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => a / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold ehF
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h.pow 4)

theorem OMA.solution : type_of% @OMA.S_mo_107970.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c u hc hu
    have hp : 0 < Real.sqrt (u ^ 2 + c ^ 2) := by positivity
    have hd := (potential_deriv c u hc hu).deriv
    have hr : deriv (ehPot c) u + u * deriv (deriv (ehPot c)) u =
        u / Real.sqrt (u ^ 2 + c ^ 2) := by
      rw [hd, potential_second c u hc hu]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hdet : deriv (ehPot c) u * (deriv (ehPot c) u + u * deriv (deriv (ehPot c)) u) = 1 := by
      rw [hr, hd]
      field_simp
    refine ⟨hd, ?_, potential_second c u hc hu, hr, ?_, hdet, ?_, ?_⟩
    · rw [hd]
      positivity
    · rw [hr]
      positivity
    · rw [hdet, Real.log_one]
    · simp [ehPot, Real.sqrt_sq hu.le]
  · intro n c u hn hc hu
    have hd := calabi_deriv n c u hn hc hu
    have hdet := calabi_det n c u hn hc hu
    refine ⟨?_, hd, ?_, hdet, ?_⟩
    · unfold calabiPsi
      positivity
    · rw [hd]
      positivity
    · rw [hdet, Real.log_one]
  · intro a r ha
    refine ⟨?_, ?_, metric_limit a⟩
    · simp [ehF, ha.ne']
    · intro har
      have hr := ha.trans har
      have hq := div_pos ha hr
      exact ⟨sub_pos.mpr (pow_lt_one₀ hq.le ((div_lt_one hr).mpr har) (by decide)),
        sub_lt_self _ (pow_pos hq 4), metric_ode a r hr⟩

