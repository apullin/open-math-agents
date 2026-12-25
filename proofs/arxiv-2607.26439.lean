import OMAStatements.S_arxiv_2607_26439

-- Problem: arxiv-2607.26439
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Real Filter Topology OMA.S_arxiv_2607_26439

private lemma square_rpow_half {x : ℝ} (hx : 0 < x) (d : ℝ) :
    (x ^ 2) ^ (-d / 2) = x ^ (-d) := by
  rw [← Real.rpow_natCast_mul hx.le, show (↑(2 : ℕ) : ℝ) * (-d / 2) = -d by push_cast; ring]

private lemma mass_formula (d v t₀ ε : ℝ) (hd : 0 < d) (ht : 0 < t₀) (he : 0 < ε) :
    rootMass d v t₀ ε = v / (π * d) * (ε ^ (-d) - t₀ ^ (-d / 2)) := by
  have hp : 0 < min (ε ^ 2) t₀ := lt_min (by positivity) ht
  calc
    rootMass d v t₀ ε =
        ∫ t in (ε ^ 2)..t₀, v / (2 * π) * t ^ (-d / 2 - 1) := by
      apply intervalIntegral.integral_congr
      intro t ht'
      have h : 0 < t := hp.trans_le ht'.1
      dsimp only
      rw [← div_mul_div_comm, ← Real.rpow_sub_natCast h.ne']
      push_cast
      rw [show (2 - d) / 2 - 2 = -d / 2 - 1 by ring]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, fun h => hp.not_ge h.1⟩),
        sub_add_cancel, square_rpow_half he]
      field_simp
      <;> ring

private lemma mass_scaled (d v t₀ ε : ℝ) (hd : 0 < d) (ht : 0 < t₀) (he : 0 < ε) :
    ε ^ d * rootMass d v t₀ ε = v / (π * d) * (1 - ε ^ d * t₀ ^ (-d / 2)) := by
  rw [mass_formula d v t₀ ε hd ht he, mul_left_comm, mul_sub,
    ← Real.rpow_add he, add_neg_cancel, Real.rpow_zero]

private lemma mass_limit (d v t₀ : ℝ) (hd : 0 < d) (ht : 0 < t₀) :
    Tendsto (fun ε : ℝ => ε ^ d * rootMass d v t₀ ε) (𝓝[>] 0) (𝓝 (v / (π * d))) := by
  have h : Tendsto (fun ε : ℝ => ε ^ d) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Real.zero_rpow hd.ne'] using
      (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto
  have h' := ((h.mul_const (t₀ ^ (-d / 2))).const_sub 1).const_mul (v / (π * d))
  simp only [zero_mul, sub_zero, mul_one] at h'
  exact h'.congr' (eventually_mem_nhdsWithin.mono fun ε he =>
    (mass_scaled d v t₀ ε hd ht he).symm)

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_26439.main := by
  refine ⟨mass_formula, mass_limit, ?_, ?_⟩
  · intro v t₀ ht
    rw [show 4 / (5 * π) * v = v / (π * (5 / 4)) by field_simp <;> ring]
    exact mass_limit _ _ _ (by norm_num) ht
  · intro d v ε hd he
    rw [mass_scaled d v _ ε hd (by positivity) he, square_rpow_half (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) he.le, mul_left_comm (ε ^ d),
      ← Real.rpow_add he, add_neg_cancel, Real.rpow_zero, mul_one]
