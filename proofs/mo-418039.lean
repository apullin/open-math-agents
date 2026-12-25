import OMAStatements.S_mo_418039

-- Problem: mo-418039
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_418039

private theorem pois_ratio {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) :
    pois b n = Real.exp (a - b) * (b / a) ^ n * pois a n := by
  have he : Real.exp (-b) = Real.exp (a - b) * Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold pois
  rw [he, div_pow]
  field_simp

private theorem pois_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    Real.sqrt (pois a n * pois b n) =
      Real.exp ((-a + -b) / 2) * ((Real.sqrt a * Real.sqrt b) ^ n / n.factorial) := by
  unfold pois
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  have h : ((Real.sqrt a * Real.sqrt b) ^ n) ^ 2 = (a * b) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [mul_pow, div_pow, h, Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le, Real.exp_add, mul_pow]
  ring

private theorem pois_affinity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasSum (fun n : ℕ => Real.sqrt (pois a n * pois b n))
      (Real.exp (-(Real.sqrt a - Real.sqrt b) ^ 2 / 2)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (Real.sqrt a * Real.sqrt b)
  rw [← Real.exp_eq_exp_ℝ] at hs
  have he : -(Real.sqrt a - Real.sqrt b) ^ 2 / 2 =
      (-a + -b) / 2 + Real.sqrt a * Real.sqrt b := by
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  rw [he, Real.exp_add]
  exact (hs.mul_left _).congr_fun (pois_term ha hb)

theorem OMA.solution : type_of% @OMA.S_mo_418039.main := by
  intro a b ha hb
  have hs := pois_affinity ha.le hb.le
  refine ⟨pois_ratio ha b, hs, ?_⟩
  rw [hs.tsum_eq, Real.exp_eq_one_iff]
  simp [div_eq_zero_iff, sub_eq_zero, Real.sqrt_inj ha.le hb.le]
