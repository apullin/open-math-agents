import OMAStatements.S_mo_413865

-- Problem: mo-413865
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_413865 Filter

private theorem energy (n : ℕ) (w : Fin n → ℝ) :
    -rDot n w w ≤ 0 ∧ (-rDot n w w = 0 ↔ ∀ i, w i = 0) := by
  have hp : ∀ i ∈ Finset.univ, 0 ≤ w i * w i := fun i _ => mul_self_nonneg _
  unfold rDot
  refine ⟨neg_nonpos.mpr (Finset.sum_nonneg hp), ?_⟩
  simp [Finset.sum_eq_zero_iff_of_nonneg hp]

-- Multiplication by the inverse exponential cancels the evolution.
private theorem complex_flow (c : ℂ) (z : ℝ → ℂ)
    (hz : ∀ t, HasDerivAt z (c * z t) t) (t : ℝ) :
    z t = z 0 * Complex.exp (c * t) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun s : ℝ => z s * Complex.exp (-c * s)) 0 x := by
    intro x
    have h := (hz x).fun_mul ((hasDerivAt_id' x).ofReal_comp.const_mul (-c)).cexp
    simp only [Complex.ofReal_one, mul_one] at h
    rw [show c * z x * Complex.exp (-c * x) +
        z x * (Complex.exp (-c * x) * -c) = 0 by ring] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  apply (div_eq_iff (Complex.exp_ne_zero _)).mp
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_mul,
    Complex.exp_neg, div_eq_mul_inv] using h

private theorem real_flow (c : ℝ) (a : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (c * a t) t) (t : ℝ) :
    a t = a 0 * Real.exp (c * t) := by
  apply Complex.ofReal_injective
  push_cast
  exact complex_flow c (fun s => a s) (fun s => by
    simpa only [Complex.ofReal_mul] using (ha s).ofReal_comp) t

theorem OMA.solution : type_of% @OMA.S_mo_413865.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n u v k
    obtain ⟨hle, heq⟩ := energy n (fun i => u i + k * v i)
    refine ⟨hle, heq, ?_⟩
    simp only [rDot, mul_add, mul_left_comm (u _) k, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  · refine ⟨fun _ => 1, fun _ => -2, 1, ?_⟩
    norm_num [rDot, Fin.sum_univ_one]
  · intro lam μ κ a0 a ha h0
    have sol : ∀ t, a t = a0 * Real.exp (-(lam + κ * μ) * t) := by
      intro t
      rw [real_flow _ a ha t, h0]
    refine ⟨sol, ?_, ?_, ?_⟩
    · intro h
      rw [funext sol]
      simpa only [mul_zero, Function.comp_def, id_eq] using
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h))).const_mul a0
    · intro h t
      simp [sol, h]
    · intro h hne
      simp only [sol, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop (neg_pos.mpr h))).const_mul_atTop (abs_pos.mpr hne)
  · intro lam κ z0 z hz h0 t
    have sol := complex_flow _ z hz t
    rw [h0] at sol
    refine ⟨sol, ?_⟩
    rw [sol, norm_mul, Complex.norm_exp]
    simp
