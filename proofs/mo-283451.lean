import OMAStatements.S_mo_283451

-- Problem: mo-283451
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_283451 Filter MeasureTheory

private theorem flow_deriv {n : ℕ} (c x : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s => morseFlow n c x s i) (-(2 * c i * morseFlow n c x t i)) t := by
  unfold morseFlow
  convert! (((hasDerivAt_id' t).const_mul (-2 * c i)).exp.mul_const (x i)) using 1
  ring

private theorem energy_deriv {n : ℕ} (c x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => -morseF n c (morseFlow n c x s))
      (gradNormSq n c (morseFlow n c x t)) t := by
  simp only [morseF, gradNormSq, ← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert! (((flow_deriv c x t i).pow 2).const_mul (c i)).neg using 1
  norm_num
  ring

private theorem dissipation {n : ℕ} (c x : Fin n → ℝ) (t : ℝ) :
    morseF n c (morseFlow n c x t) + ∫ s in (0 : ℝ)..t,
      gradNormSq n c (morseFlow n c x s) = morseF n c x := by
  have hc : Continuous (fun s => gradNormSq n c (morseFlow n c x s)) := by
    unfold gradNormSq morseFlow
    fun_prop
  have hz : morseFlow n c x 0 = x := by ext; simp [morseFlow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => energy_deriv c x s)
    (hc.intervalIntegrable _ _), hz]
  ring

private theorem flow_limit {n : ℕ} (c x : Fin n → ℝ) (i : Fin n) :
    (0 < c i → Tendsto (fun s => morseFlow n c x s i) atTop (nhds 0)) ∧
    (c i < 0 → x i ≠ 0 → Tendsto (fun s => |morseFlow n c x s i|) atTop atTop) := by
  constructor
  · intro h
    have ht : Tendsto (fun s : ℝ => -2 * c i * s) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa [morseFlow, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp ht).mul_const (x i)
  · intro h hx
    have ht : Tendsto (fun s : ℝ => -2 * c i * s) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    simpa [morseFlow, abs_mul, Real.abs_exp, Function.comp_def] using
      (Real.tendsto_exp_atTop.comp ht).atTop_mul_const (abs_pos.mpr hx)

section

variable {n : ℕ → ℕ} (d : ∀ k, (Fin (n (k + 1)) → ℚ) →ₗ[ℚ] (Fin (n k) → ℚ))

private theorem dim_step (k : ℕ) :
    morseDimB d k + morseDimZ d (k + 1) = n (k + 1) := by
  simpa [morseDimB, morseDimZ] using (d k).finrank_range_add_finrank_ker

private theorem dim_bounds (hd : ∀ k, (d k).comp (d (k + 1)) = 0) (k : ℕ) :
    morseDimB d k ≤ morseDimZ d k ∧ morseDimZ d k - morseDimB d k ≤ n k := by
  cases k with
  | zero =>
    constructor
    · simpa [morseDimB, morseDimZ] using (LinearMap.range (d 0)).finrank_le
    · simp [morseDimZ]
  | succ k =>
    constructor
    · exact Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr (hd k))
    · have := dim_step d k
      omega

-- Retain the final boundary term so induction needs no truncation assumption.
private theorem euler_partial (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (n k : ℤ) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k *
        ((morseDimZ d k : ℤ) - (morseDimB d k : ℤ))) +
      (-1 : ℤ) ^ N * (morseDimB d N : ℤ) := by
  induction N with
  | zero => simp [morseDimZ]
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1), ih, ← dim_step d k, pow_succ]
    push_cast
    ring

end

theorem OMA.solution : type_of% @OMA.S_mo_283451.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n c x t
    refine ⟨?_, fun i => (flow_deriv c x t i).deriv, ?_, flow_limit c x⟩
    · simp [Finset.prod_ne_zero_iff]
    · intro ht
      have he := dissipation c x t
      refine ⟨he, ?_⟩
      have hi : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSq n c (morseFlow n c x s) :=
        intervalIntegral.integral_nonneg ht fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (le_add_of_nonneg_right hi).trans_eq he
  · intro N n d hd hN
    refine ⟨dim_bounds d hd, ?_⟩
    have hz : morseDimB d N = 0 := by simp [morseDimB, hN]
    simpa [hz] using euler_partial d N
  · intro a b t hb hab
    dsimp only
    have factor : (a - 3 * t) ^ 2 - (b - t) ^ 2 =
        (a - b - 2 * t) * (a + b - 4 * t) := by ring
    refine ⟨factor, ?_, ?_, ?_⟩
    · intro _ ht
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht
      have hf : 0 < a - b - 2 * t := by linarith
      rw [factor]
      exact ⟨sub_pos.mpr h₁, hf, mul_pos hf (by linarith)⟩
    · intro h
      exact ⟨by linarith, sub_self b, by linarith⟩
    · intro h
      exact ⟨by linarith, by ring, by linarith, by linarith⟩

