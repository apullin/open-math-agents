import OMAStatements.S_mo_353723

-- Problem: mo-353723
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_353723

private theorem sphere_deriv {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    HasDerivAt (fun s : ℝ => spherePoly (Function.update x i (x i + s))) (2 * x i) 0 := by
  have hd (j : Fin (n + 1)) (_ : j ∈ Finset.univ) :
      HasDerivAt (fun s : ℝ => Function.update x i (x i + s) j ^ 2)
        (if j = i then 2 * x i else 0) 0 := by
    by_cases hj : j = i
    · subst j
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x i)).fun_pow 2
    · simp only [Function.update_of_ne hj, if_neg hj]
      exact hasDerivAt_const _ _
  simpa [spherePoly] using (HasDerivAt.fun_sum hd).sub_const 1

private theorem circle_row {x y a : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (hx : a * (2 * x) = 0) (hy : a * (2 * y) = 0) : a = 0 := by
  by_contra ha
  simp [ha] at hx hy
  simp [hx, hy] at h

private theorem einstein_trace {n : ℕ} (Ric : Matrix (Fin n) (Fin n) ℝ) :
    (einsteinTensor Ric).trace = (1 - (n : ℝ) / 2) * Ric.trace := by
  simp [einsteinTensor, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_353723.main := by
  intro n x i p₁ p₂ p₃ p₄ t lam Ric
  have htrace (h : Ric = lam • 1) : Ric.trace = (n : ℝ) * lam := by
    simp [h, Matrix.trace_smul, Matrix.trace_one, mul_comm]
  refine ⟨?_, sphere_deriv x i, ?_, ?_, ?_, fun _ => sub_eq_zero, ?_, einstein_trace Ric, ?_⟩
  · intro hs
    by_contra! hz
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hz
    simp [spherePoly, hz] at hs
  · intro h₁ h₂ a b ha₁ ha₂ hb₁ hb₂
    exact ⟨circle_row h₁ ha₁ ha₂, circle_row h₂ hb₁ hb₂⟩
  · have ht : 0 < 1 + t ^ 2 := by positivity
    constructor
    · field_simp
      ring
    · intro h
      linarith [(div_eq_iff ht.ne').mp h]
  · intro hn h
    have hn' : (n : ℝ) ≠ 0 := by positivity
    refine ⟨htrace h, sub_eq_zero.mpr ?_⟩
    rw [htrace h, mul_div_cancel_left₀ _ hn']
    exact h
  · intro hn h
    constructor
    · intro hz
      simp [hz]
    · intro ht
      have hn' : (n : ℝ) ≠ 0 := by positivity
      rw [htrace h] at ht
      rw [h, (mul_eq_zero.mp ht).resolve_left hn', zero_smul]
  · intro hn
    constructor
    · intro hg
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have ht := einstein_trace Ric
      rw [hg, Matrix.trace_zero] at ht
      have hr : Ric.trace = 0 := (mul_eq_zero.mp ht.symm).resolve_left (by linarith)
      simpa [einsteinTensor, hr] using hg
    · rintro rfl
      simp [einsteinTensor]
