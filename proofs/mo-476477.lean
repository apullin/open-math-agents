import OMAStatements.S_mo_476477

-- Problem: mo-476477
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_476477

private lemma affine_deriv (x u : ℝ) :
    HasDerivAt (fun t : ℝ => x + t * u) u 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const u).const_add x

variable {n : ℕ}

private lemma half_sum_deriv (x u v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, (1 / 2 : ℝ) * (x i + t * u i) * v i)
      ((1 / 2 : ℝ) * ∑ i, u i * v i) 0 := by
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  rw [← mul_assoc]
  exact ((affine_deriv (x i) (u i)).const_mul (1 / 2 : ℝ)).mul_const (v i)

private lemma radial_sum_deriv (x : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, (x i + t * (1 / 2 * x i)) ^ 2)
      (∑ i, x i ^ 2) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  convert! (affine_deriv (x i) (1 / 2 * x i)).fun_pow 2 using 1
  norm_num
  ring

private lemma phi_pos (z : (Fin n → ℝ) × (Fin n → ℝ)) (hz : z ≠ 0) :
    0 < weinPhi z := by
  have h (x : Fin n → ℝ) (i : Fin n) : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  unfold weinPhi
  by_contra! he
  apply hz
  ext i
  · change z.1 i = 0
    nlinarith [h z.1 i, h z.2 i, sq_nonneg (z.2 i)]
  · change z.2 i = 0
    nlinarith [h z.1 i, h z.2 i, sq_nonneg (z.1 i)]

private lemma strip {X : Type} (μ : Equiv.Perm X) (p : X × ℂ) :
    ∃! m : ℤ, 0 ≤ (cylAct μ m p).2.re ∧ (cylAct μ m p).2.re < 2 * Real.pi := by
  simpa only [cylAct, Complex.sub_re, Complex.ofReal_re, Set.mem_Ico, zero_add,
    zsmul_eq_mul, mul_comm (2 * Real.pi)] using
    existsUnique_sub_zsmul_mem_Ico (show 0 < 2 * Real.pi by positivity) p.2.re 0

private lemma form_deriv (z u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    deriv (fun t : ℝ => symp2n
      ((1 / 2 : ℝ) • (z.1 + t • u.1), (1 / 2 : ℝ) • (z.2 + t • u.2)) v) 0 =
      1 / 2 * symp2n u v := by
  unfold symp2n
  rw [mul_sub]
  exact ((half_sum_deriv z.1 u.1 v.2).sub (half_sum_deriv z.2 u.2 v.1)).deriv

private lemma symp_swap (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    symp2n v u = -symp2n u v := by
  simp only [symp2n, neg_sub, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_476477.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y u v
    dsimp only
    have h := ((affine_deriv y v).const_mul a).fun_sub ((affine_deriv x u).const_mul b)
    rw [(h.div_const 2).deriv]
    ring
  · intro X f₁ f₂ lam₁ lam₂ h₁ h₂ h _ x
    rw [h (f₂ x)]
  · intro n z u v
    dsimp only
    refine ⟨rfl, ?_, ?_, phi_pos z⟩
    · rw [form_deriv z u v, form_deriv z v u, symp_swap u v]
      ring
    · exact ((radial_sum_deriv z.1).add (radial_sum_deriv z.2)).div_const 2
  · intro X μ j k p
    refine ⟨?_, ?_, ?_, strip μ p⟩
    · simp [cylAct]
    · apply Prod.ext
      · simp only [cylAct, zpow_add, Equiv.Perm.mul_apply]
      · simp only [cylAct, Int.cast_add, Complex.ofReal_mul, Complex.ofReal_add]
        ring
    · intro h
      have he := congrArg (fun q : X × ℂ => q.2.re) h
      simpa [cylAct, Real.pi_ne_zero] using he

