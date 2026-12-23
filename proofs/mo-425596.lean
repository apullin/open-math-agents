import OMAStatements.S_mo_425596

-- Problem: mo-425596
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Real Complex Matrix

namespace ShiftTheta

variable {n : ℕ}

-- The compact lower bound also applies when the unit sphere is empty.
lemma lower_bound {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ,
      c * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * B i j * x j := by
  let Q (x : EuclideanSpace ℝ (Fin n)) := ∑ i, ∑ j, x i * B i j * x j
  have hc : Continuous Q := by unfold Q; fun_prop
  have hp : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < Q x := by
    intro x hx
    have hx' : x.ofLp ≠ 0 := by
      intro h
      have hz : x = 0 := by ext i; exact congrFun h i
      simp [hz] at hx
    rw [show Q x = x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) by
      rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]]
    simpa using hB.dotProduct_mulVec_pos hx'
  obtain ⟨c, hpos, hmin⟩ := (isCompact_sphere _ _).exists_forall_le' hc.continuousOn hp
  refine ⟨c, hpos, fun v ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hv : ∑ i, v i ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, x]
  rw [hv]
  change c * ‖x‖ ^ 2 ≤ Q x
  by_cases hx : x = 0
  · simp [hx, Q]
  have h := hmin (‖x‖⁻¹ • x) (by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hx)
  have hs (a : ℝ) : Q (a • x) = a ^ 2 * Q x := by
    simp only [Q, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs, inv_pow, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ (by positivity)).mp h

lemma product_sum (f : Fin n → ℤ → ℝ) (hf : ∀ i, Summable (f i))
    (hpos : ∀ i k, 0 ≤ f i k) :
    Summable (fun v : Fin n → ℤ ↦ ∏ i, f i (v i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) ↦ ℤ)).summable_iff.mp
    have ht := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (fun i ↦ hpos i.succ)
    refine ((hf 0).mul_of_nonneg ht (hpos 0)
      (fun v ↦ Finset.prod_nonneg fun i _ ↦ hpos _ _)).congr ?_
    intro p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

-- Expanding the square absorbs the shift into the Jacobi parameter and a constant.
lemma one_sum (a : ℝ) (ha : 0 < a) (m b : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-π * a * ((k : ℝ) + m) ^ 2 -
      2 * π * ((k : ℝ) + m) * b)) := by
  let z : ℂ := ↑(a * m + b) * I
  let t : ℂ := ↑a * I
  have ht : 0 < t.im := by simpa [t] using ha
  have h := ((summable_jacobiTheta₂_term_iff z t).mpr ht).norm
  refine (h.mul_left (Real.exp (-π * a * m ^ 2 - 2 * π * m * b))).congr ?_
  intro k
  simp only [norm_jacobiTheta₂_term, ← Real.exp_add]
  simp [t, z]
  ring

lemma term_bound (x : Fin n → ℝ) (z : Fin n → ℂ) (τ : UpperHalfPlane)
    (q c : ℝ) (hq : c * ∑ i, x i ^ 2 ≤ q) :
    ‖Complex.exp (π * I * (τ : ℂ) * (q : ℂ) +
      2 * π * I * ∑ i, (x i : ℂ) * z i)‖ ≤
    ∏ i, Real.exp (-π * (τ.im * c) * x i ^ 2 - 2 * π * x i * (z i).im) := by
  rw [Complex.norm_exp, ← Real.exp_sum, Real.exp_le_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.im_sum, mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [mul_assoc (2 * π), ← Finset.mul_sum]
  have ht : 0 < (τ : ℂ).im := τ.im_pos
  change _ ≤ -π * ((τ : ℂ).im * c) * _ - _
  linarith only [mul_le_mul_of_nonneg_left hq (mul_pos Real.pi_pos ht).le]

lemma phase (v : Fin n → ℤ) (m u : Fin n → ℝ) (z : Fin n → ℂ)
    (hu : ∀ i, ∃ k : ℤ, u i = (k : ℝ)) (a : ℂ) :
    Complex.exp (a + 2 * π * I * ∑ i, (((v i : ℝ) + m i : ℝ) : ℂ) * (z i + (u i : ℂ))) =
    Complex.exp (2 * π * I * ∑ i, ((m i * u i : ℝ) : ℂ)) *
      Complex.exp (a + 2 * π * I * ∑ i, (((v i : ℝ) + m i : ℝ) : ℂ) * z i) := by
  -- Separate the integer pairing, whose exponential is one.
  choose k hk using hu
  rw [← Complex.exp_add, ← mul_one (Complex.exp (_ + (_ + _))),
    ← Complex.exp_int_mul_two_pi_mul_I (∑ i, v i * k i), ← Complex.exp_add]
  congr 1
  simp_rw [hk]
  push_cast
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  ring

end ShiftTheta

open ShiftTheta

theorem OMA.solution : type_of% @OMA.S_mo_425596.main := by
  intro n B hB μ τ z qform term
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hq⟩ := lower_bound hB
    have hs := product_sum
      (fun i : Fin n ↦ fun k : ℤ ↦ Real.exp (-π * (τ.im * c) * ((k : ℝ) + μ i) ^ 2 -
        2 * π * ((k : ℝ) + μ i) * (z i).im))
      (fun i ↦ one_sum _ (mul_pos τ.im_pos hc) (μ i) (z i).im)
      (fun _ _ ↦ (Real.exp_pos _).le)
    refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    intro v
    exact term_bound (fun i ↦ (v i : ℝ) + μ i) z τ _ c (hq _)
  · intro v₀
    refine Eq.trans ?_ ((Equiv.addRight v₀).tsum_eq (term μ z))
    apply tsum_congr
    intro v
    simp only [term, Equiv.coe_addRight, Pi.add_apply, Int.cast_add,
      add_assoc, add_comm (μ _) ((v₀ _ : ℤ) : ℝ)]
  · intro u hu
    rw [← tsum_mul_left]
    exact tsum_congr fun v ↦ phase v μ u z hu _
  · refine Eq.trans ?_ ((Equiv.neg _).tsum_eq (term μ z))
    apply tsum_congr
    intro v
    have h (i : Fin n) : -(v i : ℝ) + μ i = -((v i : ℝ) + -μ i) := by ring
    simp only [term, qform, Equiv.neg_apply, Pi.neg_apply, Int.cast_neg,
      h, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]
