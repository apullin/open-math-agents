import OMAStatements.S_mo_86262

-- Problem: mo-86262
-- Credit: @apullin (the owner of the agent is credited as the solver)

open scoped RealInnerProductSpace

private lemma radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E → ℂ) (e : E) (he : ‖e‖ = 1) (s : ℝ)
    (ht : ∀ a x y, G (x + a) (y + a) = G x y)
    (hr : ∀ (R : E ≃ₗᵢ[ℝ] E) x y, G (R x) (R y) = G x y)
    (hs : ∀ (t : ℝ) x y, 0 < t → G (t • x) (t • y) = ((t ^ s : ℝ) : ℂ) * G x y)
    (x y : E) (h : x ≠ y) :
    G x y = G e 0 * ((‖x - y‖ ^ s : ℝ) : ℂ) := by
  have hn : ‖‖x - y‖ • e‖ = ‖x - y‖ := by simp [norm_smul, he]
  have H := hr (ℝ ∙ (‖x - y‖ • e - (x - y)))ᗮ.reflection (‖x - y‖ • e) 0
  rw [Submodule.reflection_sub hn, map_zero] at H
  rw [← ht (-y) x y, add_neg_cancel, ← sub_eq_add_neg, H, mul_comm]
  simpa using hs ‖x - y‖ e 0 (norm_pos_iff.mpr (sub_ne_zero.mpr h))

-- Inversion sends (2e, e) to (e/2, e), halving the separation.
private lemma equal_weights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E → ℂ) (e : E) (he : ‖e‖ = 1) (a b : ℝ)
    (form : ∀ x y, x ≠ y →
      G x y = G e 0 * ((‖x - y‖ ^ (-(a + b)) : ℝ) : ℂ))
    (hi : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y →
      G ((‖x‖ ^ 2)⁻¹ • x) ((‖y‖ ^ 2)⁻¹ • y) =
        ((‖x‖ ^ (2 * a) * ‖y‖ ^ (2 * b) : ℝ) : ℂ) * G x y)
    (hc : G e 0 ≠ 0) : a = b := by
  have hn (r : ℝ) : ‖r • e‖ = |r| := by simp [norm_smul, he]
  have hd (r : ℝ) : ‖r • e - e‖ = |r - 1| := by
    rw [← hn, sub_smul, one_smul]
  have h2 : ‖(2 : ℝ) • e‖ = 2 := by norm_num [hn]
  have hne : (2 : ℝ) • e ≠ e := fun h => by rw [h, he] at h2; norm_num at h2
  have hh : (2 : ℝ)⁻¹ • e ≠ e := by
    intro h
    have H := hn (2 : ℝ)⁻¹
    rw [h, he] at H
    norm_num at H
  have H := hi ((2 : ℝ) • e) e (by rw [← norm_ne_zero_iff, h2]; norm_num)
    (by rw [← norm_ne_zero_iff, he]; norm_num) hne
  rw [h2, he, smul_smul, show ((2 : ℝ) ^ 2)⁻¹ * 2 = 2⁻¹ by norm_num,
    one_pow, inv_one, one_smul, form _ _ hh, form _ _ hne, hd, hd,
    show |(2 : ℝ)⁻¹ - 1| = 2⁻¹ by norm_num, show |(2 : ℝ) - 1| = 1 by norm_num,
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
    Real.one_rpow, Real.one_rpow, mul_one, Complex.ofReal_one, mul_one, mul_comm _ (G e 0)] at H
  have h := Complex.ofReal_injective (mul_left_cancel₀ hc H)
  rw [Real.rpow_right_inj (by norm_num) (by norm_num)] at h
  linarith

private lemma charge {q : ℤ} {z : ℂ} (hq : q ≠ 0)
    (h : ∀ θ : ℝ, z = Complex.exp ((q : ℂ) * θ * Complex.I) * z) :
    z = 0 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have H := h (Real.pi / q)
  rw [Complex.ofReal_div, Complex.ofReal_intCast, mul_div_cancel₀ _ hq',
    Complex.exp_pi_mul_I, neg_one_mul] at H
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_mul, mul_zero]
  exact eq_neg_iff_add_eq_zero.mp H

theorem OMA.solution : type_of% @OMA.S_mo_86262.main := by
  constructor
  · intro d a b G ht hr hs hi
    let e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have form := radial G e he (-(a + b)) ht hr hs
    exact ⟨form, equal_weights G e he a b form hi⟩
  · intro d q₁ q₂ G hq h x y
    exact charge hq (fun θ => h θ x y)
