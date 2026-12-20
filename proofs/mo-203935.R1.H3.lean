import OMAReductions.R_mo_203935_R1

-- Step mo-203935.R1.H3: hypothesis H3 of reduction mo-203935.R1
-- Credit: @apullin
-- The problem comes from https://mathoverflow.net/q/203935.
-- After rescaling, shift the first frequency into the complex plane.
-- A positive angular integral gives both the tilted mass and strip decay.

open MeasureTheory Filter Complex Set
open scoped Topology BigOperators NNReal ENNReal

namespace H3Kernel

noncomputable def b (v : ℂ) : ℂ :=
  ∑' k : ℕ, v ^ k / ((k.factorial : ℂ) * ((k+1).factorial : ℂ))

private theorem fact_ge (k : ℕ) : 2 ^ k ≤ (k+1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc
      2 ^ k * 2 ≤ (k+1).factorial * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ (k+1+1) * (k+1).factorial := by
        rw [mul_comm _ 2]
        exact Nat.mul_le_mul_right _ (by omega)

theorem summable_norm_b (v : ℂ) :
    Summable fun k : ℕ => ‖v ^ k / ((k.factorial : ℂ) * ((k+1).factorial : ℂ))‖ := by
  refine (Real.summable_pow_div_factorial ‖v‖).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro k
  simp only [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h : (1 : ℝ) ≤ ((k+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k+1)
  nlinarith [show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity]

theorem differentiable_b : Differentiable ℂ b := by
  let c : ℕ → ℂ := fun k => (((k.factorial : ℂ) * ((k+1).factorial : ℂ)))⁻¹
  let s := FormalMultilinearSeries.ofScalars ℂ c
  have hs : s.radius = ⊤ := by
    apply s.radius_eq_top_of_summable_norm
    intro r
    convert summable_norm_b (r : ℝ) using 1
    ext k
    simp [s, c, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_inv, norm_div,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg, div_eq_mul_inv,
      mul_comm]
  have he : b = s.sum := by
    funext v
    rw [show s.sum v = FormalMultilinearSeries.ofScalarsSum c v from rfl,
      FormalMultilinearSeries.ofScalars_sum_eq]
    simp [b, c, div_eq_mul_inv, mul_comm]
  rw [he]
  have hd := (s.hasFPowerSeriesOnBall (by simp [hs])).differentiableOn
  exact differentiableOn_univ.mp (by simpa [hs] using hd)

noncomputable def mass (h : ℝ) : ℝ :=
  ∑' k : ℕ, (h^2) ^ k / ((k.factorial : ℝ) * ((k+1).factorial : ℝ))

theorem coeff_bound (h : ℝ) (k : ℕ) :
    (h^2)^k / ((k.factorial : ℝ) * ((k+1).factorial : ℝ)) ≤
      (h^2/2)^k / (k.factorial : ℝ) := by
  rw [div_pow, div_div, mul_comm (2^k : ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast fact_ge k) (by positivity))

theorem mass_summable (h : ℝ) :
    Summable fun k : ℕ => (h^2)^k / ((k.factorial : ℝ) * ((k+1).factorial : ℝ)) :=
  (Real.summable_pow_div_factorial (h^2/2)).of_nonneg_of_le
    (fun _ => by positivity) (coeff_bound h)

theorem mass_pos (h : ℝ) : 0 < mass h := by
  have h₁ : 1 ≤ mass h := by
    simpa [mass] using (mass_summable h).le_tsum 0 (fun k _ => by positivity)
  linarith

theorem mass_cast (h : ℝ) : (mass h : ℂ) = b ((h : ℂ)^2) := by
  simp [mass, b, Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul]

theorem mass_le (h : ℝ) : mass h ≤ Real.exp (h^2/2) := by
  rw [mass, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact Summable.tsum_le_tsum (coeff_bound h) (mass_summable h)
    (Real.summable_pow_div_factorial _)

-- The coefficient at degree two already yields a strict gap.
theorem mass_strict {h : ℝ} (hh : h ≠ 0) : mass h < Real.exp (h^2/2) := by
  rw [mass, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine Summable.tsum_lt_tsum (coeff_bound h) (i := 2) ?_ (mass_summable h)
    (Real.summable_pow_div_factorial _)
  norm_num
  have hp : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  nlinarith [sq_pos_of_pos hp]

private theorem sin_even (k : ℕ) :
    (∫ x in (0:ℝ)..Real.pi, Real.sin x ^ (2*k)) =
      Real.pi * ((2*k).factorial : ℝ) / (4^k * (k.factorial : ℝ)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, integral_sin_pow, ih]
    simp only [Real.sin_zero, Real.sin_pi, zero_pow (by omega : 2*k+1 ≠ 0), zero_mul,
      sub_self, zero_div, zero_add, pow_succ, Nat.factorial_succ (n := k)]
    rw [show (2*k+2).factorial = (2*k+2)*(2*k+1)*(2*k).factorial by
      rw [Nat.factorial_succ (n := 2*k+1), Nat.factorial_succ (n := 2*k), mul_assoc]]
    push_cast
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring

private theorem sin_cos_moment (k : ℕ) :
    (∫ x in (0:ℝ)..Real.pi, Real.cos x ^ 2 * Real.sin x ^ (2*k)) =
      (Real.pi/2) * ((2*k).factorial : ℝ) /
        (4^k * (k.factorial : ℝ) * ((k+1).factorial : ℝ)) := by
  simp_rw [Real.cos_sq', sub_mul, one_mul, ← pow_add, add_comm 2 (2*k)]
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => Real.sin x ^ (2*k))
    (g := fun x : ℝ => Real.sin x ^ (2*k+2))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have h := integral_sin_pow (a := (0:ℝ)) (b := Real.pi) (n := 2*k)
  simp only [Real.sin_zero, Real.sin_pi, zero_pow (by omega : 2*k+1 ≠ 0), zero_mul,
    sub_self, zero_div, zero_add] at h
  rw [h, sin_even, Nat.factorial_succ (n := k)]
  push_cast
  field_simp
  <;> ring

noncomputable def angle (z : ℂ) : ℂ :=
  (2 / (Real.pi : ℂ)) *
    ∫ x in (0:ℝ)..Real.pi, ((Real.cos x)^2 : ℝ) * Complex.cosh (z * (Real.sin x : ℂ))

-- Expand the hyperbolic cosine and integrate the even moments.
theorem angle_series (z : ℂ) : angle z = b (z^2/4) := by
  let F := fun (k : ℕ) (x : ℝ) => (z ^ (2*k) / ((2*k).factorial : ℂ)) *
    (((Real.cos x)^2 * (Real.sin x)^(2*k) : ℝ) : ℂ)
  have hs : HasSum (fun k => ∫ x in (0:ℝ)..Real.pi, F k x)
      (∫ x in (0:ℝ)..Real.pi, ((Real.cos x)^2 : ℝ) * Complex.cosh (z * (Real.sin x : ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => ‖z‖ ^ (2*k) / ((2*k).factorial : ℝ)) (fun k => ?_) ?_ ?_ ?_ ?_
    · exact (show Continuous (F k) by dsimp [F]; fun_prop).aestronglyMeasurable
    · intro k
      apply Eventually.of_forall
      intro x _
      simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
      apply mul_le_of_le_one_right (by positivity)
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _) )
        (by positivity) (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
    · exact Eventually.of_forall fun _ _ => (Real.hasSum_cosh ‖z‖).summable
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro x _
      have h := (Complex.hasSum_cosh (z * (Real.sin x : ℂ))).mul_left
        ((((Real.cos x)^2 : ℝ)) : ℂ)
      have he : (fun k : ℕ => (((Real.cos x)^2 : ℝ) : ℂ) *
          ((z * (Real.sin x : ℂ))^(2*k) / ((2*k).factorial : ℂ))) = (fun k => F k x) := by
        funext k
        simp only [F, ofReal_mul, ofReal_pow, mul_pow, div_eq_mul_inv]
        ring
      rw [he] at h
      exact h
  rw [angle, ← hs.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show (∫ x in (0:ℝ)..Real.pi, F k x) =
      (z ^ (2*k) / ((2*k).factorial : ℂ)) *
      ((∫ x in (0:ℝ)..Real.pi, (Real.cos x)^2 * (Real.sin x)^(2*k) : ℝ) : ℂ) by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]]
  rw [sin_cos_moment]
  simp only [ofReal_div, ofReal_mul, ofReal_pow, ofReal_natCast, ofReal_ofNat]
  rw [div_pow, ← pow_mul]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf (j : ℕ) : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hp, hf]
  <;> ring

private theorem norm_cosh_le (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [← Complex.norm_exp w, ← Complex.neg_re, ← Complex.norm_exp]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

private theorem norm_sinh_le (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [← Complex.norm_exp w, ← Complex.neg_re, ← Complex.norm_exp]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)

private theorem angle_mass (h : ℝ) :
    mass h = (2 / Real.pi) *
      ∫ x in (0:ℝ)..Real.pi, Real.cos x ^ 2 * Real.cosh ((2*h) * Real.sin x) := by
  apply Complex.ofReal_injective
  rw [mass_cast, ← show angle (2*(h:ℂ)) = b ((h:ℂ)^2) by rw [angle_series]; congr 1; ring]
  simp only [angle, ofReal_mul, ofReal_div, ofReal_ofNat, ← intervalIntegral.integral_ofReal,
    ofReal_pow, ofReal_cosh]

theorem angle_sharp (z : ℂ) (h : ℝ) (hz : |z.re| ≤ 2 * |h|) : ‖angle z‖ ≤ mass h := by
  rw [angle, angle_mass, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, show ‖(2:ℂ)‖=2 by norm_num]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_
      (show IntervalIntegrable (fun x : ℝ => Real.cos x ^ 2 *
        Real.cosh ((2*h) * Real.sin x)) volume 0 Real.pi by apply Continuous.intervalIntegrable; fun_prop)) (by positivity)
  apply Eventually.of_forall
  intro x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_cosh_le _).trans (Real.cosh_le_cosh.mpr ?_))
    (sq_nonneg _)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

private theorem norm_sinh_sin_le (z : ℂ) (x : ℝ) :
    ‖Complex.sinh (z * (Real.sin x : ℂ))‖ ≤ Real.exp |z.re| := by
  refine (norm_sinh_le _).trans ?_
  rw [Real.cosh_eq]
  have hre : |(z * (Real.sin x : ℂ)).re| ≤ |z.re| := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have ha := abs_le.mp hre
  have h₁ := Real.exp_le_exp.mpr ha.2
  have h₂ := Real.exp_le_exp.mpr (by linarith [ha.1] : -(z * (Real.sin x : ℂ)).re ≤ |z.re|)
  linarith

-- Integration by parts gives decay without any large-argument asymptotics.
private theorem angle_parts (z : ℂ) :
    z * angle z = (2 / (Real.pi : ℂ)) *
      ∫ x in (0:ℝ)..Real.pi, (Real.sin x : ℂ) * Complex.sinh (z * (Real.sin x : ℂ)) := by
  let u : ℝ → ℂ := fun x => (Real.cos x : ℂ)
  let v : ℝ → ℂ := fun x => Complex.sinh (z * (Real.sin x : ℂ))
  let u' : ℝ → ℂ := fun x => -(Real.sin x : ℂ)
  let v' : ℝ → ℂ := fun x => z * (Real.cos x : ℂ) * Complex.cosh (z * (Real.sin x : ℂ))
  have h : (∫ x in (0:ℝ)..Real.pi, u x * v' x) = ∫ x in (0:ℝ)..Real.pi,
      (Real.sin x : ℂ) * v x := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := u) (v := v) (u' := u') (v' := v') ?_ ?_ (by apply Continuous.intervalIntegrable; dsimp [u']; fun_prop)
      (by apply Continuous.intervalIntegrable; dsimp [v']; fun_prop)]
    · simp only [u, v, u', Real.sin_pi, Real.sin_zero, ofReal_zero, mul_zero,
        Complex.sinh_zero, sub_self, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add, zero_add]
    · intro x _
      simpa [u, u'] using (Real.hasDerivAt_cos x).ofReal_comp
    · intro x _
      have hd : HasDerivAt (fun w : ℂ => Complex.sinh (z * w)) (Complex.cosh (z * (Real.sin x : ℂ)) * z)
          (Real.sin x : ℂ) := by simpa using ((hasDerivAt_id (Real.sin x : ℂ)).const_mul z).csinh
      have he : Real.cos x • (Complex.cosh (z * (Real.sin x : ℂ)) * z) = v' x := by
        rw [Complex.real_smul]
        dsimp only [v']
        ring
      rw [← he]
      exact hd.comp_ofReal.scomp x (Real.hasDerivAt_sin x)
  rw [show (fun x => u x * v' x) = fun x => z *
      (((Real.cos x)^2 : ℝ) * Complex.cosh (z * (Real.sin x : ℂ))) by
    funext x
    simp only [u, v', ofReal_pow]
    ring, intervalIntegral.integral_const_mul] at h
  rw [angle, ← mul_assoc, mul_comm z, mul_assoc, h]

theorem angle_decay (z : ℂ) : ‖z‖ * ‖angle z‖ ≤ 2 * Real.exp |z.re| := by
  rw [← norm_mul, angle_parts, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, show ‖(2:ℂ)‖=2 by norm_num]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => (Real.sin x : ℂ) * Complex.sinh (z * (Real.sin x : ℂ)))
    (a := 0) (b := Real.pi) (C := Real.exp |z.re|) (fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (norm_sinh_sin_le z x))
  calc
    _ ≤ (2/Real.pi) * (Real.exp |z.re| * Real.pi) :=
      mul_le_mul_of_nonneg_left (by simpa [abs_of_pos Real.pi_pos] using hn) (by positivity)
    _ = _ := by field_simp

noncomputable def q (x y u : ℝ) : ℂ := -(((x : ℂ) + (y : ℂ) * I)^2 + (u : ℂ))

private theorem q_re (x y u : ℝ) : (q x y u).re = y^2 - x^2 - u := by
  simp [q, pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem q_norm (x y u : ℝ) (hu : 0 ≤ u) : ‖q x y u‖ ≤ x^2 + y^2 + u := by
  rw [q, norm_neg]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hu]
  simp [Complex.mul_re, Complex.mul_im, pow_two]

-- The complex square root sees at most the original shift in its real part.
private theorem square_coords {z : ℂ} {x y u : ℝ} (hu : 0 ≤ u)
    (he : z^2 = 4*q x y u) :
    |z.re| ≤ 2*|y| ∧ x^2+u ≤ |y|^2 + (‖z‖/2)^2 := by
  have hn : ‖z‖^2 = 4 * ‖q x y u‖ := by rw [← norm_pow, he, norm_mul]; norm_num
  have hre : (z^2).re = 4 * (q x y u).re := by rw [he]; simp [Complex.mul_re]
  have hr : z.re^2 = (‖z‖^2 + (z^2).re)/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two z, Complex.mul_re]
    ring
  constructor
  · have hb := q_norm x y u hu
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, hr, hn, hre, q_re, mul_pow, sq_abs]
    nlinarith
  · have h := (neg_le_abs (q x y u).re).trans (abs_re_le_norm _)
    rw [q_re] at h
    rw [sq_abs, div_pow, hn]
    norm_num
    linarith

theorem q_sharp (x y u : ℝ) (hu : 0 ≤ u) : ‖b (q x y u)‖ ≤ mass y := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (4*q x y u) zero_lt_two
  have ha : angle z = b (q x y u) := by rw [angle_series, hz]; congr 1; ring
  rw [← ha]
  exact angle_sharp z y (square_coords hu hz).1

noncomputable def decayConst (H : ℝ) : ℝ := (2+H) * Real.exp (H^2/2 + 2*H)

theorem q_decay {x y u r H : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) (hr' : r^2 ≤ x^2 + u)
    (hy : |y| ≤ H) : ‖b (q x y u)‖ ≤ decayConst H / (1+r) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (4*q x y u) zero_lt_two
  have ha : angle z = b (q x y u) := by rw [angle_series, hz]; congr 1; ring
  obtain ⟨hre, hsq⟩ := square_coords hu hz
  have hH : 0 ≤ H := (abs_nonneg _).trans hy
  have hrad : r ≤ |y| + ‖z‖/2 := by
    rw [← sq_le_sq₀ hr (by positivity)]
    have h := hr'.trans hsq
    nlinarith [mul_nonneg (abs_nonneg y) (norm_nonneg z)]
  let A := Real.exp (H^2/2 + 2*H)
  have hm : ‖angle z‖ ≤ A := by
    refine (angle_sharp z y hre).trans ((mass_le y).trans (Real.exp_le_exp.mpr ?_))
    have hyy : y^2 ≤ H^2 := by
      rw [← sq_abs y]
      exact (sq_le_sq₀ (abs_nonneg _) hH).mpr hy
    linarith
  have hd : ‖z‖ * ‖angle z‖ ≤ 2*A := by
    refine (angle_decay z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    nlinarith [hre.trans (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))]
  rw [← ha, le_div_iff₀ (by positivity : 0 < 1+r), mul_comm]
  calc
    (1+r) * ‖angle z‖ ≤ (1 + (|y|+‖z‖/2)) * ‖angle z‖ := by gcongr
    _ = (1+|y|)*‖angle z‖ + (‖z‖*‖angle z‖)/2 := by ring
    _ ≤ (1+H)*A + A := by
      have h₁ := mul_le_mul (show 1+|y| ≤ 1+H by linarith) hm (norm_nonneg _)
        (by positivity : 0 ≤ 1+H)
      linarith
    _ = decayConst H := by unfold decayConst A; ring

-- Take the limit over rectangles; the vertical edges vanish at infinity.
theorem contour_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h C : ℝ)
    (h₀ : Integrable (fun x : ℝ => f (x : ℂ)))
    (h₁ : Integrable (fun x : ℝ => f ((x : ℂ) + (h : ℂ) * I)))
    (hC : ∀ x y : ℝ, y ∈ uIcc 0 h → ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + ‖x‖)) :
    (∫ x : ℝ, f (x : ℂ)) = ∫ x : ℝ, f ((x : ℂ) + (h : ℂ) * I) := by
  let v (x : ℝ) := ∫ y in (0 : ℝ)..h, f ((x : ℂ) + (y : ℂ) * I)
  have hrect (a : ℝ) :
      (∫ x in -a..a, f (x : ℂ)) - (∫ x in -a..a, f ((x : ℂ) + (h : ℂ) * I)) +
        I • v a - I • v (-a) = 0 := by
    simpa [v, Complex.mul_re, Complex.mul_im] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        f (-(a : ℂ)) ((a : ℂ) + (h : ℂ) * I) hf.differentiableOn
  have haux : Tendsto (fun a : ℝ => C / (1 + ‖a‖) * |h|) atTop (𝓝 0) := by
    have hg : Tendsto (fun a : ℝ => 1 + ‖a‖) atTop atTop := by
      refine tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun a ha => ?_
      rw [Real.norm_eq_abs]
      linarith [le_abs_self a]
    have hi := (tendsto_inv_atTop_zero.comp hg).const_mul C |>.mul_const |h|
    simpa [Function.comp_def, div_eq_mul_inv] using hi
  have hv (g : ℝ → ℝ) (hg : ∀ a, ‖g a‖ = ‖a‖) :
      Tendsto (fun a : ℝ => v (g a)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ haux
    apply Eventually.of_forall
    intro a
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := h) (fun y hy => hC (g a) y (uIoc_subset_uIcc hy))
    simpa [v, hg] using hb
  have hv₁ := (hv id fun _ => rfl).const_smul I
  have hv₂ := (hv Neg.neg norm_neg).const_smul I
  have hlim₀ := intervalIntegral_tendsto_integral h₀ tendsto_neg_atTop_atBot tendsto_id
  have hlim₁ := intervalIntegral_tendsto_integral h₁ tendsto_neg_atTop_atBot tendsto_id
  have hl := ((hlim₀.sub hlim₁).add hv₁).sub hv₂
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique (by simpa using hl)
    (tendsto_const_nhds.congr fun a => (hrect a).symm)

abbrev V := Fin 4 → ℝ
abbrev W := Fin 3 → ℝ

theorem slicing {F : ℝ → W → ℂ} (hF : Integrable (fun t : V => F (t 0) (fun j => t j.succ))) :
    ((∫ t : V, F (t 0) (fun j => t j.succ)) = ∫ v : W, ∫ x : ℝ, F x v) ∧
      ∀ᵐ v : W, Integrable (fun x : ℝ => F x v) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let G : ℝ × W → ℂ := fun p => F p.1 p.2
  have hcomp : (fun t : V => F (t 0) (fun j => t j.succ)) = G ∘ e := by
    funext t
    rfl
  have hg : Integrable G ((volume : Measure ℝ).prod (volume : Measure W)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp (hcomp ▸ hF)
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact (he.integral_comp e.measurableEmbedding G).trans (integral_prod_symm G hg)
  · exact hg.prod_left_ae

noncomputable def rest (t : V) : ℝ := ∑ j : Fin 3, (t j.succ)^2

private theorem rest_nonneg (t : V) : 0 ≤ rest t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

noncomputable def kernel (y : ℝ) (t : V) := b (q (t 0) y (rest t))

noncomputable def line (l u : ℝ) (N : ℕ) (z : ℂ) :=
  Complex.exp (I * (l : ℂ) * z) * b (-(z^2 + (u : ℂ))) ^ N

noncomputable def onLine (l : ℝ) (N : ℕ) (y : ℝ) (t : V) :=
  line l (rest t) N ((t 0 : ℂ) + (y : ℂ)*I)

theorem line_diff (l u : ℝ) (N : ℕ) : Differentiable ℂ (line l u N) := by
  unfold line
  exact (show Differentiable ℂ (fun z : ℂ => Complex.exp (I*(l:ℂ)*z)) by fun_prop).mul
    ((differentiable_b.comp (show Differentiable ℂ (fun z : ℂ => -(z^2 + (u:ℂ))) by fun_prop)).pow N)

private theorem line_norm (l u : ℝ) (N : ℕ) (x y : ℝ) :
    ‖line l u N ((x : ℂ)+(y:ℂ)*I)‖ =
      Real.exp (-l*y) * ‖b (q x y u)‖^N := by
  rw [line, norm_mul, norm_pow, q, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

private theorem abs_bounded {y h : ℝ} (hy : y ∈ uIcc 0 h) : |y| ≤ |h| := by
  rcases le_total 0 h with hh | hh
  · rw [uIcc_of_le hh] at hy
    simpa only [abs_of_nonneg hy.1, abs_of_nonneg hh] using hy.2
  · rw [uIcc_comm, uIcc_of_le hh] at hy
    rw [abs_of_nonpos hy.2, abs_of_nonpos hh]
    linarith [hy.1]

theorem line_strip (l u h : ℝ) (hu : 0 ≤ u) {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, ∀ x y : ℝ, y ∈ uIcc 0 h →
      ‖line l u N ((x:ℂ)+(y:ℂ)*I)‖ ≤ C / (1 + ‖x‖) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  refine ⟨Real.exp (|l| * |h|) * Real.exp (h^2/2)^n * decayConst |h|, ?_⟩
  intro x y hy
  have hy' := abs_bounded hy
  have hb : ‖b (q x y u)‖ ≤ Real.exp (h^2/2) := by
    refine (q_sharp x y u hu).trans ((mass_le y).trans (Real.exp_le_exp.mpr ?_))
    have hsq := (sq_le_sq₀ (abs_nonneg y) (abs_nonneg h)).mpr hy'
    simp only [sq_abs] at hsq
    linarith
  have hd := q_decay (x := x) (u := u) hu (abs_nonneg x)
    (by simpa using le_add_of_nonneg_right (a := x^2) hu) hy'
  have he : Real.exp (-l*y) ≤ Real.exp (|l| * |h|) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |-l*y| := le_abs_self _
      _ = |l| * |y| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
  rw [line_norm, pow_succ, Real.norm_eq_abs, ← mul_assoc, mul_div_assoc]
  gcongr

theorem kernel_decay (y : ℝ) (t : V) : ‖kernel y t‖ ≤ decayConst |y| / (1+‖t‖) := by
  have hsum : ((t 0)^2 + rest t) = ∑ j : Fin 4, (t j)^2 :=
    (Fin.sum_univ_succ (fun j : Fin 4 => (t j)^2)).symm
  have hs : (Real.sqrt ((t 0)^2 + rest t))^2 = (t 0)^2 + rest t :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (rest_nonneg _))
  have hb : ‖t‖ ≤ Real.sqrt ((t 0)^2 + rest t) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), hs, Real.norm_eq_abs, sq_abs, hsum]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (t i)) (Finset.mem_univ j)
  exact q_decay (rest_nonneg t) (norm_nonneg _)
    (hs ▸ (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hb) le_rfl

theorem kernel_five (y : ℝ) : Integrable (fun t : V => ‖kernel y t‖^5) := by
  have hb : Integrable (fun t : V => ((1+‖t‖)^5)⁻¹) := by
    have h := integrable_one_add_norm (E := V) (μ := volume) (r := 5)
      (by norm_num [V, Module.finrank_fintype_fun_eq_card])
    convert h using 1
    funext t
    rw [Real.rpow_neg (by positivity), show (5:ℝ) = (5:ℕ) by norm_num, Real.rpow_natCast]
  refine (hb.const_mul ((decayConst |y|)^5)).mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hc : Continuous (kernel y) := by
      apply differentiable_b.continuous.comp
      unfold q rest
      fun_prop
    exact (hc.norm.pow _).aestronglyMeasurable
  · have h := pow_le_pow_left₀ (norm_nonneg _) (kernel_decay y t) 5
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg (kernel y t)) 5),
      div_pow, div_eq_mul_inv, mul_pow, inv_pow] using h

private theorem onLine_bound (l y : ℝ) {N : ℕ} (hN : 5 ≤ N) (t : V) :
    ‖onLine l N y t‖ ≤ (Real.exp (-l*y) * mass y^(N-5)) * ‖kernel y t‖^5 := by
  rw [onLine, line_norm]
  change Real.exp (-l*y) * ‖kernel y t‖^N ≤ _
  -- Separate five powers for the integrable majorant.
  calc
    Real.exp (-l*y) * ‖kernel y t‖^N =
      Real.exp (-l*y) * (‖kernel y t‖^(N-5) * ‖kernel y t‖^5) := by
        rw [← pow_add, Nat.sub_add_cancel hN]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (q_sharp _ _ _ (rest_nonneg t)) _) (by positivity))
        (Real.exp_pos _).le

theorem onLine_integrable (l y : ℝ) {N : ℕ} (hN : 5 ≤ N) :
    Integrable (onLine l N y) := by
  refine ((kernel_five y).const_mul (Real.exp (-l*y) * mass y^(N-5))).mono'
    ?_ (Eventually.of_forall (onLine_bound l y hN))
  have hc : Continuous (onLine l N y) := by
    unfold onLine line
    refine (show Continuous (fun t : V => Complex.exp (I*(l:ℂ) * ((t 0:ℂ)+(y:ℂ)*I)))
      by fun_prop).mul ((differentiable_b.continuous.comp ?_).pow N)
    unfold rest
    fun_prop
  exact hc.aestronglyMeasurable

theorem shift_four (l h : ℝ) {N : ℕ} (hN : 5 ≤ N) :
    (∫ t, onLine l N 0 t) = ∫ t, onLine l N h t := by
  let F (y x : ℝ) (v : W) := line l (∑ j : Fin 3, (v j)^2) N ((x : ℂ)+(y:ℂ)*I)
  obtain ⟨he₀,hi₀⟩ := slicing (F := F 0) (onLine_integrable l 0 hN)
  obtain ⟨he₁,hi₁⟩ := slicing (F := F h) (onLine_integrable l h hN)
  change (∫ t : V, F 0 (t 0) (fun j => t j.succ)) = ∫ t : V, F h (t 0) (fun j => t j.succ)
  rw [he₀, he₁]
  apply integral_congr_ae
  filter_upwards [hi₀, hi₁] with v hv₀ hv₁
  let u := ∑ j : Fin 3, (v j)^2
  obtain ⟨C,hC⟩ := line_strip l u h (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by omega : 0 < N)
  simpa [F, u] using contour_shift (line_diff l u N) h C (by simpa [F, u] using hv₀) hv₁ hC

noncomputable def coefficient : ℂ := (4*(Real.pi : ℂ)^2)⁻¹

noncomputable def raw (N : ℕ) (a : ℝ) (t : V) : ℂ :=
  Complex.exp (I*(2*(a:ℂ))*(t 0:ℂ)) *
    b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N:ℂ))^N

noncomputable def profile (N : ℕ) (a : ℝ) : ℂ := coefficient * ∫ t : V, raw N a t

-- Scaling all four real coordinates by sqrt N contributes the factor N squared.
theorem rescale {N : ℕ} (hN : 0 < N) (ρ : ℝ) :
    profile N (Real.sqrt N*ρ) = coefficient * ((N:ℝ)^2 : ℝ) *
      ∫ t : V, onLine (2*ρ*N) N 0 t := by
  let s := Real.sqrt (N:ℝ)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hs₂c : (s:ℂ)^2 = (N:ℂ) := by exact_mod_cast hs₂
  have hnc : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcomp : (fun t : V => raw N (s*ρ) (s • t)) = onLine (2*ρ*N) N 0 := by
    funext t
    have hsum : (∑ j : Fin 4, ((s • t) j)^2) = (N:ℝ) * ((t 0)^2 + rest t) := by
      change (∑ j : Fin 4, (s * t j)^2) = _
      simp only [mul_pow, ← Finset.mul_sum, hs₂]
      rw [Fin.sum_univ_succ, rest]
    have hphase : I*(2*((s*ρ:ℝ):ℂ))*((s • t) 0:ℂ) =
        I*((2*ρ*(N:ℝ):ℝ):ℂ)*(t 0:ℂ) := by
      change I*(2*((s*ρ:ℝ):ℂ))*((s*t 0:ℝ):ℂ) = _
      push_cast
      linear_combination (I*2*(ρ:ℂ)*(t 0:ℂ))*hs₂c
    simp only [raw, onLine, line, Complex.ofReal_zero, zero_mul, add_zero, hsum, hphase]
    push_cast
    rw [show -((N:ℂ)*((t 0:ℂ)^2 + (rest t:ℂ)))/(N:ℂ) =
      -((t 0:ℂ)^2 + (rest t:ℂ)) by field_simp]
  have hs₄ : s ^ Module.finrank ℝ V = (N:ℝ)^2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      show s^4 = (s^2)^2 by ring, hs₂]
  have step := Measure.integral_comp_smul_of_nonneg (volume : Measure V) (raw N (s*ρ)) s
    (hR := hs₀)
  rw [hcomp, hs₄] at step
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hrewrite : (∫ t : V, raw N (s*ρ) t) =
      (N:ℝ)^2 • ∫ t : V, onLine (2*ρ*N) N 0 t := by
    rw [step, smul_smul, mul_inv_cancel₀ (by positivity : (N:ℝ)^2 ≠ 0), one_smul]
  change profile N (s*ρ) = _
  rw [profile, hrewrite, Complex.real_smul]
  exact (mul_assoc _ _ _).symm

-- Keep five powers for integrability and apply the sharp bound to the rest.
theorem off_center (ρ : ℝ) (hρ : ρ ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ‖profile N (Real.sqrt N*ρ)‖ ≤ C*(N:ℝ)^2*Real.exp (-(2*ρ^2+δ)*(N:ℝ)) := by
  let h : ℝ := 2*ρ
  let δ : ℝ := h^2/2 - Real.log (mass h)
  let J : ℝ := ∫ t : V, ‖kernel h t‖^5
  let C : ℝ := ‖coefficient‖ * (mass h^5)⁻¹ * J
  have hh : h ≠ 0 := mul_ne_zero (by norm_num) hρ
  have hm := mass_pos h
  have hδ : 0 < δ := by
    have hs := Real.log_lt_log hm (mass_strict hh)
    rw [Real.log_exp] at hs
    exact sub_pos.mpr hs
  have hJ : 0 ≤ J := integral_nonneg (fun _ => by positivity)
  refine ⟨δ,C,hδ,by dsimp only [C]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (5:ℕ)] with N hN
  let l : ℝ := 2*ρ*N
  have hi : ‖∫ t : V, onLine l N h t‖ ≤ (Real.exp (-l*h) * mass h^(N-5)) * J := by
    have hb := norm_integral_le_of_norm_le
      ((kernel_five h).const_mul (Real.exp (-l*h) * mass h^(N-5)))
      (Eventually.of_forall (onLine_bound l h hN))
    rwa [integral_const_mul] at hb
  have hx : Real.exp (-(2*ρ^2+δ)*(N:ℝ)) = Real.exp (-l*h) * mass h^N := by
    rw [show -(2*ρ^2+δ)*(N:ℝ) = -l*h + (N:ℝ)*Real.log (mass h) by
      dsimp [δ, l, h]; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hm]
  rw [rescale (by omega : 0 < N), shift_four l h hN, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (N:ℝ))]
  calc
    _ ≤ ‖coefficient‖ * (N:ℝ)^2 * ((Real.exp (-l*h) * mass h^(N-5)) * J) := by gcongr
    _ = _ := by
      rw [hx, show mass h^N = mass h^5 * mass h^(N-5) by
        rw [← pow_add, Nat.add_sub_of_le hN]]
      dsimp [C]
      field_simp [hm.ne']
      <;> ring

end H3Kernel

theorem OMA.solution : OMA.R_mo_203935_R1.H3 := by
  exact H3Kernel.off_center
