import OMAStatements.S_mo_245767

-- Problem: mo-245767
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_245767 Filter MeasureTheory
open scoped Topology
noncomputable section

private lemma coordSecond (F G : ℝ → ℝ) (x b d : ℝ)
    (h : ∀ᶠ s in 𝓝 (x ^ 2 + b), HasDerivAt F (G s) s)
    (hd : HasDerivAt G d (x ^ 2 + b)) :
    deriv (deriv (fun t => F (t ^ 2 + b))) x =
      d * (2 * x) ^ 2 + 2 * G (x ^ 2 + b) := by
  have hs (t : ℝ) : HasDerivAt (fun u => u ^ 2 + b) (2 * t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).add_const b
  have he : deriv (fun t => F (t ^ 2 + b)) =ᶠ[𝓝 x]
      fun t => G (t ^ 2 + b) * (2 * t) := by
    filter_upwards [(hs x).continuousAt.eventually h] with t ht
    exact (ht.comp t (hs t)).deriv
  rw [he.deriv_eq]
  refine Eq.trans ((hd.comp x (hs x)).fun_mul ((hasDerivAt_id' x).const_mul 2)).deriv ?_
  simp only [Function.comp_apply]
  ring

private lemma radialLap (F G : ℝ → ℝ) (x y d : ℝ)
    (h : ∀ᶠ s in 𝓝 (x ^ 2 + y ^ 2), HasDerivAt F (G s) s)
    (hd : HasDerivAt G d (x ^ 2 + y ^ 2)) :
    lap2 (fun q => F (q.1 ^ 2 + q.2 ^ 2)) (x, y) =
      4 * (d * (x ^ 2 + y ^ 2) + G (x ^ 2 + y ^ 2)) := by
  unfold lap2
  dsimp only
  rw [coordSecond F G x (y ^ 2) d h hd]
  simp_rw [add_comm (x ^ 2)]
  rw [add_comm (x ^ 2)] at h hd
  rw [coordSecond F G y (x ^ 2) d h hd]
  ring

-- The constant and log terms cancel in the radial Laplacian.
private lemma logLap (F : ℝ → ℝ) (x y c a b : ℝ)
    (hs : 0 < x ^ 2 + y ^ 2) (ht : x ^ 2 + y ^ 2 < 1)
    (he : ∀ s : ℝ, 0 < s → s < 1 →
      F s = c + a * Real.log s + b * Real.log (-(Real.log s / 2))) :
    lap2 (fun q => F (q.1 ^ 2 + q.2 ^ 2)) (x, y) =
      -b / ((x ^ 2 + y ^ 2) * (-Real.log (Real.sqrt (x ^ 2 + y ^ 2))) ^ 2) := by
  let G := fun s : ℝ => (a + b / Real.log s) / s
  have hG (s : ℝ) (h : 0 < s) (h' : s < 1) : HasDerivAt F (G s) s := by
    have hl := Real.log_neg h h'
    have d := (hasDerivAt_id' s).log h.ne'
    have e : F =ᶠ[𝓝 s] fun u => c + a * Real.log u + b * Real.log (-(Real.log u / 2)) := by
      filter_upwards [Ioi_mem_nhds h, Iio_mem_nhds h'] with u hu hv using he u hu hv
    apply HasDerivAt.congr_of_eventuallyEq _ e
    have hn : -(Real.log s / 2) ≠ 0 := by linarith
    convert (((d.const_mul a).const_add c).fun_add
      ((((d.div_const 2).neg).log hn).const_mul b)) using 1
    all_goals dsimp [G] <;> field_simp [hl.ne] <;> ring
  have hnear : ∀ᶠ s in 𝓝 (x ^ 2 + y ^ 2), HasDerivAt F (G s) s := by
    filter_upwards [Ioi_mem_nhds hs, Iio_mem_nhds ht] with s h h' using hG s h h'
  have hl := (Real.log_neg hs ht).ne
  have d := hasDerivAt_id' (x ^ 2 + y ^ 2)
  have dg := (((hasDerivAt_const _ b).fun_div (d.log hs.ne') hl).const_add a).fun_div d hs.ne'
  rw [radialLap F G x y _ hnear dg, Real.log_sqrt hs.le]
  dsimp [G]
  field_simp
  ring

private lemma curvature : ∀ (ℓ m : ℝ) (p : ℝ × ℝ),
    0 < m → 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < 1 →
    lap2 (fun q => Real.log (q.1 ^ 2 + q.2 ^ 2)) p = 0 ∧
    lap2 (fun q => Real.log (poincWt ℓ m q)) p =
    -m / ((p.1 ^ 2 + p.2 ^ 2) * (-Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ^ 2) ∧
    -(1 / 4 : ℝ) * lap2 (fun q => Real.log (poincWt ℓ m q)) p = poincOmega m p ∧
    0 < poincOmega m p ∧
    -(1 / (4 * poincOmega m p)) * lap2 (fun q => Real.log (poincOmega m q)) p = -2 / m := by
  rintro a m ⟨x, y⟩ hm hs ht
  dsimp only at hs ht ⊢
  have hp (s : ℝ) (h : 0 < s) (h' : s < 1) : 0 < -Real.log (Real.sqrt s) := by
    rw [Real.log_sqrt h.le]
    linarith [Real.log_neg h h']
  have hw := logLap (fun s => Real.log (s ^ a * (-Real.log (Real.sqrt s)) ^ m))
    x y 0 a m hs ht (by
      intro s h h'
      have hl := hp s h h'
      rw [Real.log_mul (Real.rpow_pos_of_pos h _).ne' (Real.rpow_pos_of_pos hl _).ne',
        Real.log_rpow h, Real.log_rpow hl, Real.log_sqrt h.le, zero_add])
  have hω := logLap (fun s => Real.log (m / (4 * s * (-Real.log (Real.sqrt s)) ^ 2)))
    x y (Real.log m - Real.log 4) (-1) (-2) hs ht (by
      intro s h h'
      have hl := hp s h h'
      rw [Real.log_div hm.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) h.ne', Real.log_pow, Real.log_sqrt h.le]
      push_cast
      ring)
  have hl := hp _ hs ht
  have hne : Real.log (Real.sqrt (x ^ 2 + y ^ 2)) ≠ 0 := by linarith
  unfold poincWt poincOmega
  dsimp only
  refine ⟨?_, hw, ?_, ?_, ?_⟩
  · simpa using logLap Real.log x y 0 1 0 hs ht (by intros; ring)
  · rw [hw]
    field_simp [hne] <;> ring
  · positivity
  · rw [hω]
    field_simp [hne] <;> ring

private lemma negLogTop : Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma logGrowth : ∀ (α m : ℝ), 0 < α →
    Tendsto (fun r : ℝ => r ^ α * (-Real.log r) ^ m) (𝓝[>] 0) (𝓝 0) ∧
    (0 < m → Tendsto (fun r : ℝ => (-Real.log r) ^ m) (𝓝[>] 0) atTop) := by
  intro α m ha
  refine ⟨?_, fun hm => (tendsto_rpow_atTop hm).comp negLogTop⟩
  apply ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m α ha).comp negLogTop).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply, Real.rpow_def_of_pos hr, neg_mul_neg]
  rw [mul_comm α, mul_comm]

private lemma cuspArea : ∀ (ε R : ℝ), 0 < ε → ε ≤ R → R < 1 →
    (∫ r in ε..R, 1 / (r * (-Real.log r) ^ 2)) = 1 / (-Real.log R) - 1 / (-Real.log ε) := by
  intro ε R he her hr
  have mem (x : ℝ) (hx : x ∈ Set.uIcc ε R) : 0 < x ∧ x < 1 := by
    rw [Set.uIcc_of_le her] at hx
    exact ⟨he.trans_le hx.1, hx.2.trans_lt hr⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 1 / (-Real.log x))
  · intro x hx
    obtain ⟨hp, hq⟩ := mem x hx
    have hl := (Real.log_neg hp hq).ne
    have hd := (hasDerivAt_const x (1 : ℝ)).fun_div
      ((hasDerivAt_id' x).log hp.ne').neg (neg_ne_zero.mpr hl)
    have he : 1 / (x * (-Real.log x) ^ 2) =
        (0 * (-Real.log x) - 1 * (-(1 / x))) / (-Real.log x) ^ 2 := by
      field_simp
      ring
    rw [he]
    exact hd
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    obtain ⟨hp, hq⟩ := mem x hx
    have hl := (Real.log_neg hp hq).ne
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div (continuousAt_id.mul
      ((Real.continuousAt_log hp.ne').neg.pow 2))
      (mul_ne_zero hp.ne' (pow_ne_zero _ (neg_ne_zero.mpr hl)))

private lemma cuspLimit : ∀ (R : ℝ), 0 < R → R < 1 →
    Tendsto (fun ε : ℝ => ∫ r in ε..R, 1 / (r * (-Real.log r) ^ 2))
    (𝓝[>] 0) (nhds (1 / (-Real.log R))) := by
  intro R hR hr
  have h := tendsto_inv_atTop_zero.comp negLogTop
  have ht := (tendsto_const_nhds (x := 1 / (-Real.log R))).sub h
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)]
    with ε he her
  rw [cuspArea ε R he (le_of_lt her) hr, one_div (-Real.log ε)]
  rfl

private lemma kawProperties : ∀ (n : ℕ) (k : ℝ) (w : Fin n → ℝ) (f g : Fin n → ℂ) (c : ℂ),
    0 < k → (∀ j, 0 ≤ w j) → 0 ≤ kawMod n k w f ∧
    kawMod n k w (fun j => c * f j) = ‖c‖ ^ 2 * kawMod n k w f ∧
    ((∀ j, ‖f j‖ ≤ ‖g j‖) → kawMod n k w f ≤ kawMod n k w g) ∧
    ((∃ j, 0 < w j ∧ f j ≠ 0) → 0 < kawMod n k w f) := by
  intro n k w f g c hk hw
  have hwf (j : Fin n) : 0 ≤ w j * ‖f j‖ ^ (2 / k) :=
    mul_nonneg (hw j) (Real.rpow_nonneg (norm_nonneg _) _)
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hwf j)
  unfold kawMod
  refine ⟨Real.rpow_nonneg hn _, ?_, ?_, ?_⟩
  · have he (j : Fin n) : w j * ‖c * f j‖ ^ (2 / k) =
        ‖c‖ ^ (2 / k) * (w j * ‖f j‖ ^ (2 / k)) := by
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      ring
    simp_rw [he]
    rw [← Finset.mul_sum, Real.mul_rpow (by positivity) hn,
      ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hk.ne', Real.rpow_two]
  · intro h
    exact Real.rpow_le_rpow hn (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (h j) (by positivity)) (hw j)) hk.le
  · rintro ⟨j, hwj, hfj⟩
    exact Real.rpow_pos_of_pos (Finset.sum_pos' (fun i _ => hwf i)
      ⟨j, Finset.mem_univ _, mul_pos hwj
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfj) _)⟩) _

-- Cauchy–Schwarz controls the square of the weighted first derivative.
private lemma varianceBound {n : ℕ} (u v z : Fin n → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hs : 0 < ∑ j, u j) :
    (∑ j, u j * z j) / (∑ j, u j) ≤
      ((∑ j, (u j * v j * v j + u j * z j)) * (∑ j, u j) -
        (∑ j, u j * v j) * (∑ j, u j * v j)) / (∑ j, u j) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => Real.sqrt (u j)) (fun j => Real.sqrt (u j) * v j)
  simp_rw [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hu _)] at h
  rw [Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← sq]
  field_simp
  nlinarith

private lemma logSumBound : ∀ (n : ℕ) (w : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (t : ℝ),
    (∀ j, 0 ≤ w j) → (∃ j, 0 < w j) → (∀ j, ContDiff ℝ 2 (φ j)) →
    (∑ j : Fin n, w j * Real.exp (φ j t) * deriv (deriv (φ j)) t) /
    (∑ j : Fin n, w j * Real.exp (φ j t)) ≤ deriv (deriv (logSumExp n w φ)) t ∧
    ((∀ j s, 0 ≤ deriv (deriv (φ j)) s) → ConvexOn ℝ Set.univ (logSumExp n w φ)) := by
  intro n w φ t hw hwpos hφ
  let u (j : Fin n) (x : ℝ) := w j * Real.exp (φ j x)
  let v (j : Fin n) := deriv (φ j)
  let z (j : Fin n) := deriv (v j)
  let S (x : ℝ) := ∑ j, u j x
  let D (x : ℝ) := ∑ j, u j x * v j x
  let E (x : ℝ) := ∑ j, (u j x * v j x * v j x + u j x * z j x)
  have hu (j : Fin n) (x : ℝ) : 0 ≤ u j x := mul_nonneg (hw j) (Real.exp_pos _).le
  have hs (x : ℝ) : 0 < S x := by
    obtain ⟨j, hj⟩ := hwpos
    exact Finset.sum_pos' (fun i _ => hu i x)
      ⟨j, Finset.mem_univ _, mul_pos hj (Real.exp_pos _)⟩
  have du (j : Fin n) (x : ℝ) : HasDerivAt (u j) (u j x * v j x) x := by
    unfold u v
    rw [mul_assoc]
    exact (((hφ j).differentiable (by norm_num) x).hasDerivAt.exp).const_mul _
  have dv (j : Fin n) (x : ℝ) : HasDerivAt (v j) (z j x) x := by
    have h : ContDiff ℝ 1 (v j) := (hφ j).deriv' (n := 1)
    exact (h.differentiable one_ne_zero x).hasDerivAt
  have dS (x : ℝ) : HasDerivAt S (D x) x :=
    HasDerivAt.fun_sum (A := u) (fun j _ => du j x)
  have dD (x : ℝ) : HasDerivAt D (E x) x :=
    HasDerivAt.fun_sum (A := fun j y => u j y * v j y)
      (fun j _ => (du j x).fun_mul (dv j x))
  have df (x : ℝ) : HasDerivAt (logSumExp n w φ) (D x / S x) x :=
    (dS x).log (hs x).ne'
  have ddf (x : ℝ) : HasDerivAt (deriv (logSumExp n w φ))
      ((E x * S x - D x * D x) / S x ^ 2) x := by
    rw [show deriv (logSumExp n w φ) = fun y => D y / S y from funext fun y => (df y).deriv]
    exact (dD x).fun_div (dS x) (hs x).ne'
  have bound (x : ℝ) : (∑ j, u j x * z j x) / S x ≤ deriv (deriv (logSumExp n w φ)) x := by
    rw [(ddf x).deriv]
    exact varianceBound (fun j => u j x) (fun j => v j x) (fun j => z j x)
      (fun j => hu j x) (hs x)
  refine ⟨bound t, fun hz => convexOn_univ_of_deriv2_nonneg
    (fun x => (df x).differentiableAt) (fun x => (ddf x).differentiableAt) ?_⟩
  intro x
  exact le_trans (div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hu j x) (hz j x))
    (hs x).le) (bound x)

private lemma kawJensen : ∀ (n : ℕ) (k1 k2 : ℝ) (w a : Fin n → ℝ),
    0 < k1 → k1 ≤ k2 → (∀ j, 0 ≤ w j) → (∑ j : Fin n, w j) = 1 → (∀ j, 0 ≤ a j) →
    (∑ j : Fin n, w j * a j ^ ((2 : ℝ) / k2)) ^ k2 ≤
    (∑ j : Fin n, w j * a j ^ ((2 : ℝ) / k1)) ^ k1 := by
  intro n k₁ k₂ w a h₁ h₁₂ hw hs ha
  have h₂ := h₁.trans_le h₁₂
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w
    (fun j => a j ^ (2 / k₂)) (fun j _ => hw j) hs
    (fun j _ => Real.rpow_nonneg (ha j) _) ((one_le_div h₁).2 h₁₂)
  have he (j : Fin n) : (a j ^ (2 / k₂)) ^ (k₂ / k₁) = a j ^ (2 / k₁) := by
    rw [← Real.rpow_mul (ha j)]
    congr 1
    field_simp
  simp_rw [he] at h
  have hn : 0 ≤ ∑ j, w j * a j ^ (2 / k₂) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (ha j) _)
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hn _) h h₁.le
  rwa [← Real.rpow_mul hn, div_mul_cancel₀ _ h₁.ne'] at h'

end

theorem OMA.solution : type_of% @OMA.S_mo_245767.main := by
  exact ⟨curvature, cuspArea, cuspLimit, logGrowth, kawProperties, logSumBound, kawJensen⟩
