import OMAStatements.S_mo_496065

-- Problem: Upper bounds for Gegenbauer functions of non-integer degree
-- Upstream: formal-conjectures statements/mo-496065.lean:0 (declaration OMA.S_mo_496065.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Set Filter Polynomial FormalMultilinearSeries
open scoped Topology ENNReal BigOperators

namespace GegenbauerBound

-- The defining power series gives both the normalization and the hypergeometric ODE.
noncomputable abbrev hgCoeff := @ordinaryHypergeometricCoefficient ℝ _

lemma hg_radius (a b c : ℝ) : 1 ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
  by_cases h : ∀ n : ℕ, (n : ℝ) ≠ -a ∧ (n : ℝ) ≠ -b ∧ (n : ℝ) ≠ -c
  · rw [ordinaryHypergeometricSeries_radius_eq_one ℝ a b c h]
  have h' : ∃ n : ℕ, (n : ℝ) = -a ∨ (n : ℝ) = -b ∨ (n : ℝ) = -c := by
    by_contra! h'
    exact h (fun n => by tauto)
  obtain ⟨n, h | h | h⟩ := h'
  · have : a = -(n : ℝ) := by linarith
    rw [this, ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  · have : b = -(n : ℝ) := by linarith
    rw [this, ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact le_top
  · have : c = -(n : ℝ) := by linarith
    rw [this, ordinaryHypergeometric_radius_top_of_neg_nat₃]
    exact le_top

lemma hg_hasSum (a b c x : ℝ) (hx : |x| < 1) :
    HasSum (fun n => hgCoeff a b c n * x ^ n) (ordinaryHypergeometric a b c x) := by
  refine ((ordinaryHypergeometricSeries ℝ a b c).hasSum ?_).congr_fun ?_
  · rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_one.mpr hx).trans_le (hg_radius a b c)
  · intro n
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

lemma hg_coeff_succ (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    ((n : ℝ) + 1) * hgCoeff a b c (n+1) =
      (a+n) * (b+n) / (c+n) * hgCoeff a b c n := by
  have hc' : 0 < c + (n : ℝ) := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : 0 < (ascPochhammer ℝ n).eval c := ascPochhammer_pos _ _ hc
  unfold hgCoeff ordinaryHypergeometricCoefficient
  simp only [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

lemma poch_shift (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n+1)).eval a = a * (ascPochhammer ℝ n).eval (a+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]
    push_cast
    ring

lemma hg_coeff_succ_cancel (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    ((n : ℝ) + 1) * hgCoeff a b c (n+1) = a*b/c * hgCoeff (a+1) (b+1) (c+1) n := by
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : 0 < (ascPochhammer ℝ n).eval (c+1) := ascPochhammer_pos _ _ (by positivity)
  unfold hgCoeff ordinaryHypergeometricCoefficient
  simp only [poch_shift, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

lemma hg_endpoint (l v : ℝ) : OMA.S_mo_496065.gegenbauer l v 1 = 1 := by
  simp [OMA.S_mo_496065.gegenbauer]

lemma ofScalars_hasDerivAt (d : ℕ → ℝ) {x : ℝ}
    (hx : ‖x‖ₑ < (ofScalars ℝ d).radius) :
    HasDerivAt (ofScalarsSum d) (∑' n : ℕ, ((n : ℝ)+1) * d (n+1) * x^n) x := by
  let p := ofScalars ℝ d
  have h := (FormalMultilinearSeries.hasFDerivAt_sum (p := p) hx).hasDerivAt
  have hs := p.derivSeries.hasSum (x := x) (by
    rw [Metric.mem_eball, edist_zero_right]
    exact hx.trans_le p.radius_le_radius_derivSeries)
  have hmap := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum hs
  have hval : HasSum (fun n : ℕ => ((n : ℝ)+1) * d (n+1) * x^n)
      (p.derivSeries.sum x 1) := by
    refine hmap.congr_fun fun n => ?_
    simp only [ContinuousLinearMap.apply_apply, apply_eq_pow_smul_coeff, _root_.smul_apply,
      derivSeries_coeff_one, smul_eq_mul, Nat.cast_succ, nsmul_eq_mul]
    rw [show p.coeff (n+1) = d (n+1) by
      change ofScalars ℝ d (n+1) (fun _ => (1 : ℝ)) = d (n+1)
      rw [ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]]
    ring
  rwa [hval.tsum_eq]

lemma hg_deriv (a b c x : ℝ) (hc : 0 < c) (hx : |x| < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      (a*b/c * ordinaryHypergeometric (a+1) (b+1) (c+1) x) x := by
  have h := ofScalars_hasDerivAt (hgCoeff a b c) (x := x) (by
    change ‖x‖ₑ < (ordinaryHypergeometricSeries ℝ a b c).radius
    rw [Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_one.mpr hx).trans_le (hg_radius a b c))
  change HasDerivAt (ordinaryHypergeometric a b c) _ x at h
  have hs := (hg_hasSum (a+1) (b+1) (c+1) x hx).mul_left (a*b/c)
  convert h using 1
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro n
  rw [hg_coeff_succ_cancel a b c hc]
  ring

noncomputable def hgD (a b c x : ℝ) := a*b/c * ordinaryHypergeometric (a+1) (b+1) (c+1) x

lemma hgD_hasSum (a b c x : ℝ) (hc : 0 < c) (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ)+1) * hgCoeff a b c (n+1) * x^n) (hgD a b c x) := by
  refine ((hg_hasSum (a+1) (b+1) (c+1) x hx).mul_left (a*b/c)).congr_fun fun n => ?_
  rw [hg_coeff_succ_cancel a b c hc]
  ring

lemma hgD_deriv (a b c x : ℝ) (hc : 0 < c) (hx : |x| < 1) :
    HasDerivAt (hgD a b c) (a*b/c * hgD (a+1) (b+1) (c+1) x) x :=
  (hg_deriv (a+1) (b+1) (c+1) x (by positivity) hx).const_mul _

lemma hasSum_pow_shift {f g : ℕ → ℝ} {x y : ℝ} (h : HasSum (fun n => f n*x^n) y)
    (hg0 : g 0 = 0) (hg : ∀ n, g (n+1) = f n) :
    HasSum (fun n => g n*x^n) (x*y) := by
  have hs := (h.mul_left x).congr_fun (g := fun n : ℕ => g (n+1)*x^(n+1)) (fun n => by
    rw [hg, pow_succ]
    ring)
  simpa [hg0] using (hasSum_nat_add_iff (f := fun n : ℕ => g n*x^n) 1).mp hs

lemma hg_ode (a b c x : ℝ) (hc : 0 < c) (hx : |x| < 1) :
    x * (1-x) * (a*b/c * hgD (a+1) (b+1) (c+1) x) +
      (c-(a+b+1)*x) * hgD a b c x - a*b*ordinaryHypergeometric a b c x = 0 := by
  let A := hgCoeff a b c
  let B : ℕ → ℝ := fun n => ((n : ℝ)+1) * A (n+1)
  let D : ℕ → ℝ := fun n => ((n : ℝ)+1) * B (n+1)
  have hA := hg_hasSum a b c x hx
  have hB : HasSum (fun n => B n*x^n) (hgD a b c x) := hgD_hasSum a b c x hc hx
  have hD : HasSum (fun n => D n*x^n) (a*b/c * hgD (a+1) (b+1) (c+1) x) := by
    refine ((hgD_hasSum (a+1) (b+1) (c+1) x (by positivity) hx).mul_left (a*b/c)).congr_fun fun n => ?_
    dsimp [D, B, A]
    rw [hg_coeff_succ_cancel a b c hc (n+1)]
    ring
  have hD1 : HasSum (fun n : ℕ => (n : ℝ)*B n*x^n) (x*(a*b/c * hgD (a+1) (b+1) (c+1) x)) :=
    hasSum_pow_shift hD (by simp) (by intro n; simp [D])
  have hD2 : HasSum (fun n : ℕ => (n : ℝ)*((n : ℝ)-1)*A n*x^n)
      (x*(x*(a*b/c * hgD (a+1) (b+1) (c+1) x))) :=
    hasSum_pow_shift hD1 (by simp) (by intro n; push_cast; dsimp [B]; ring)
  have hB1 : HasSum (fun n : ℕ => (n : ℝ)*A n*x^n) (x*hgD a b c x) :=
    hasSum_pow_shift hB (by simp) (by intro n; simp [B])
  have heq (n : ℕ) : (n : ℝ)*B n*x^n + c*(B n*x^n) =
      (n : ℝ)*((n : ℝ)-1)*A n*x^n + (a+b+1)*((n : ℝ)*A n*x^n) + (a*b)*(A n*x^n) := by
    have he : ((n : ℝ)+c) * B n = (a+n)*(b+n)*A n := by
      dsimp [B, A]
      rw [hg_coeff_succ a b c hc]
      have : c + (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    linear_combination x^n * he
  have he' := ((hD1.add (hB.mul_left c)).congr_fun (fun n => (heq n).symm)).unique
    ((hD2.add (hB1.mul_left (a+b+1))).add (hA.mul_left (a*b)))
  linarith only [he']

lemma coeff_zero (a b c : ℝ) : hgCoeff a b c 0 = 1 := by simp [hgCoeff, ordinaryHypergeometricCoefficient]

lemma coeff_one (a b c : ℝ) (hc : 0 < c) : hgCoeff a b c 1 = a*b/c := by
  simpa [coeff_zero] using hg_coeff_succ a b c hc 0

-- The low degrees can be handled directly from the coefficients.
lemma hg_small_degree (l v t : ℝ) (hl : 0 ≤ l) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) : ordinaryHypergeometric (-v) (2*l+v) (l+1/2) t ≤ 1 := by
  let A := hgCoeff (-v) (2*l+v) (l+1/2)
  have hc : 0 < l+1/2 := by positivity
  have hA (n : ℕ) : A (n+1) ≤ 0 := by
    induction n with
    | zero =>
      change hgCoeff (-v) (2*l+v) (l+1/2) 1 ≤ 0
      rw [coeff_one _ _ _ hc]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) hc.le
    | succ n ih =>
      have he := hg_coeff_succ (-v) (2*l+v) (l+1/2) hc (n+1)
      change ((↑(n+1 : ℕ) : ℝ) + 1) * A (n+1+1) = _ * A (n+1) at he
      have hs : 0 ≤ (-v+(↑(n+1 : ℕ) : ℝ)) * (2*l+v+(↑(n+1 : ℕ) : ℝ)) /
          (l+1/2+(↑(n+1 : ℕ) : ℝ)) := by
        apply div_nonneg (mul_nonneg ?_ (by positivity)) (by positivity)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact nonpos_of_mul_nonpos_right (he ▸ mul_nonpos_of_nonneg_of_nonpos hs ih) (by positivity)
  have hs := hg_hasSum (-v) (2*l+v) (l+1/2) t (by rwa [abs_of_nonneg ht])
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, coeff_zero, pow_zero, mul_one, add_le_iff_nonpos_right]
  exact tsum_nonpos fun n => mul_nonpos_of_nonpos_of_nonneg (hA n) (pow_nonneg ht _)

lemma hg_degree_two (l t : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t) (ht' : t < 1) :
    ordinaryHypergeometric (-2 : ℝ) (2*l+2) (l+1/2) t ≤ 1 := by
  let A := hgCoeff (-2) (2*l+2) (l+1/2)
  have hc : 0 < l+1/2 := by positivity
  have hA1 : A 1 ≤ 0 := by
    rw [show A 1 = (-2)*(2*l+2)/(l+1/2) from coeff_one _ _ _ hc]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hc.le
  have he := hg_coeff_succ (-2) (2*l+2) (l+1/2) hc 1
  simp only [Nat.cast_one] at he
  change ((1 : ℝ)+1) * A 2 = ((-2 : ℝ)+1)*(2*l+2+1)/(l+1/2+1) * A 1 at he
  have hr : ((-2 : ℝ)+1)*(2*l+2+1)/(l+1/2+1) = -2 := by
    have : l + 1 / 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hA2 : A 2 = -A 1 := by rw [hr] at he; linarith
  have hAz (n : ℕ) : A (n+3) = 0 := by
    have h := ordinaryHypergeometricSeries_eq_zero_of_neg_nat (-2 : ℝ) (2*l+2) (l+1/2)
      (𝔸 := ℝ) (n := n+3) (k := 2) (by norm_num) (by omega)
    have h' := congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin (n+3) => ℝ) ℝ =>
      f (fun _ => 1)) h
    change ((ordinaryHypergeometricSeries ℝ (-2 : ℝ) (2*l+2) (l+1/2) (n+3)) (fun _ => (1 : ℝ))) =
      (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (n+3) => ℝ) ℝ) (fun _ => (1 : ℝ)) at h'
    rw [ordinaryHypergeometricSeries_apply_eq, one_pow, smul_eq_mul, mul_one, _root_.zero_apply] at h'
    exact h'
  have hs : HasSum (fun n => A n * t^n) (ordinaryHypergeometric (-2 : ℝ) (2*l+2) (l+1/2) t) :=
    hg_hasSum _ _ _ _ (by rwa [abs_of_nonneg ht])
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 3]
  simp only [hAz, zero_mul, tsum_zero, add_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, pow_zero, pow_one, mul_one, zero_add, show A 0 = 1 from coeff_zero _ _ _, hA2]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hA1 (mul_nonneg ht (sub_nonneg.mpr ht'.le))]

end GegenbauerBound

open Set Filter MeasureTheory
open scoped Topology Interval Real

namespace GegenbauerBound

lemma continuousOn_slice {s t : Set ℝ} {F : ℝ → ℝ → ℝ}
    (h : ContinuousOn (Function.uncurry F) (s ×ˢ t)) {x : ℝ} (hx : x ∈ s) :
    ContinuousOn (F x) t :=
  h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hu => ⟨hx, hu⟩)

-- Differentiate a weighted integral using compactness and domination by the weight.
lemma weighted_integral_deriv {a b t : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) {f d : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (hs' : IsCompact s)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Icc a b))
    (hd : ContinuousOn (Function.uncurry d) (s ×ˢ Icc a b))
    (hd' : ∀ u ∈ Ioo a b, ∀ x ∈ s, HasDerivAt (fun x => f x u) (d x u) x) :
    HasDerivAt (fun x => ∫ u in a..b, f x u * w u) (∫ u in a..b, d t u * w u) t := by
  have hfi (x : ℝ) (hx : x ∈ s) : IntervalIntegrable (fun u => f x u * w u) volume a b :=
    hw.continuousOn_mul (by rw [uIcc_of_le hab]; exact continuousOn_slice hf hx)
  have hdi : IntervalIntegrable (fun u => d t u * w u) volume a b :=
    hw.continuousOn_mul (by rw [uIcc_of_le hab]; exact continuousOn_slice hd (mem_of_mem_nhds hs))
  obtain ⟨B, hB⟩ := (hs'.prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ uIoc a b → u ∈ Ioo a b := by
    filter_upwards [(volume : Measure ℝ).ae_ne b] with u hu hab'
    rw [uIoc_of_le hab] at hab'
    exact ⟨hab'.1, lt_of_le_of_ne hab'.2 hu⟩
  have hmeas {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
      AEStronglyMeasurable g (volume.restrict (uIoc a b)) :=
    (intervalIntegrable_iff.mp hg).aestronglyMeasurable
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x u => f x u * w u) (F' := fun x u => d x u * w u)
    (bound := fun u => B * ‖w u‖) hs ((show ∀ᶠ x in 𝓝 t, x ∈ s from hs).mono fun x hx => hmeas (hfi x hx))
    (hfi t (mem_of_mem_nhds hs)) (hmeas hdi) ?_ (hw.norm.const_mul B) ?_).2
  · filter_upwards [hae] with u hu hab' x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB (x,u) ⟨hx, ⟨(hu hab').1.le, (hu hab').2.le⟩⟩) (norm_nonneg _)
  · filter_upwards [hae] with u hu hab' x hx
    exact (hd' u (hu hab') x hx).mul_const _

noncomputable def zLine (t u : ℝ) : ℂ := (t : ℂ) + (u : ℂ)*Complex.I

@[simp] lemma zLine_re (t u : ℝ) : (zLine t u).re = t := by simp [zLine]
@[simp] lemma zLine_im (t u : ℝ) : (zLine t u).im = u := by simp [zLine]

lemma zLine_mem (t u : ℝ) (hu : 0 < u) : zLine t u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; simp [hu.ne']

lemma upper_continuous_cpow (p : ℝ) (hp : 0 < p) :
    ContinuousOn (fun z : ℂ => z ^ (p : ℂ)) {z | 0 ≤ z.im} := by
  intro z hz
  by_cases h₀ : z = 0
  · subst z
    apply ContinuousAt.continuousWithinAt
    have h := Complex.continuousAt_cpow_zero_of_re_pos (z := (p : ℂ)) (by simpa using hp)
    exact h.comp (f := fun w : ℂ => (w, (p : ℂ))) (by fun_prop)
  by_cases hs : z ∈ Complex.slitPlane
  · exact (continuousAt_cpow_const hs).continuousWithinAt
  have hneg : z.re < 0 := by
    rw [Complex.mem_slitPlane_iff, not_or] at hs
    by_contra! h
    have he : z.re = 0 := le_antisymm (not_lt.mp hs.1) h
    exact h₀ (Complex.ext he (by simpa using hs.2))
  have him : z.im = 0 := by rw [Complex.mem_slitPlane_iff, not_or] at hs; simpa using hs.2
  have hlog := Complex.continuousWithinAt_log_of_re_neg_of_im_zero hneg him
  refine (Complex.continuous_exp.continuousAt.comp_continuousWithinAt (hlog.mul_const (p : ℂ))).congr_of_eventuallyEq ?_ ?_
  · have hne : ∀ᶠ z' in 𝓝[{z : ℂ | 0 ≤ z.im}] z, z' ≠ 0 :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds h₀)
    exact hne.mono fun _ h => (Complex.cpow_def_of_ne_zero h _)
  · exact (Complex.cpow_def_of_ne_zero h₀ _)

lemma zLine_continuous_cpow {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun q : ℝ × ℝ => zLine q.1 q.2 ^ (p : ℂ)) (univ ×ˢ Ici 0) :=
  (upper_continuous_cpow p hp).comp (by unfold zLine; fun_prop) (fun _ h => by simpa using h.2)

lemma real_cpow_deriv {f : ℝ → ℂ} {f' : ℂ} {t p : ℝ}
    (h : HasDerivAt f f' t) (hf : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun x => f x ^ (p : ℂ)) ((p : ℂ) * f t ^ ((p-1 : ℝ) : ℂ) * f') t := by
  have hc := (Complex.hasStrictDerivAt_cpow_const (c := (p : ℂ)) hf).hasDerivAt
  have hc' := (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc'

lemma zLine_deriv_t {u t p : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x => (zLine x u ^ (p : ℂ)).re) (p * (zLine t u ^ ((p-1 : ℝ) : ℂ)).re) t := by
  have h : HasDerivAt (fun x => zLine x u) (1 : ℂ) t := by
    simpa [zLine] using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((u : ℂ)*Complex.I)
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (real_cpow_deriv h (zLine_mem t u hu) (p := p))
  simpa [Function.comp_def, Complex.mul_re] using hc

lemma zLine_deriv_u {u t p : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x => (zLine t x ^ (p : ℂ)).im) (p * (zLine t u ^ ((p-1 : ℝ) : ℂ)).re) u := by
  have h : HasDerivAt (fun x => zLine t x) Complex.I u := by
    simpa [zLine] using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).const_add (t : ℂ)
  have hc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (real_cpow_deriv h (zLine_mem t u hu) (p := p))
  simpa [Function.comp_def, Complex.mul_re, Complex.mul_im] using hc

-- The classical Laplace average in cotangent coordinates; see DLMF 18.10.4.
-- https://dlmf.nist.gov/18.10.E4
noncomputable def lapWeight (l u : ℝ) := (1-u^2) ^ (l-1)

lemma lapWeight_nonneg (l : ℝ) {u : ℝ} (hu : u ∈ Icc 0 1) : 0 ≤ lapWeight l u :=
  Real.rpow_nonneg (by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]) _

lemma lapWeight_int (l : ℝ) (hl : 0 < l) : IntervalIntegrable (lapWeight l) volume 0 1 := by
  have ha : IntervalIntegrable (fun x : ℝ => x ^ (l-1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hb : IntervalIntegrable (fun u : ℝ => (1-u) ^ (l-1)) volume 0 1 := by
    simpa using (ha.comp_sub_left 1).symm
  refine (hb.continuousOn_mul (g := fun u : ℝ => (1+u)^(l-1)) ?_).congr ?_
  · rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.add continuousOn_id).rpow_const (fun u hu => Or.inl (by change 1+u ≠ 0; linarith [hu.1]))
  · rw [uIoc_of_le zero_le_one]
    intro u hu
    rw [lapWeight, show 1-u^2 = (1+u)*(1-u) by ring, Real.mul_rpow (by linarith [hu.1]) (by linarith [hu.2])]

noncomputable def lapN (l : ℝ) := ∫ u in (0 : ℝ)..1, lapWeight l u

lemma lapN_pos (l : ℝ) (hl : 0 < l) : 0 < lapN l := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (lapWeight_int l hl) _ zero_lt_one
  intro u hu
  exact Real.rpow_pos_of_pos (by nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2)]) _

noncomputable def lapP (l p t : ℝ) := ∫ u in (0 : ℝ)..1, (zLine t u ^ (p : ℂ)).re * lapWeight l u

lemma lapP_int (l p t : ℝ) (hl : 0 < l) (hp : 0 < p) :
    IntervalIntegrable (fun u => (zLine t u ^ (p : ℂ)).re * lapWeight l u) volume 0 1 := by
  apply (lapWeight_int l hl).continuousOn_mul
  rw [uIcc_of_le zero_le_one]
  refine continuousOn_slice (F := fun x u => (zLine x u ^ (p : ℂ)).re) (s := (univ : Set ℝ)) ?_ (mem_univ t)
  exact (Complex.continuous_re.comp_continuousOn (zLine_continuous_cpow hp)).mono
    (fun _ h => ⟨h.1, h.2.1⟩)

lemma lapP_deriv (l p t : ℝ) (hl : 0 < l) (hp : 1 < p) :
    HasDerivAt (lapP l p) (p * lapP l (p-1) t) t := by
  have hs : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hc (r : ℝ) (hr : 0 < r) : ContinuousOn (fun q : ℝ × ℝ => (zLine q.1 q.2 ^ (r : ℂ)).re)
      (Icc (t-1) (t+1) ×ˢ Icc 0 1) :=
    (Complex.continuous_re.comp_continuousOn (zLine_continuous_cpow hr)).mono (fun _ h => ⟨mem_univ _, h.2.1⟩)
  have h := weighted_integral_deriv zero_le_one (lapWeight_int l hl) hs isCompact_Icc
    (f := fun t u => (zLine t u ^ (p : ℂ)).re)
    (d := fun t u => p * (zLine t u ^ ((p-1 : ℝ) : ℂ)).re)
    (hc p (by linarith)) (continuousOn_const.mul (hc (p-1) (by linarith)))
    (fun u hu x _ => zLine_deriv_t (t := x) hu.1)
  simp only [mul_assoc, intervalIntegral.integral_const_mul] at h
  exact h

noncomputable def flatL (l v t y d dd : ℝ) :=
  (1+t^2)*dd - 2*(v+l-1)*t*d + v*(v+2*l-1)*y

lemma cpow_step {z : ℂ} (h : z ≠ 0) (p : ℝ) : z * z ^ ((p-1 : ℝ) : ℂ) = z ^ (p : ℂ) := by
  rw [show (p : ℂ) = 1 + ((p-1 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_add _ _ h, Complex.cpow_one]

lemma lap_alg (l v t u : ℝ) (hu : 0 < u) :
    flatL l v t ((zLine t u ^ (v : ℂ)).re) (v * (zLine t u ^ ((v-1 : ℝ) : ℂ)).re)
      (v * ((v-1) * (zLine t u ^ ((v-2 : ℝ) : ℂ)).re)) =
      v * ((v-1)*(1-u^2)*(zLine t u ^ ((v-2 : ℝ) : ℂ)).re -
          2*l*u*(zLine t u ^ ((v-1 : ℝ) : ℂ)).im) := by
  have hz := Complex.slitPlane_ne_zero (zLine_mem t u hu)
  have h1 := cpow_step hz v
  have h2 := cpow_step hz (v-1)
  rw [show v - 1 - 1 = v-2 by ring] at h2
  rw [← h1, ← h2]
  simp only [flatL, Complex.mul_re, Complex.mul_im, zLine_re, zLine_im]
  ring

lemma lap_boundary (v t : ℝ) (hv : 1 < v) :
    - (zLine t 0 ^ ((v-1 : ℝ) : ℂ)).im = Real.sin (Real.pi * v) * (max (-t) 0) ^ (v-1) := by
  have hz : zLine t 0 = (t : ℂ) := by simp [zLine]
  rw [hz]
  by_cases ht : 0 ≤ t
  · rw [← Complex.ofReal_cpow ht, max_eq_right (by linarith), Real.zero_rpow (by linarith : v-1 ≠ 0)]
    simp
  · rw [Complex.cpow_ofReal, Complex.arg_ofReal_of_neg (lt_of_not_ge ht), max_eq_left (by linarith),
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge ht)]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [show Real.pi * (v-1) = Real.pi*v-Real.pi by ring, Real.sin_sub_pi]
    ring

-- The differential operator on the Laplace integral produces a boundary term at u = 0.
lemma lapP_ode (l v t : ℝ) (hl : 0 < l) (hv : 2 < v) :
    flatL l v t (lapP l v t) (v * lapP l (v-1) t) (v*((v-1)*lapP l (v-2) t)) =
      v * (Real.sin (Real.pi*v) * (max (-t) 0) ^ (v-1)) := by
  let q : ℝ → ℝ := fun u => (1-u^2)^l * (zLine t u ^ ((v-1 : ℝ) : ℂ)).im
  let g : ℝ → ℝ := fun u => ((v-1)*(1-u^2)*(zLine t u ^ ((v-2 : ℝ) : ℂ)).re -
    2*l*u*(zLine t u ^ ((v-1 : ℝ) : ℂ)).im) * lapWeight l u
  have hc (p : ℝ) (hp : 0 < p) : ContinuousOn (fun u => zLine t u ^ (p : ℂ)) (Icc 0 1) :=
    (zLine_continuous_cpow hp).comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨mem_univ _, hu.1⟩)
  have hpow (u : ℝ) (hu : u ∈ Ioo 0 1) : 0 < 1-u^2 := by
    nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2)]
  have hq : ContinuousOn q (Icc 0 1) := by
    refine (ContinuousOn.rpow_const (f := fun u : ℝ => 1-u^2) (by fun_prop) (fun _ _ => Or.inr hl.le)).mul ?_
    exact Complex.continuous_im.comp_continuousOn (hc _ (by linarith))
  have hg : IntervalIntegrable g volume 0 1 := by
    apply (lapWeight_int l hl).continuousOn_mul
    rw [uIcc_of_le zero_le_one]
    exact (show ContinuousOn (fun u : ℝ => (v-1)*(1-u^2)) (Icc 0 1) by fun_prop).mul
      (Complex.continuous_re.comp_continuousOn (hc _ (by linarith))) |>.sub
      ((show ContinuousOn (fun u : ℝ => 2*l*u) (Icc 0 1) by fun_prop).mul
       (Complex.continuous_im.comp_continuousOn (hc _ (by linarith))))
  have hqd (u : ℝ) (hu : u ∈ Ioo 0 1) : HasDerivAt q (g u) u := by
    have ha : HasDerivAt (fun u : ℝ => 1-u^2) (-2*u) u := by
      have h : HasDerivAt (fun u : ℝ => u^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
      simpa only [neg_mul] using h.const_sub 1
    have hb := (Real.hasDerivAt_rpow_const (p := l) (Or.inl (hpow u hu).ne')).comp u ha
    have hd : HasDerivAt q
        (l * (1-u^2)^(l-1) * (-2*u) * (zLine t u ^ ((v-1 : ℝ) : ℂ)).im +
          (1-u^2)^l * ((v-1) * (zLine t u ^ ((v-1-1 : ℝ) : ℂ)).re)) u :=
      hb.mul (zLine_deriv_u (t := t) (p := v-1) hu.1)
    convert hd using 1
    have hh := Real.rpow_add_one (hpow u hu).ne' (l-1)
    rw [sub_add_cancel] at hh
    rw [show v - 1 - 1 = v-2 by ring, hh]
    unfold g lapWeight
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hq hqd hg
  have hbound : q 1 - q 0 = Real.sin (Real.pi*v) * (max (-t) 0)^(v-1) := by
    simpa [q, Real.zero_rpow hl.ne'] using lap_boundary v t (by linarith)
  have hi (r : ℝ) (hr : 0 < r) := lapP_int l r t hl hr
  have he : flatL l v t (lapP l v t) (v * lapP l (v-1) t) (v*((v-1)*lapP l (v-2) t)) = ∫ u in (0 : ℝ)..1, v * g u := by
    unfold flatL
    rw [show (1+t^2)*(v*((v-1)*lapP l (v-2) t)) = ((1+t^2)*v*(v-1))*lapP l (v-2) t by ring,
      show 2*(v+l-1)*t*(v*lapP l (v-1) t) = (2*(v+l-1)*t*v)*lapP l (v-1) t by ring]
    simp only [lapP]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub ((hi (v-2) (by linarith)).const_mul _) ((hi (v-1) (by linarith)).const_mul _),
      ← intervalIntegral.integral_add (((hi (v-2) (by linarith)).const_mul _).sub ((hi (v-1) (by linarith)).const_mul _)) ((hi v (by linarith)).const_mul _)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [uIoc_of_le zero_le_one] at hu
    exact by
      dsimp [g]
      have h := lap_alg l v t u hu.1
      unfold flatL at h
      linear_combination lapWeight l u * h
  rw [he, intervalIntegral.integral_const_mul, hFTC, hbound]

-- The real correction cancels that boundary term and is supported on the left half.
noncomputable def cutWeight (l u : ℝ) := (1+u^2)^(l-1)
noncomputable def cutH (l p t : ℝ) := ∫ u in (0 : ℝ)..max t 0, (t-u)^p * cutWeight l u

lemma cutWeight_cont (l : ℝ) : Continuous (cutWeight l) := by
  apply Continuous.rpow_const (f := fun u : ℝ => 1+u^2) (by fun_prop)
  exact fun u => Or.inl (by positivity)

lemma cutH_nonneg (l p t : ℝ) : 0 ≤ cutH l p t := by
  by_cases ht : t ≤ 0
  · simp [cutH, max_eq_right ht]
  · rw [cutH, max_eq_left (le_of_not_ge ht)]
    exact intervalIntegral.integral_nonneg (le_of_not_ge ht) fun u hu =>
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _) (Real.rpow_nonneg (by positivity) _)

lemma posPart_pow_deriv (p u t : ℝ) (hp : 1 < p) :
    HasDerivAt (fun x : ℝ => (max (x-u) 0)^p) (p * (max (t-u) 0)^(p-1)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inr hp.le)).comp t ((hasDerivAt_id t).sub_const u)
  have hzero : (0 : ℝ)^(p-1) = 0 := Real.zero_rpow (by linarith)
  have hp0 : p ≠ 0 := by linarith
  rcases lt_trichotomy t u with hlt | he | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), hzero, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    simp [max_eq_right (sub_nonpos.mpr (le_of_lt (show x < u from hx))), Real.zero_rpow hp0]
  · subst t
    simp only [sub_self, max_self, hzero, mul_zero]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := u)]
    apply HasDerivWithinAt.union
    · refine ((hasDerivAt_const u (0 : ℝ)).hasDerivWithinAt (s := Iic u)).congr ?_ ?_
      · intro x hx
        simp [max_eq_right (sub_nonpos.mpr (show x ≤ u from hx)), Real.zero_rpow hp0]
      · simp [Real.zero_rpow hp0]
    · have h' : HasDerivAt (fun x : ℝ => (x-u)^p) 0 u := by simpa [Function.comp_def, hzero] using h
      refine (h'.hasDerivWithinAt (s := Ici u)).congr ?_ ?_
      · intro x hx
        rw [max_eq_left (sub_nonneg.mpr (show u ≤ x from hx))]
      · simp
  · rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    refine (show HasDerivAt (fun x : ℝ => (x-u)^p) (p*(t-u)^(p-1)) t from by simpa [Function.comp_def] using h).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt (show u < x from hx)))]

lemma cutH_fixed (l p t U : ℝ) (hp : 0 < p) (hU : max t 0 ≤ U) :
    cutH l p t = ∫ u in (0 : ℝ)..U, (max (t-u) 0)^p * cutWeight l u := by
  have hc : Continuous (fun u : ℝ => (max (t-u) 0)^p * cutWeight l u) :=
    ((show Continuous (fun u : ℝ => max (t-u) 0) by fun_prop).rpow_const (fun _ => Or.inr hp.le)).mul (cutWeight_cont l)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (max t 0)) (hc.intervalIntegrable (max t 0) U)]
  have htail : ∫ u in max t 0..U, max (t-u) 0 ^ p * cutWeight l u = 0 := by
    calc
      _ = (∫ _ in max t 0..U, (0 : ℝ)) := ?_
      _ = 0 := by simp
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hU]
    intro u hu
    simp [max_eq_right (sub_nonpos.mpr ((le_max_left _ _).trans hu.1)), Real.zero_rpow hp.ne']
  rw [htail, add_zero, cutH]
  by_cases ht : t ≤ 0
  · simp [max_eq_right ht]
  · rw [max_eq_left (le_of_not_ge ht)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (le_of_not_ge ht)]
    exact fun u hu => by simp only [max_eq_left (sub_nonneg.mpr hu.2)]

lemma cutH_deriv (l p t : ℝ) (hp : 1 < p) : HasDerivAt (cutH l p) (p * cutH l (p-1) t) t := by
  let U := max (t+1) 1
  have hU : 0 ≤ U := zero_le_one.trans (le_max_right _ _)
  let s := Icc (t-1) (t+1)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hcont (k : ℝ) (hk : 0 ≤ k) : Continuous (fun q : ℝ × ℝ => (max (q.1-q.2) 0)^k) :=
    (show Continuous (fun q : ℝ × ℝ => max (q.1-q.2) 0) by fun_prop).rpow_const (fun _ => Or.inr hk)
  have h := weighted_integral_deriv hU ((cutWeight_cont l).intervalIntegrable 0 U) hs isCompact_Icc
    (f := fun x u => (max (x-u) 0)^p) (d := fun x u => p * (max (x-u) 0)^(p-1))
    (hcont p (by linarith)).continuousOn (continuous_const.mul (hcont (p-1) (by linarith))).continuousOn
    (fun u _ x _ => posPart_pow_deriv p u x hp)
  simp only [mul_assoc, intervalIntegral.integral_const_mul] at h
  have hsU (x : ℝ) (hx : x ∈ s) : max x 0 ≤ U := max_le (hx.2.trans (le_max_left _ _)) hU
  rw [← cutH_fixed l (p-1) t U (by linarith) (hsU t (mem_of_mem_nhds hs))] at h
  exact h.congr_of_eventuallyEq ((show ∀ᶠ x in 𝓝 t, x ∈ s from hs).mono fun x hx => cutH_fixed l p x U (by linarith) (hsU x hx))

lemma cut_alg (l v t u : ℝ) (hu : u < t) :
    flatL l v t ((t-u)^v) (v*(t-u)^(v-1)) (v*((v-1)*(t-u)^(v-2))) =
      v * ((v-1)*(1+u^2)*(t-u)^(v-2) - 2*l*u*(t-u)^(v-1)) := by
  have h1 := Real.rpow_add_one (sub_ne_zero.mpr hu.ne') (v-1)
  have h2 := Real.rpow_add_one (sub_ne_zero.mpr hu.ne') (v-2)
  rw [sub_add_cancel] at h1
  rw [show v-2+1 = v-1 by ring] at h2
  rw [h1, h2, flatL]
  ring

lemma cutH_ode (l v t : ℝ) (hv : 2 < v) :
    flatL l v t (cutH l v t) (v*cutH l (v-1) t) (v*((v-1)*cutH l (v-2) t)) =
      v * (max t 0)^(v-1) := by
  by_cases ht : t ≤ 0
  · simp [flatL, cutH, max_eq_right ht, Real.zero_rpow (by linarith : v-1 ≠ 0)]
  have ht' := lt_of_not_ge ht
  have hmax := max_eq_left ht'.le
  let q : ℝ → ℝ := fun u => (t-u)^(v-1) * (1+u^2)^l
  let g : ℝ → ℝ := fun u => (-(v-1)*(1+u^2)*(t-u)^(v-2) + 2*l*u*(t-u)^(v-1)) * cutWeight l u
  have hc (r : ℝ) (hr : 0 ≤ r) : Continuous (fun u : ℝ => (t-u)^r) :=
    (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hr)
  have hcw (r : ℝ) : Continuous (fun u : ℝ => (1+u^2)^r) :=
    (show Continuous (fun u : ℝ => 1+u^2) by fun_prop).rpow_const (fun _ => Or.inl (by positivity))
  have hi (r : ℝ) (hr : 0 ≤ r) : IntervalIntegrable (fun u => (t-u)^r * cutWeight l u) volume 0 t :=
    ((hc r hr).mul (cutWeight_cont l)).intervalIntegrable 0 t
  have hq : Continuous q := (hc _ (by linarith)).mul (hcw l)
  have hg : Continuous g :=
    (((show Continuous (fun u : ℝ => -(v-1)*(1+u^2)) by fun_prop).mul (hc _ (by linarith))).add
      ((show Continuous (fun u : ℝ => 2*l*u) by fun_prop).mul (hc _ (by linarith)))).mul (cutWeight_cont l)
  have hd (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt q (g u) u := by
    have ha : HasDerivAt (fun u : ℝ => 1+u^2) (2*u) u := by simpa using (hasDerivAt_pow 2 u).const_add 1
    have hb := (Real.hasDerivAt_rpow_const (p := l) (x := 1+u^2) (Or.inl (by positivity))).comp u ha
    have hc' := (Real.hasDerivAt_rpow_const (p := v-1) (x := t-u) (Or.inl (sub_ne_zero.mpr hu.2.ne'))).comp u
      ((hasDerivAt_id u).const_sub t)
    have hh := Real.rpow_add_one (x := 1+u^2) (by positivity) (l-1)
    rw [sub_add_cancel] at hh
    have hd' : HasDerivAt q
        ((v-1)*(t-u)^(v-1-1)*(-1)*(1+u^2)^l + (t-u)^(v-1)*(l*(1+u^2)^(l-1)*(2*u))) u :=
      hc'.mul hb
    convert hd' using 1
    rw [show v-1-1 = v-2 by ring, hh]
    unfold g cutWeight
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht'.le hq.continuousOn hd (hg.intervalIntegrable 0 t)
  have hbound : q t-q 0 = -(t^(v-1)) := by simp [q, Real.zero_rpow (by linarith : v-1 ≠ 0)]
  have he : flatL l v t (cutH l v t) (v*cutH l (v-1) t) (v*((v-1)*cutH l (v-2) t)) =
      ∫ u in (0 : ℝ)..t, -v*g u := by
    unfold flatL
    rw [show (1+t^2)*(v*((v-1)*cutH l (v-2) t)) = ((1+t^2)*v*(v-1))*cutH l (v-2) t by ring,
      show 2*(v+l-1)*t*(v*cutH l (v-1) t) = (2*(v+l-1)*t*v)*cutH l (v-1) t by ring]
    simp only [cutH, hmax]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub ((hi (v-2) (by linarith)).const_mul _) ((hi (v-1) (by linarith)).const_mul _),
      ← intervalIntegral.integral_add (((hi (v-2) (by linarith)).const_mul _).sub ((hi (v-1) (by linarith)).const_mul _)) ((hi v (by linarith)).const_mul _)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne t] with u hut hu
    rw [uIoc_of_le ht'.le] at hu
    have h := cut_alg l v t u (lt_of_le_of_ne hu.2 hut)
    unfold flatL at h
    dsimp [g]
    linear_combination cutWeight l u * h
  rw [he, intervalIntegral.integral_const_mul, hFTC, hbound, hmax]
  ring

-- In cotangent coordinates the corrected integral solves the homogeneous equation.
noncomputable def flatV (l v t : ℝ) := (lapP l v t - Real.sin (Real.pi*v)*cutH l v (-t)) / lapN l
noncomputable def flatD (l v t : ℝ) :=
  (v*lapP l (v-1) t + Real.sin (Real.pi*v)*(v*cutH l (v-1) (-t))) / lapN l
noncomputable def flatDD (l v t : ℝ) :=
  (v*((v-1)*lapP l (v-2) t) - Real.sin (Real.pi*v)*(v*((v-1)*cutH l (v-2) (-t)))) / lapN l

lemma flatV_deriv (l v t : ℝ) (hl : 0 < l) (hv : 2 < v) : HasDerivAt (flatV l v) (flatD l v t) t := by
  have hc := (cutH_deriv l v (-t) (by linarith)).comp t (hasDerivAt_neg t)
  have hp := lapP_deriv l v t hl (by linarith)
  convert (hp.sub (hc.const_mul (Real.sin (Real.pi*v)))).div_const (lapN l) using 1 <;> first | rfl | (unfold flatD; ring)

lemma flatD_deriv (l v t : ℝ) (hl : 0 < l) (hv : 2 < v) : HasDerivAt (flatD l v) (flatDD l v t) t := by
  have hc := (cutH_deriv l (v-1) (-t) (by linarith)).comp t (hasDerivAt_neg t)
  have hp := (lapP_deriv l (v-1) t hl (by linarith)).const_mul v
  rw [show v-1-1=v-2 by ring] at hc hp
  convert (hp.add ((hc.const_mul v).const_mul (Real.sin (Real.pi*v)))).div_const (lapN l) using 1 <;> first | rfl | (unfold flatDD; ring)

lemma flatV_ode (l v t : ℝ) (hl : 0 < l) (hv : 2 < v) :
    flatL l v t (flatV l v t) (flatD l v t) (flatDD l v t) = 0 := by
  have hp := lapP_ode l v t hl hv
  have hc := cutH_ode l v (-t) hv
  have hN := (lapN_pos l hl).ne'
  let S := Real.sin (Real.pi*v)
  change flatL l v t ((lapP l v t - S * cutH l v (-t)) / lapN l)
    ((v * lapP l (v-1) t + S * (v * cutH l (v-1) (-t))) / lapN l)
    ((v * ((v-1) * lapP l (v-2) t) - S * (v * ((v-1) * cutH l (v-2) (-t)))) / lapN l) = 0
  change flatL l v t _ _ _ = v * (S * (max (-t) 0) ^ (v-1)) at hp
  unfold flatL at *
  field_simp
  linear_combination hp - S * hc

end GegenbauerBound

open Set Filter MeasureTheory
open scoped Topology Interval Real

namespace GegenbauerBound

-- Transfer the hypergeometric and cotangent equations to the same angular variable.
noncomputable def aarg (x : ℝ) := (1-Real.cos x)/2
noncomputable def aF (l v x : ℝ) := OMA.S_mo_496065.gegenbauer l v (Real.cos x)
noncomputable def aG (l v x : ℝ) := hgD (-v) (2*l+v) (l+1/2) (aarg x)
noncomputable def aGG (l v x : ℝ) := (-v)*(2*l+v)/(l+1/2) * hgD (-v+1) (2*l+v+1) (l+1/2+1) (aarg x)
noncomputable def aD (l v x : ℝ) := Real.sin x/2 * aG l v x
noncomputable def aDD (l v x : ℝ) := Real.cos x/2*aG l v x + Real.sin x/2*(aGG l v x * (Real.sin x/2))

lemma aarg_small {x : ℝ} (hx : x ∈ Ico 0 Real.pi) : |aarg x| < 1 := by
  have hcos : -1 < Real.cos x := by
    have h := Real.strictAntiOn_cos (show x ∈ Icc 0 Real.pi from ⟨hx.1,hx.2.le⟩)
      (show Real.pi ∈ Icc 0 Real.pi from ⟨Real.pi_pos.le, le_rfl⟩) hx.2
    simpa using h
  have h : 0 ≤ aarg x := by unfold aarg; linarith [Real.cos_le_one x]
  rw [abs_of_nonneg h, aarg]
  linarith

lemma aarg_deriv (x : ℝ) : HasDerivAt aarg (Real.sin x/2) x := by
  have h : HasDerivAt aarg (-(-Real.sin x)/2) x := ((Real.hasDerivAt_cos x).const_sub 1).div_const 2
  rw [neg_neg] at h
  exact h

lemma aF_deriv (l v x : ℝ) (hl : 0 ≤ l) (hx : |aarg x| < 1) :
    HasDerivAt (aF l v) (aD l v x) x := by
  have h := (hg_deriv (-v) (2*l+v) (l+1/2) (aarg x) (by positivity) hx).comp x (aarg_deriv x)
  have he : aD l v x = (-v)*(2*l+v)/(l+1/2) * ordinaryHypergeometric (-v+1) (2*l+v+1) (l+1/2+1) (aarg x) * (Real.sin x/2) := by
    unfold aD aG hgD
    ring
  rw [he]
  exact h

lemma aD_deriv (l v x : ℝ) (hl : 0 ≤ l) (hx : |aarg x| < 1) :
    HasDerivAt (aD l v) (aDD l v x) x := by
  have h := (hgD_deriv (-v) (2*l+v) (l+1/2) (aarg x) (by positivity) hx).comp x (aarg_deriv x)
  exact ((Real.hasDerivAt_sin x).div_const 2).mul h

lemma aF_ode (l v x : ℝ) (hl : 0 ≤ l) (hx : x ∈ Ioo 0 Real.pi) :
    aDD l v x + 2*l*Real.cot x*aD l v x + v*(v+2*l)*aF l v x = 0 := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h := hg_ode (-v) (2*l+v) (l+1/2) (aarg x) (by positivity) (aarg_small ⟨hx.1.le,hx.2⟩)
  change aarg x*(1-aarg x)*aGG l v x + ((l+1/2)-(-v+(2*l+v)+1)*aarg x)*aG l v x -
    (-v)*(2*l+v)*aF l v x = 0 at h
  unfold aDD aD
  rw [Real.cot_eq_cos_div_sin, show 2*l*(Real.cos x/Real.sin x)*(Real.sin x/2*aG l v x) =
    l*Real.cos x*aG l v x by field_simp]
  unfold aarg at h
  linear_combination h + (aGG l v x/4) * (Real.sin_sq_add_cos_sq x)

lemma aF_init (l v : ℝ) (hl : 0 ≤ l) :
    Tendsto (aF l v) (𝓝[Ioi 0] 0) (𝓝 1) ∧ Tendsto (aD l v) (𝓝[Ioi 0] 0) (𝓝 0) := by
  have hx : |aarg 0| < 1 := by simp [aarg]
  constructor
  · simpa [aF, hg_endpoint] using (aF_deriv l v 0 hl hx).continuousAt.continuousWithinAt.tendsto
  · simpa [aD] using (aD_deriv l v 0 hl hx).continuousAt.continuousWithinAt.tendsto

lemma angle_cot_deriv {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-(1+Real.cot x^2)) x := by
  have h := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx
  have he : (-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2 =
      -(1+(Real.cos x/Real.sin x)^2) := by
    field_simp
    ring
  rw [he] at h
  rw [show Real.cot = fun x => Real.cos x / Real.sin x from funext Real.cot_eq_cos_div_sin]
  exact h

lemma angle_pow_deriv (v x : ℝ) (hx : 0 < Real.sin x) :
    HasDerivAt (fun x => (Real.sin x)^v) (v*Real.cot x*(Real.sin x)^v) x := by
  have h := (Real.hasDerivAt_rpow_const (p := v) (Or.inl hx.ne')).comp x (Real.hasDerivAt_sin x)
  have he : v*Real.cot x*(Real.sin x)^v = v*(Real.sin x)^(v-1)*Real.cos x := by
    have h' := Real.rpow_add_one hx.ne' (v-1)
    rw [sub_add_cancel] at h'
    rw [Real.cot_eq_cos_div_sin, h']
    field_simp
  rw [he]
  exact h

noncomputable def flatQ (l v t : ℝ) := v*t*flatV l v t - (1+t^2)*flatD l v t
noncomputable def flatQD (l v t : ℝ) :=
  v*flatV l v t + v*t*flatD l v t - (2*t*flatD l v t + (1+t^2)*flatDD l v t)

lemma flatQ_deriv (l v t : ℝ) (hl : 0 < l) (hv : 2 < v) : HasDerivAt (flatQ l v) (flatQD l v t) t := by
  have h1 := (((hasDerivAt_id t).const_mul v).mul (flatV_deriv l v t hl hv))
  have h2 : HasDerivAt (fun t : ℝ => 1+t^2) (2*t) t := by simpa using (hasDerivAt_pow 2 t).const_add 1
  have h := h1.sub (h2.mul (flatD_deriv l v t hl hv))
  convert h using 1 <;> first | rfl | simp [flatQD]

noncomputable def aY (l v x : ℝ) := (Real.sin x)^v * flatV l v (Real.cot x)
noncomputable def aYd (l v x : ℝ) := (Real.sin x)^v * flatQ l v (Real.cot x)
noncomputable def aYdd (l v x : ℝ) := (Real.sin x)^v *
  (v*Real.cot x*flatQ l v (Real.cot x) - (1+Real.cot x^2)*flatQD l v (Real.cot x))

lemma aY_deriv (l v x : ℝ) (hl : 0 < l) (hv : 2 < v) (hx : x ∈ Ioo 0 Real.pi) :
    HasDerivAt (aY l v) (aYd l v x) x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h := (angle_pow_deriv v x hs).mul ((flatV_deriv l v (Real.cot x) hl hv).comp x (angle_cot_deriv hs.ne'))
  convert h using 1 <;> first | rfl | (unfold aYd flatQ; dsimp only [Function.comp_apply]; ring)

lemma aYd_deriv (l v x : ℝ) (hl : 0 < l) (hv : 2 < v) (hx : x ∈ Ioo 0 Real.pi) :
    HasDerivAt (aYd l v) (aYdd l v x) x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h := (angle_pow_deriv v x hs).mul ((flatQ_deriv l v (Real.cot x) hl hv).comp x (angle_cot_deriv hs.ne'))
  convert h using 1 <;> first | rfl | (unfold aYdd; dsimp only [Function.comp_apply]; ring)

lemma aY_ode (l v x : ℝ) (hl : 0 < l) (hv : 2 < v) :
    aYdd l v x + 2*l*Real.cot x*aYd l v x + v*(v+2*l)*aY l v x = 0 := by
  have h := flatV_ode l v (Real.cot x) hl hv
  unfold aYdd aYd aY flatQ flatQD
  unfold flatL at h
  linear_combination ((Real.sin x)^v * (1+Real.cot x^2)) * h

end GegenbauerBound

open Set Filter MeasureTheory
open scoped Topology Interval Real

namespace GegenbauerBound

lemma weighted_integral_cont_at {a b t : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) {f : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (hs' : IsCompact s)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Icc a b)) :
    ContinuousAt (fun x => ∫ u in a..b, f x u * w u) t := by
  obtain ⟨B, hB⟩ := (hs'.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hfi (x : ℝ) (hx : x ∈ s) : IntervalIntegrable (fun u => f x u * w u) volume a b :=
    hw.continuousOn_mul (by rw [uIcc_of_le hab]; exact continuousOn_slice hf hx)
  rw [ContinuousAt]
  simp_rw [intervalIntegral.integral_of_le hab]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => B * ‖w u‖) ?_ ?_
    (hw.norm.const_mul B).1 ?_
  · filter_upwards [hs] with x hx using (hfi x hx).1.aestronglyMeasurable
  · filter_upwards [hs] with x hx
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB (x,u) ⟨hx,Ioc_subset_Icc_self hu⟩) (norm_nonneg _)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with u hu
    have ha : ContinuousOn (fun x => f x u) s :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx,Ioc_subset_Icc_self hu⟩)
    exact ((ha t (mem_of_mem_nhds hs)).continuousAt hs).tendsto.mul_const _

noncomputable def zAngle (x u : ℝ) := zLine (Real.cos x) (Real.sin x*u)
noncomputable def zAngleD (x u : ℝ) := zLine (-Real.sin x) (Real.cos x*u)

lemma zAngle_deriv (x u : ℝ) : HasDerivAt (fun x => zAngle x u) (zAngleD x u) x := by
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_cos x)
  have hi := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((Real.hasDerivAt_sin x).mul_const u)
  exact hr.add (hi.mul_const Complex.I)

lemma zAngle_cpow_cont (p : ℝ) : ContinuousOn (fun q : ℝ × ℝ => zAngle q.1 q.2 ^ (p : ℂ))
    (Icc (-(Real.pi/4)) (Real.pi/4) ×ˢ Icc 0 1) := by
  refine (show ContinuousOn (fun q : ℝ × ℝ => zAngle q.1 q.2) _ by unfold zAngle zLine; fun_prop).cpow
    continuousOn_const ?_
  intro q hq
  rw [Complex.mem_slitPlane_iff]
  left
  dsimp [zAngle]
  rw [zLine_re]
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith [hq.1.1, Real.pi_pos], by linarith [hq.1.2, Real.pi_pos]⟩

-- Every complex power in the angular average has real part at most one.
-- Near zero the correction vanishes, so the average also supplies the initial limits.
noncomputable def aAvg (l v x : ℝ) := (∫ u in (0 : ℝ)..1, (zAngle x u ^ (v : ℂ)).re * lapWeight l u) / lapN l
noncomputable def aAvgD (l v x : ℝ) :=
  (∫ u in (0 : ℝ)..1, v * (zAngle x u ^ ((v-1 : ℝ) : ℂ) * zAngleD x u).re * lapWeight l u) / lapN l

lemma aAvgD_cont (v : ℝ) : ContinuousOn (fun q : ℝ × ℝ => v * (zAngle q.1 q.2 ^ ((v-1 : ℝ) : ℂ) * zAngleD q.1 q.2).re)
    (Icc (-(Real.pi/4)) (Real.pi/4) ×ˢ Icc 0 1) :=
  continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    ((zAngle_cpow_cont (v-1)).mul (by unfold zAngleD zLine; fun_prop)))

lemma aAvg_deriv (l v x : ℝ) (hl : 0 < l) (hx : x ∈ Ioo (-(Real.pi/4)) (Real.pi/4)) :
    HasDerivAt (aAvg l v) (aAvgD l v x) x := by
  have h := weighted_integral_deriv zero_le_one (lapWeight_int l hl) (Icc_mem_nhds hx.1 hx.2) isCompact_Icc
    (f := fun x u => (zAngle x u ^ (v : ℂ)).re)
    (d := fun x u => v * (zAngle x u ^ ((v-1 : ℝ) : ℂ) * zAngleD x u).re)
    (Complex.continuous_re.comp_continuousOn (zAngle_cpow_cont v)) (aAvgD_cont v) ?_
  · exact h.div_const (lapN l)
  · intro u _ y hy
    have hm : zAngle y u ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      change (zLine _ _).re > 0
      rw [zLine_re]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (real_cpow_deriv (p := v) (zAngle_deriv y u) hm)
    have hd' : HasDerivAt (fun x => (zAngle x u ^ (v : ℂ)).re)
        (((v : ℂ) * zAngle y u ^ ((v-1 : ℝ) : ℂ) * zAngleD y u).re) y := hd
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hd'
    exact hd'

lemma cpow_scale (z : ℂ) (r p : ℝ) (hr : 0 < r) :
    ((r : ℂ)*z) ^ (p : ℂ) = (↑(r^p) : ℂ) * z ^ (p : ℂ) := by
  have hn : ‖(r : ℂ)*z‖ = r*‖z‖ := by simp [Real.norm_eq_abs, abs_of_nonneg hr.le]
  rw [Complex.cpow_ofReal ((r : ℂ)*z), Complex.cpow_ofReal z, Complex.arg_real_mul z hr, hn,
    Real.mul_rpow hr.le (norm_nonneg z), Complex.ofReal_mul, mul_assoc]

lemma aAvg_scale (l v x : ℝ) (hx : 0 < Real.sin x) :
    aAvg l v x = (Real.sin x)^v * (lapP l v (Real.cot x)/lapN l) := by
  unfold aAvg
  rw [← mul_div_assoc, lapP, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  have he : ((Real.sin x : ℝ) : ℂ) * zLine (Real.cot x) u = zAngle x u := by
    apply Complex.ext
    · simp only [zAngle, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zLine_re, zero_mul, sub_zero,
        Real.cot_eq_cos_div_sin]
      field_simp
    · simp only [zAngle, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zLine_im, zero_mul, add_zero]
  have hc := cpow_scale (zLine (Real.cot x) u) (Real.sin x) v hx
  rw [he] at hc
  have hr := congrArg Complex.re hc
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  dsimp only
  rw [hr, mul_assoc]

lemma aAvg_le (l v x : ℝ) (hl : 0 < l) (hv : 0 < v) (hx : x ∈ Ioo 0 Real.pi) : aAvg l v x ≤ 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  unfold aAvg
  apply (div_le_iff₀ (lapN_pos l hl)).mpr
  rw [one_mul, lapN]
  have hfi : IntervalIntegrable (fun u => (zAngle x u ^ (v : ℂ)).re * lapWeight l u) volume 0 1 := by
    apply (lapWeight_int l hl).continuousOn_mul
    apply Complex.continuous_re.comp_continuousOn
    refine (upper_continuous_cpow v hv).comp (by unfold zAngle zLine; fun_prop) ?_
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change 0 ≤ (zLine _ _).im
    rw [zLine_im]
    exact mul_nonneg hs.le hu.1
  apply intervalIntegral.integral_mono_on zero_le_one hfi (lapWeight_int l hl)
  intro u hu
  have hz : ‖zAngle x u‖ ≤ 1 := by
    have hn : ‖zAngle x u‖^2 = (Real.cos x)^2 + (Real.sin x*u)^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [zAngle, pow_two]
    have hu' : u^2 ≤ 1 := by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
    have hprod := mul_le_mul_of_nonneg_left hu' (sq_nonneg (Real.sin x))
    nlinarith [norm_nonneg (zAngle x u), Real.sin_sq_add_cos_sq x]
  have hb : (zAngle x u ^ (v : ℂ)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by rw [Complex.norm_cpow_real]; simpa using Real.rpow_le_rpow (norm_nonneg _) hz hv.le)
  simpa using mul_le_mul_of_nonneg_right hb (lapWeight_nonneg l hu)

lemma aY_local_eq (l v x : ℝ) (hx : x ∈ Ioo 0 (Real.pi/4)) : aY l v x = aAvg l v x := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have ht : 0 ≤ Real.cot x := by rw [Real.cot_eq_cos_div_sin]; positivity
  rw [aAvg_scale _ _ _ hs, aY, flatV]
  simp [cutH, max_eq_right (neg_nonpos.mpr ht)]

lemma aY_init (l v : ℝ) (hl : 0 < l) (hv : 2 < v) :
    Tendsto (aY l v) (𝓝[Ioi 0] 0) (𝓝 1) ∧ Tendsto (aYd l v) (𝓝[Ioi 0] 0) (𝓝 0) := by
  have h₀ : (0 : ℝ) ∈ Ioo (-(Real.pi/4)) (Real.pi/4) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h0 : aAvg l v 0 = 1 := by
    have he : aAvg l v 0 = lapN l / lapN l := by simp [aAvg, zAngle, zLine, lapN]
    rw [he, div_self (lapN_pos l hl).ne']
  have hD0 : aAvgD l v 0 = 0 := by simp [aAvgD, zAngle, zAngleD, zLine, Complex.mul_re]
  have hY := (aAvg_deriv l v 0 hl h₀).continuousAt.continuousWithinAt (s := Ioi 0)
  have hD : ContinuousAt (aAvgD l v) 0 := by
    have hc := weighted_integral_cont_at zero_le_one (lapWeight_int l hl) (Icc_mem_nhds h₀.1 h₀.2)
      isCompact_Icc (f := fun x u => v * (zAngle x u ^ ((v-1 : ℝ) : ℂ) * zAngleD x u).re) (aAvgD_cont v)
    exact hc.div_const _
  have hnear : ∀ᶠ x in 𝓝[Ioi 0] (0 : ℝ), x ∈ Ioo 0 (Real.pi/4) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h₀.2)] with x hx hx'
    exact ⟨hx,hx'⟩
  constructor
  · rw [← h0]
    exact hY.tendsto.congr' (hnear.mono fun x hx => (aY_local_eq l v x hx).symm)
  · have h := (hD.continuousWithinAt (s := Ioi 0)).tendsto
    rw [hD0] at h
    apply h.congr'
    filter_upwards [hnear] with x hx
    have hEq : aY l v =ᶠ[𝓝 x] aAvg l v := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using aY_local_eq l v t ht
    rw [← (aAvg_deriv l v x hl ⟨by linarith [hx.1, Real.pi_pos],hx.2⟩).deriv,
      ← (aY_deriv l v x hl hv ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩).deriv]
    exact hEq.deriv_eq.symm

lemma aY_le (l v x : ℝ) (hl : 0 < l) (hv : 2 < v) (hsin : 0 ≤ Real.sin (Real.pi*v))
    (hx : x ∈ Ioo 0 Real.pi) : aY l v x ≤ 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  refine le_trans ?_ (aAvg_le l v x hl (by linarith) hx)
  rw [aAvg_scale _ _ _ hs, aY, flatV]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hs.le _)
  exact div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg hsin (cutH_nonneg _ _ _))) (lapN_pos l hl).le

end GegenbauerBound

open Set Filter
open scoped Topology Real

namespace GegenbauerBound

-- An energy inequality for the normalized equation, including the limit at the singular end.
lemma angular_energy {l k b y₀ d₀ B : ℝ} {y d dd : ℝ → ℝ} (hb : 0 < b)
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hbound : ∀ x ∈ Ioc 0 b, -4*l*Real.cot x ≤ B)
    (hderiv : ∀ x ∈ Ioc 0 b, HasDerivAt y (d x) x ∧ HasDerivAt d (dd x) x ∧
      dd x + 2*l*Real.cot x*d x + k*y x = 0)
    (hy₀ : Tendsto y (𝓝[Ioi 0] 0) (𝓝 y₀)) (hd₀ : Tendsto d (𝓝[Ioi 0] 0) (𝓝 d₀)) :
    (k*y b^2 + d b^2)*Real.exp (-B*b) ≤ k*y₀^2 + d₀^2 := by
  let E : ℝ → ℝ := fun x => k*y x^2+d x^2
  let G : ℝ → ℝ := fun x => E x * Real.exp (-B*x)
  have hE (x : ℝ) (hx : x ∈ Ioc 0 b) : HasDerivAt E (-4*l*Real.cot x*d x^2) x := by
    obtain ⟨hy, hd, he⟩ := hderiv x hx
    have h : HasDerivAt E (k*(2*y x*d x)+(2*d x*dd x)) x := by
      convert ((hy.pow 2).const_mul k).add (hd.pow 2) using 1 <;> first | rfl | norm_num
    convert h using 1
    linear_combination -2*d x * he
  have hG (x : ℝ) (hx : x ∈ Ioc 0 b) : HasDerivAt G
      (Real.exp (-B*x)*(-4*l*Real.cot x*d x^2-B*E x)) x := by
    have hexp := (Real.hasDerivAt_exp (-B*x)).comp x ((hasDerivAt_id x).const_mul (-B))
    convert (hE x hx).mul hexp using 1 <;> first | rfl | (dsimp only [Function.comp_apply]; ring)
  have hanti : AntitoneOn G (Ioc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 b)
    · intro x hx
      exact (hG x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hG x hx').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hle := mul_le_mul_of_nonneg_right (hbound x hx') (sq_nonneg (d x))
      unfold E
      nlinarith [mul_nonneg hB (mul_nonneg hk (sq_nonneg (y x)))]
  have hcont : Continuous (fun x : ℝ => Real.exp (-B*x)) := by fun_prop
  have hlim : Tendsto G (𝓝[Ioi 0] 0) (𝓝 (k*y₀^2 + d₀^2)) := by
    simpa [G, E] using (((hy₀.pow 2).const_mul k).add (hd₀.pow 2)).mul
      ((hcont.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  have hnear : ∀ᶠ x in 𝓝[Ioi 0] (0 : ℝ), x ∈ Ioc 0 b := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb)] with x hx hx'
    exact ⟨hx,(show x < b from hx').le⟩
  exact hnear.mono fun x hx => hanti hx ⟨hb,le_rfl⟩ hx.2

lemma ang_energy_bound (l b : ℝ) (hl : 0 ≤ l) (hb : b ∈ Ioo 0 Real.pi) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Ioc 0 b, -4*l*Real.cot x ≤ B := by
  have hc : ContinuousOn (fun x => -4*l*Real.cot x) (Icc (b/2) b) := by
    simp_rw [Real.cot_eq_cos_div_sin]
    exact continuousOn_const.mul (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn
      (fun x hx => (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hb.1]) (hx.2.trans_lt hb.2)).ne'))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 0,le_max_right _ _,fun x hx => ?_⟩
  by_cases h : b/2 ≤ x
  · exact (le_abs_self _).trans (((Real.norm_eq_abs _ ▸ hB x ⟨h,hx.2⟩)).trans (le_max_left _ _))
  · have hπ : x < Real.pi / 2 := by linarith [hb.2]
    have hcos := Real.cos_pos_of_mem_Ioo (x := x) ⟨by linarith [hx.1,Real.pi_pos],hπ⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt hb.2)
    have hcot : 0 ≤ Real.cot x := by rw [Real.cot_eq_cos_div_sin]; positivity
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hcot).trans (le_max_right _ _)

lemma aF_zero_order_bound (v b : ℝ) (hv : 0 < v) (hb : b ∈ Ioo 0 Real.pi) : aF 0 v b ≤ 1 := by
  obtain ⟨hY,hD⟩ := aF_init 0 v le_rfl
  have hk : 0 < v*(v+2*0) := by positivity
  have h := angular_energy (l := 0) (k := v*(v+2*0)) (dd := aDD 0 v) (B := 0) hb.1 hk.le
    le_rfl (by simp) ?_ hY hD
  · simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    nlinarith [mul_nonneg hk.le (sq_nonneg (aF 0 v b - 1)), sq_nonneg (aD 0 v b)]
  · exact fun x hx => ⟨aF_deriv 0 v x le_rfl (aarg_small ⟨hx.1.le,hx.2.trans_lt hb.2⟩),
      aD_deriv 0 v x le_rfl (aarg_small ⟨hx.1.le,hx.2.trans_lt hb.2⟩),
      aF_ode 0 v x le_rfl ⟨hx.1,hx.2.trans_lt hb.2⟩⟩

-- Apply the energy inequality to the difference of the two normalized solutions.
lemma aF_eq_aY (l v b : ℝ) (hl : 0 < l) (hv : 2 < v) (hb : b ∈ Ioo 0 Real.pi) : aF l v b = aY l v b := by
  obtain ⟨B, hB, hbd⟩ := ang_energy_bound l b hl.le hb
  obtain ⟨hf, hd⟩ := aF_init l v hl.le
  obtain ⟨hy, hy'⟩ := aY_init l v hl hv
  have hk : 0 < v*(v+2*l) := by
    have : 0 < v := by linarith
    positivity
  have hi : Tendsto (fun x => aF l v x - aY l v x) (𝓝[Ioi 0] 0) (𝓝 0) := by simpa using hf.sub hy
  have hi' : Tendsto (fun x => aD l v x - aYd l v x) (𝓝[Ioi 0] 0) (𝓝 0) := by simpa using hd.sub hy'
  have h := angular_energy (k := v*(v+2*l)) (dd := fun x => aDD l v x - aYdd l v x)
    hb.1 hk.le hB hbd ?_ hi hi'
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    have h' := nonpos_of_mul_nonpos_left h (Real.exp_pos _)
    have hsq := nonpos_of_mul_nonpos_right (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h') hk
    exact sub_eq_zero.mp (by nlinarith)
  · intro x hx
    have hx' : x ∈ Ioo 0 Real.pi := ⟨hx.1,hx.2.trans_lt hb.2⟩
    have hx'' := aarg_small ⟨hx.1.le,hx.2.trans_lt hb.2⟩
    refine ⟨(aF_deriv l v x hl.le hx'').fun_sub (aY_deriv l v x hl hv hx'),
      (aD_deriv l v x hl.le hx'').fun_sub (aYd_deriv l v x hl hv hx'), ?_⟩
    linear_combination aF_ode l v x hl.le hx' - aY_ode l v x hl hv

lemma sin_degree_nonneg (m : ℕ) (v : ℝ) (hv : v ∈ Icc (2*(m:ℝ)) (2*(m:ℝ)+1)) :
    0 ≤ Real.sin (Real.pi*v) := by
  rw [show Real.pi*v = (v-2*(m:ℝ))*Real.pi + (m:ℝ)*(2*Real.pi) by ring, Real.sin_add_nat_mul_two_pi]
  apply Real.sin_nonneg_of_mem_Icc
  exact ⟨mul_nonneg (sub_nonneg.mpr hv.1) Real.pi_pos.le,
    (mul_le_mul_of_nonneg_right (by linarith [hv.2] : v-2*(m:ℝ) ≤ 1) Real.pi_pos.le).trans_eq (one_mul _)⟩

-- The degree interval makes the correction a subtraction of a nonnegative term.
lemma gegenbauer_le_one (l : ℝ) (hl : 0 ≤ l) (m : ℕ) (v : ℝ)
    (hv : v ∈ Icc (2*(m:ℝ)) (2*(m:ℝ)+1)) (x : ℝ) (hx : x ∈ Ioc (-1 : ℝ) 1) :
    OMA.S_mo_496065.gegenbauer l v x ≤ 1 := by
  by_cases hx1 : x = 1
  · simp [hx1, hg_endpoint]
  have ht : 0 ≤ (1-x)/2 := by linarith [hx.2]
  have ht' : (1-x)/2 < 1 := by linarith [hx.1]
  by_cases hm : m = 0
  · have hv0 : 0 ≤ v := by simpa [hm] using hv.1
    have hv1 : v ≤ 1 := by simpa [hm] using hv.2
    exact hg_small_degree l v ((1-x)/2) hl hv0 hv1 ht ht'
  by_cases hv2 : v = 2
  · subst v
    exact hg_degree_two l ((1-x)/2) hl ht ht'
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
  have hv' : 2 < v := lt_of_le_of_ne (by linarith [hv.1]) (Ne.symm hv2)
  let t := Real.arccos x
  have ht'' : t ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr (lt_of_le_of_ne hx.2 hx1), Real.arccos_lt_pi.mpr hx.1⟩
  have hc : Real.cos t = x := Real.cos_arccos hx.1.le hx.2
  have he : OMA.S_mo_496065.gegenbauer l v x = aF l v t := by rw [aF, hc]
  rw [he]
  rcases eq_or_lt_of_le hl with heq | hl'
  · subst l
    exact aF_zero_order_bound v t (by linarith) ht''
  · rw [aF_eq_aY l v t hl' hv' ht'']
    exact aY_le l v t hl' hv' (sin_degree_nonneg m v hv) ht''

end GegenbauerBound

theorem OMA.solution : type_of% @OMA.S_mo_496065.main := by
  intro l hl m v hv
  have h1 := GegenbauerBound.hg_endpoint l v
  refine ⟨h1, ⟨⟨1, by norm_num, h1⟩, ?_⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact GegenbauerBound.gegenbauer_le_one l hl m v hv x hx
