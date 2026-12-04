import OMAStatements.S_mo_403395

-- Problem: mo-403395
-- Credit: @apullin

open Real Set MeasureTheory
open scoped Interval

namespace Mo403395

private noncomputable def b : ℝ := π / 2

private theorem b_pos : 0 < b := half_pos Real.pi_pos

private noncomputable def kernel (x y : ℝ) : ℝ :=
  cos y / (1 - sin x * sin y)

private noncomputable def phase (x y : ℝ) : ℝ :=
  2 * arctan (sin ((x - y) / 2) / cos ((x + y) / 2))

private noncomputable def density (x : ℝ) : ℝ :=
  -log (1 - sin x) / sin x

private theorem sin_range {y : ℝ} (hy : y ∈ Ioo 0 b) : 0 < sin y ∧ sin y < 1 := by
  have hy' : y < π / 2 := hy.2
  refine ⟨sin_pos_of_pos_of_lt_pi hy.1 (by linarith [Real.pi_pos]), ?_⟩
  rw [← sin_pi_div_two]
  exact strictMonoOn_sin ⟨by linarith [hy.1, Real.pi_pos], hy'.le⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hy'

private theorem den_pos {y : ℝ} (hy : y ∈ Ioo 0 b) (x : ℝ) :
    0 < 1 - sin x * sin y := by
  have hs := sin_range hy
  have h := mul_le_mul_of_nonneg_right (sin_le_one x) hs.1.le
  linarith

private theorem kernel_nonneg {y : ℝ} (hy : y ∈ Ioo 0 b) (x : ℝ) : 0 ≤ kernel x y := by
  have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  exact (div_pos hc (den_pos hy x)).le

private theorem kernel_cont_left {y : ℝ} (hy : y ∈ Ioo 0 b) :
    Continuous (fun x => kernel x y) :=
  continuous_const.div (continuous_const.sub (continuous_sin.mul continuous_const))
    (fun x => (den_pos hy x).ne')

private theorem kernel_cont_right {x : ℝ} (hx : x ∈ Ioo 0 b) : Continuous (kernel x) :=
  continuous_cos.div (continuous_const.sub (continuous_const.mul continuous_sin))
    (fun y => by simpa only [mul_comm (sin x)] using (den_pos hx y).ne')

private theorem cos_mid_pos {x y : ℝ} (hx : x ∈ Icc 0 b) (hy : y ∈ Ioo 0 b) :
    0 < cos ((x + y) / 2) := by
  have hx' : x ≤ π / 2 := hx.2
  have hy' : y < π / 2 := hy.2
  exact cos_pos_of_mem_Ioo ⟨by linarith [hx.1, hy.1, Real.pi_pos], by linarith⟩

private theorem phase_swap (x y : ℝ) : phase y x = -phase x y := by
  rw [phase, phase, add_comm y x, show (y - x) / 2 = -((x - y) / 2) by ring,
    sin_neg, neg_div, arctan_neg, mul_neg]

private theorem phase_zero {y : ℝ} (hy : y ∈ Ioo 0 b) : phase 0 y = -y := by
  have hy' : y < π / 2 := hy.2
  rw [phase, zero_sub, zero_add, neg_div, sin_neg, neg_div, ← tan_eq_sin_div_cos,
    arctan_neg, arctan_tan (by linarith [hy.1, Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

private theorem phase_edge {y : ℝ} (hy : y ∈ Ioo 0 b) : phase b y = b := by
  have hc := cos_mid_pos ⟨b_pos.le, le_rfl⟩ hy
  rw [phase, show (b - y) / 2 = π / 2 - (b + y) / 2 by unfold b; ring,
    sin_pi_div_two_sub, div_self hc.ne', arctan_one]
  unfold b
  ring

private theorem phase_deriv {x y : ℝ} (hx : x ∈ Icc 0 b) (hy : y ∈ Ioo 0 b) :
    HasDerivAt (fun t => phase t y) (kernel x y) x := by
  let u : ℝ → ℝ := fun t => (t - y) / 2
  let v : ℝ → ℝ := fun t => (t + y) / 2
  have hu : HasDerivAt u (1 / 2) x := by
    simpa only [u, id_eq] using ((hasDerivAt_id x).sub_const y).div_const 2
  have hv : HasDerivAt v (1 / 2) x := by
    simpa only [v, id_eq] using ((hasDerivAt_id x).add_const y).div_const 2
  have hc : cos (v x) ≠ 0 := (cos_mid_pos hx hy).ne'
  have hcos : cos (u x) * cos (v x) + sin (u x) * sin (v x) = cos y := by
    rw [← cos_sub, show u x - v x = -y by dsimp [u, v]; ring, cos_neg]
  have hnorm : cos (v x) ^ 2 + sin (u x) ^ 2 = 1 - sin x * sin y := by
    have h₁ := cos_two_mul (v x)
    have h₂ := cos_two_mul_eq_one_sub (u x)
    rw [show 2 * v x = x + y by dsimp [v]; ring, cos_add] at h₁
    rw [show 2 * u x = x - y by dsimp [u]; ring, cos_sub] at h₂
    linarith [h₁, h₂]
  convert ((hu.sin.div hv.cos hc).arctan).const_mul 2 using 1 <;> try rfl
  simp only [Pi.div_apply]
  rw [kernel, ← hnorm, ← hcos]
  have hd : cos (v x) ^ 2 + sin (u x) ^ 2 ≠ 0 := by rw [hnorm]; exact (den_pos hy x).ne'
  have hq : 1 + (sin (u x) / cos (v x)) ^ 2 ≠ 0 := by positivity
  field_simp [hc, hd, hq]
  ring

private theorem kernel_integral_left {y : ℝ} (hy : y ∈ Ioo 0 b) :
    (∫ x in 0..b, kernel x y) = b + y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => phase_deriv (uIcc_of_le b_pos.le ▸ hx) hy)
    ((kernel_cont_left hy).intervalIntegrable 0 b), phase_edge hy, phase_zero hy, sub_neg_eq_add]

private theorem kernel_integral_right {x : ℝ} (hx : x ∈ Ioo 0 b) :
    (∫ y in 0..b, kernel x y) = density x := by
  let L : ℝ → ℝ := fun y => -log (1 - sin x * sin y) / sin x
  have hderiv (y : ℝ) : HasDerivAt L (kernel x y) y := by
    have hden : 0 < 1 - sin x * sin y := by simpa only [mul_comm (sin x)] using den_pos hx y
    have h := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_sin y).const_mul (sin x))
    convert ((h.log hden.ne').neg).div_const (sin x) using 1 <;> try rfl
    simp only [Pi.sub_apply]
    rw [kernel]
    field_simp [(sin_range hx).1.ne', hden.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    ((kernel_cont_right hx).intervalIntegrable 0 b)]
  simp [L, density, b]

-- Work with volume restricted to the open interval, so no endpoint regularity
-- at the corner (b,b) is required in the integrability argument.
private noncomputable def ν : Measure ℝ := volume.restrict (Ioo 0 b)

private instance : IsFiniteMeasure ν :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem integral_ν_eq_interval (f : ℝ → ℝ) :
    (∫ x, f x ∂ν) = ∫ x in 0..b, f x := by
  rw [intervalIntegral.integral_of_le b_pos.le, integral_Ioc_eq_integral_Ioo]
  rfl

private theorem ae_in : ∀ᵐ x ∂ν, x ∈ Ioo (0 : ℝ) b :=
  ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx => hx

private theorem kernel_integrable_prod : Integrable (Function.uncurry kernel) (ν.prod ν) := by
  have hm : Measurable (Function.uncurry kernel) := by
    unfold Function.uncurry kernel
    fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_in] with y hy
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le b_pos.le).mp
      ((kernel_cont_left hy).intervalIntegrable 0 b)
  · have h : Integrable (fun y => b + y) ν :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le b_pos.le).mp
        ((continuous_const.add continuous_id).intervalIntegrable 0 b)
    apply h.congr
    filter_upwards [ae_in] with y hy
    change b + y = ∫ x, ‖kernel x y‖ ∂ν
    have hnorm (x : ℝ) : ‖kernel x y‖ = kernel x y := Real.norm_of_nonneg (kernel_nonneg hy x)
    simp_rw [hnorm, integral_ν_eq_interval]
    exact (kernel_integral_left hy).symm

private theorem density_integrable : IntervalIntegrable density volume 0 b := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le b_pos.le).mpr
  change Integrable density ν
  apply kernel_integrable_prod.integral_prod_left.congr
  filter_upwards [ae_in] with x hx
  change (∫ y, kernel x y ∂ν) = density x
  rw [integral_ν_eq_interval, kernel_integral_right hx]

private theorem phase_integrable : Integrable (Function.uncurry phase) (ν.prod ν) := by
  have hm : Measurable (Function.uncurry phase) := by
    unfold Function.uncurry phase
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (2 * b) (Filter.Eventually.of_forall ?_)
  rintro ⟨x, y⟩
  change ‖phase x y‖ ≤ 2 * b
  rw [phase, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h (t : ℝ) : |arctan t| ≤ b :=
    abs_le.mpr ⟨(neg_pi_div_two_lt_arctan t).le, (arctan_lt_pi_div_two t).le⟩
  exact mul_le_mul_of_nonneg_left (h _) (by norm_num)

private theorem phase_double_zero : (∫ y, ∫ x, phase x y ∂ν ∂ν) = 0 := by
  have hneg : (∫ y, ∫ x, phase x y ∂ν ∂ν) = -(∫ y, ∫ x, phase y x ∂ν ∂ν) := by
    calc
      _ = ∫ y, ∫ x, -phase y x ∂ν ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y =>
          integral_congr_ae (Filter.Eventually.of_forall (phase_swap y))
      _ = _ := by simp_rw [integral_neg]
  linarith [integral_integral_swap phase_integrable]

private noncomputable def weight (x : ℝ) : ℝ := 3 * x - 2 * b

private theorem weight_cont : Continuous weight := by
  unfold weight
  fun_prop

private theorem weight_kernel_integrable :
    Integrable (Function.uncurry (fun x y => weight x * kernel x y)) (ν.prod ν) := by
  have hm : Continuous (fun z : ℝ × ℝ => weight z.1) := weight_cont.comp continuous_fst
  refine kernel_integrable_prod.bdd_mul hm.aestronglyMeasurable (c := 2 * b) ?_
  have hae : ∀ᵐ z ∂ν.prod ν, z.1 ∈ Ioo (0 : ℝ) b :=
    Measure.quasiMeasurePreserving_fst.ae ae_in
  filter_upwards [hae] with z hz
  rw [Real.norm_eq_abs, abs_le]
  unfold weight
  constructor <;> linarith [hz.1, hz.2, b_pos]

private theorem slice_weighted {y : ℝ} (hy : y ∈ Ioo 0 b) :
    (∫ x, weight x * kernel x y ∂ν) = b ^ 2 - 2 * b * y - 3 * ∫ x, phase x y ∂ν := by
  simp only [integral_ν_eq_interval]
  have hcont : ContinuousOn (fun x => phase x y) (uIcc 0 b) :=
    fun _ hx => (phase_deriv (uIcc_of_le b_pos.le ▸ hx) hy).continuousAt.continuousWithinAt
  have hw (x : ℝ) : HasDerivAt weight 3 x := by
    convert ((hasDerivAt_id x).const_mul (3 : ℝ)).sub_const (2 * b) using 1 <;>
      first | rfl | simp
  have hp (x : ℝ) (hx : x ∈ Ioo (min 0 b) (max 0 b)) :
      HasDerivAt (fun t => phase t y) (kernel x y) x :=
    phase_deriv (uIcc_of_le b_pos.le ▸ (Ioo_subset_Icc_self hx : x ∈ uIcc 0 b)) hy
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt weight_cont.continuousOn
    hcont (fun x _ => hw x) hp intervalIntegrable_const
    ((kernel_cont_left hy).intervalIntegrable 0 b), phase_edge hy, phase_zero hy,
    intervalIntegral.integral_const_mul]
  unfold weight
  ring

private theorem boundary_zero : (∫ y, (b ^ 2 - 2 * b * y) ∂ν) = 0 := by
  rw [integral_ν_eq_interval]
  let f : ℝ → ℝ := fun y => b ^ 2 - 2 * b * y
  change (∫ y in 0..b, f y) = 0
  have hf (y : ℝ) : f (b - y) = -f y := by unfold f; ring
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) f b
  simp only [sub_self, sub_zero, hf, intervalIntegral.integral_neg] at h
  linarith

private theorem density_moment : (∫ x in 0..b, weight x * density x) = 0 := by
  rw [← integral_ν_eq_interval]
  calc
    _ = ∫ x, ∫ y, weight x * kernel x y ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_in] with x hx
      rw [integral_const_mul, integral_ν_eq_interval, kernel_integral_right hx]
    _ = ∫ y, ∫ x, weight x * kernel x y ∂ν ∂ν :=
      integral_integral_swap weight_kernel_integrable
    _ = ∫ y, (b ^ 2 - 2 * b * y) - 3 * (∫ x, phase x y ∂ν) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_in] with y hy using slice_weighted hy
    _ = 0 := by
      have h : Continuous (fun y : ℝ => b ^ 2 - 2 * b * y) := by fun_prop
      have hboundary : Integrable (fun y : ℝ => b ^ 2 - 2 * b * y) ν :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le b_pos.le).mp (h.intervalIntegrable 0 b)
      have hphase : Integrable (fun y => ∫ x, phase x y ∂ν) ν := phase_integrable.integral_prod_right
      rw [integral_sub hboundary (hphase.const_mul 3),
        integral_const_mul, boundary_zero, phase_double_zero, mul_zero, sub_zero]

-- Fold the full interval by reflection, then use the vanishing weighted moment.
private theorem density_full :
    (∫ x in 0..π, x * density x) = 3 * ∫ x in 0..b, x * density x := by
  have hmid : π - b = b := by unfold b; ring
  have hπ : 2 * b = π := by unfold b; ring
  have hsymm (x : ℝ) : density (π - x) = density x := by simp only [density, sin_pi_sub]
  have hd := density_integrable
  have hd' : IntervalIntegrable density volume b π := by
    simpa only [sub_zero, hmid, hsymm] using (hd.comp_sub_left π).symm
  have hx : IntervalIntegrable (fun x => x * density x) volume 0 b :=
    hd.continuousOn_mul continuous_id.continuousOn
  have hx' : IntervalIntegrable (fun x => x * density x) volume b π :=
    hd'.continuousOn_mul continuous_id.continuousOn
  have hreflect : (∫ x in b..π, x * density x) = ∫ x in 0..b, (π - x) * density x := by
    simpa only [hmid, sub_zero, hsymm] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := b) (fun x => x * density x) π).symm
  have hleft : IntervalIntegrable (fun x => (π - x) * density x) volume 0 b :=
    hd.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have hfold : (∫ x in 0..π, x * density x) = π * ∫ x in 0..b, density x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hx hx', hreflect,
      ← intervalIntegral.integral_add hx hleft, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hm := density_moment
  have heq : (fun x => weight x * density x) =
      fun x => 3 * (x * density x) - (2 * b) * density x := by
    funext x
    unfold weight
    ring
  rw [heq, intervalIntegral.integral_sub (hx.const_mul 3) (hd.const_mul (2 * b)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hπ] at hm
  rw [hfold]
  linarith

end Mo403395


theorem OMA.solution : type_of% @OMA.S_mo_403395.main := by
  change (∫ x in (0 : ℝ)..π, OMA.S_mo_403395.f x) =
    3 * ∫ x in (0 : ℝ)..(π / 2), OMA.S_mo_403395.f x
  have hf (x : ℝ) : OMA.S_mo_403395.f x = -(x * Mo403395.density x) := by
    simp only [OMA.S_mo_403395.f, Mo403395.density, mul_div_assoc, neg_div, mul_neg, neg_neg]
  simp only [hf, intervalIntegral.integral_neg, mul_neg, neg_inj]
  exact Mo403395.density_full
