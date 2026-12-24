import OMAStatements.S_mo_279498

-- Problem: mo-279498
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MeasureTheory Set Filter
open OMA.S_mo_279498
noncomputable section

private theorem betaSlice {a d r : ℝ} (ha : -1 < a) (hd : -1 < d) (hr : 0 < r) :
    (∫ t in Icc 0 r, t ^ a * (r - t) ^ d) =
      r ^ (d + a + 1) * (Real.Gamma (a + 1) * Real.Gamma (d + 1) /
        Real.Gamma (d + a + 1 + 1)) := by
  have A : 0 < ((↑(a + 1) : ℂ)).re := by simp; linarith
  have D : 0 < ((↑(d + 1) : ℂ)).re := by simp; linarith
  have h := Complex.betaIntegral_scaled (↑(a + 1)) (↑(d + 1)) hr
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ A D,
    ← Complex.ofReal_add, show a + 1 + (d + 1) = d + a + 1 + 1 by ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    intervalIntegral.integral_of_le hr.le] at h
  apply Complex.ofReal_injective
  rw [integral_Icc_eq_integral_Ioc, ← integral_complex_ofReal,
    Complex.ofReal_mul, Complex.ofReal_cpow hr.le, Complex.ofReal_div, Complex.ofReal_mul]
  simp only [Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right] at h ⊢
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2), Complex.ofReal_sub]

private theorem sum_ne_one_ae (n : ℕ) : ∀ᵐ x : Fin n → ℝ, ∑ i, x i ≠ 1 := by
  let S : AffineSubspace ℝ (Fin n → ℝ) :=
    { carrier := {x | ∑ i, x i = 1}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        change ∑ i, (c • (x -ᵥ y) +ᵥ z) i = 1
        simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [show ∑ i, x i = 1 from hx, show ∑ i, y i = 1 from hy, show ∑ i, z i = 1 from hz]
        ring }
  have hS : S ≠ ⊤ := by
    intro he
    have hz : (0 : Fin n → ℝ) ∈ S := he.symm ▸ AffineSubspace.mem_top _ _ _
    change ∑ i : Fin n, (0 : Fin n → ℝ) i = 1 at hz
    simp at hz
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_affineSubspace volume S hS

private def weight {n : ℕ} (d : ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 - ∑ i, x i) ^ d * ∏ i, x i ^ a i

private theorem compactS (n : ℕ) : IsCompact (OMA.S_mo_279498.stdSimplex n) := by
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset
  · have h : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      rw [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h.inter (isClosed_le (f := fun x : Fin n → ℝ => ∑ i, x i) (by fun_prop) continuous_const)
  · intro x hx
    exact ⟨hx.1, fun i => (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
      (Finset.mem_univ i)).trans hx.2⟩

private theorem weight_nonneg {n : ℕ} (d : ℝ) (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ OMA.S_mo_279498.stdSimplex n) : 0 ≤ weight d a x :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx.1 i) _)

private theorem weight_meas {n : ℕ} (d : ℝ) (a : Fin n → ℝ) :
    Measurable (weight d a) := by unfold weight; fun_prop

private def cut {n : ℕ} (d : ℝ) (a : Fin n → ℝ) :=
  (OMA.S_mo_279498.stdSimplex n).indicator (weight d a)

private theorem cut_nonneg {n : ℕ} (d : ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) :
    0 ≤ cut d a x := indicator_nonneg (fun _ h => weight_nonneg d a h) x

private theorem slice {n : ℕ} {d : ℝ} {a : Fin (n+1) → ℝ}
    (hd : -1 < d) (ha : -1 < a 0) (y : Fin n → ℝ) (hy : ∑ i, y i ≠ 1) :
    Integrable (fun t : ℝ => cut d a (Fin.cons t y)) ∧
    (∫ t : ℝ, cut d a (Fin.cons t y)) =
      (Real.Gamma (a 0 + 1) * Real.Gamma (d + 1) / Real.Gamma (d + a 0 + 1 + 1)) *
        cut (d + a 0 + 1) (fun i => a i.succ) y := by
  by_cases h : y ∈ OMA.S_mo_279498.stdSimplex n
  · let r := 1 - ∑ i, y i
    have hr : 0 < r := sub_pos.mpr (lt_of_le_of_ne h.2 hy)
    let f (t : ℝ) := t ^ a 0 * (r - t) ^ d
    let P := ∏ i, y i ^ a i.succ
    have e : (fun t : ℝ => cut d a (Fin.cons t y)) =
        fun t => (Icc 0 r).indicator f t * P := by
      funext t
      have iff : Fin.cons t y ∈ OMA.S_mo_279498.stdSimplex (n+1) ↔ t ∈ Icc 0 r := by
        simp [OMA.S_mo_279498.stdSimplex, Fin.forall_fin_succ, Fin.sum_univ_succ,
          h.1, r, le_sub_iff_add_le]
      by_cases ht : t ∈ Icc 0 r
      · rw [cut, indicator_of_mem (iff.mpr ht), indicator_of_mem ht]
        simp only [weight, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          f, r, P, show 1 - (t + ∑ i, y i) = 1 - ∑ i, y i - t by ring]
        ring
      · rw [cut, indicator_of_notMem (mt iff.mp ht), indicator_of_notMem ht, zero_mul]
    have hi : Integrable ((Icc 0 r).indicator f) := by
      by_contra hh
      have H := integral_undef hh
      rw [integral_indicator measurableSet_Icc, show (∫ t in Icc 0 r, f t) = _ from
        betaSlice ha hd hr] at H
      exact (mul_pos (Real.rpow_pos_of_pos hr _) (div_pos (mul_pos
        (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
        (Real.Gamma_pos_of_pos (by linarith)))).ne' H
    rw [e]
    refine ⟨hi.mul_const P, ?_⟩
    rw [integral_mul_const, integral_indicator measurableSet_Icc, show (∫ t in Icc 0 r, f t) = _
      from betaSlice ha hd hr, cut, indicator_of_mem h]
    unfold weight r P
    ring
  · have e : (fun t : ℝ => cut d a (Fin.cons t y)) = fun _ => 0 := by
      funext t
      apply indicator_of_notMem
      intro hx
      apply h
      simp only [OMA.S_mo_279498.stdSimplex, mem_setOf_eq, Fin.forall_fin_succ,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hx
      exact ⟨hx.1.2, by linarith [hx.1.1, hx.2]⟩
    rw [e, cut, indicator_of_notMem h]
    simp

private theorem dirPos {n : ℕ} {d : ℝ} {a : Fin n → ℝ}
    (hd : -1 < d) (ha : ∀ i, -1 < a i) : 0 < dirichletBeta n d a := by
  have H : ∀ i, 0 < a i + 1 := fun i => by linarith [ha i]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (H i)))
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun i _ => (H i).le)))

private theorem dirInt {n : ℕ} {d : ℝ} {a : Fin n → ℝ}
    (hd : -1 < d) (ha : ∀ i, -1 < a i) :
    (∫ x, cut d a x) = dirichletBeta n d a := by
  induction n generalizing d with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), integral_dirac]
    simp [cut, OMA.S_mo_279498.stdSimplex, weight, dirichletBeta,
      (Real.Gamma_pos_of_pos (show 0 < d + 1 by linarith)).ne']
  | succ n ih =>
    let b (i : Fin n) := a i.succ
    let p := d + a 0 + 1
    let B := Real.Gamma (a 0 + 1) * Real.Gamma (d + 1) / Real.Gamma (p + 1)
    have hp : -1 < p := by unfold p; linarith [ha 0]
    have hb : ∀ i, -1 < b i := fun i => ha i.succ
    have hi := ih hp hb
    have hi' : Integrable (cut p b) := by
      by_contra h
      exact (dirPos hp hb).ne' (hi.symm.trans (integral_undef h))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have he : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
    let F : ℝ × (Fin n → ℝ) → ℝ := (cut d a) ∘ e
    have heq (t : ℝ) (y : Fin n → ℝ) : F (t,y) = cut d a (Fin.cons t y) := by
      simp [F, e, Fin.insertNthEquiv, Fin.insertNth_zero]
    have hf : Integrable F (volume.prod volume) := by
      have hm : Measurable F :=
        ((weight_meas d a).indicator (compactS _).measurableSet).comp e.measurable
      apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      constructor
      · filter_upwards [sum_ne_one_ae n] with y hy
        simp_rw [heq]
        exact (slice hd (ha 0) y hy).1
      · apply (hi'.const_mul B).congr
        filter_upwards [sum_ne_one_ae n] with y hy
        simp_rw [heq, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _ _)]
        exact (slice hd (ha 0) y hy).2.symm
    rw [← he.integral_comp' (cut d a)]
    change (∫ z, F z ∂volume.prod volume) = _
    rw [integral_prod_symm F hf]
    calc
      _ = ∫ y, B * cut p b y := by
        apply integral_congr_ae
        filter_upwards [sum_ne_one_ae n] with y hy
        simp_rw [heq]
        exact (slice hd (ha 0) y hy).2
      _ = _ := by
        rw [integral_const_mul, hi, dirichletBeta, dirichletBeta, Fin.prod_univ_succ,
          Fin.sum_univ_succ]
        have E : d + 1 + (a 0 + 1 + ∑ i : Fin n, (a i.succ + 1)) =
            p + 1 + ∑ i, (b i + 1) := by unfold p b; ring
        rw [E]
        have hn := (Real.Gamma_pos_of_pos (show 0 < p + 1 by linarith)).ne'
        unfold B b
        rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hn]
        ring

private theorem wInt {n : ℕ} {d : ℝ} {a : Fin n → ℝ}
    (hd : -1 < d) (ha : ∀ i, -1 < a i) :
    (∫ x in OMA.S_mo_279498.stdSimplex n, weight d a x) = dirichletBeta n d a := by
  rw [← integral_indicator (compactS n).measurableSet]
  exact dirInt hd ha

private theorem wIntegrable {n : ℕ} {d : ℝ} {a : Fin n → ℝ}
    (hd : -1 < d) (ha : ∀ i, -1 < a i) :
    IntegrableOn (weight d a) (OMA.S_mo_279498.stdSimplex n) := by
  by_contra h
  exact (dirPos hd ha).ne' ((wInt hd ha).symm.trans (integral_undef h))

private theorem linearPos {n : ℕ} {c x : Fin n → ℝ}
    (hc : ∀ i, c i < 1) (hx : x ∈ OMA.S_mo_279498.stdSimplex n) :
    0 < 1 - ∑ i, c i * x i := by
  apply sub_pos.mpr
  by_cases h : ∃ i, 0 < x i
  · obtain ⟨i, hi⟩ := h
    exact lt_of_lt_of_le (Finset.sum_lt_sum
      (fun j _ => mul_le_of_le_one_left (hx.1 j) (hc j).le)
      ⟨i, Finset.mem_univ i, mul_lt_of_lt_one_left hi (hc i)⟩) hx.2
  · push Not at h
    simp [show ∀ i, x i = 0 from fun i => le_antisymm (h i) (hx.1 i)]

private theorem genPos {n m : ℕ} (d : ℝ) (g : Fin m → ℝ)
    (a : Fin n → ℝ) (c : Fin m → Fin n → ℝ)
    (hd : -1 < d) (ha : ∀ i, -1 < a i) (hc : ∀ s j, c s j < 1) :
    0 < genLauricella n m d g a c := by
  let G (x : Fin n → ℝ) := ∏ s, (1 - ∑ j, c s j * x j) ^ g s
  have hG : ContinuousOn G (OMA.S_mo_279498.stdSimplex n) := by
    apply continuousOn_finsetProd
    intro s _
    apply ContinuousOn.rpow_const (by fun_prop)
    exact fun x hx => Or.inl (linearPos (hc s) hx).ne'
  obtain ⟨z,hz,hmin⟩ := (compactS n).exists_isMinOn
    ⟨0, by simp [OMA.S_mo_279498.stdSimplex]⟩ hG
  have hp : 0 < G z := Finset.prod_pos fun s _ => Real.rpow_pos_of_pos (linearPos (hc s) hz) _
  have hi := wIntegrable hd ha
  have h := setIntegral_mono_on (hi.mul_const (G z)) (hi.mul_continuousOn hG (compactS n))
    (compactS n).measurableSet (fun x hx => mul_le_mul_of_nonneg_left (hmin hx)
      (weight_nonneg d a hx))
  rw [integral_mul_const, wInt hd ha] at h
  apply lt_of_lt_of_eq ((mul_pos (dirPos hd ha) hp).trans_le h)
  unfold genLauricella
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [G, weight]; ring

private theorem multiSum {m : ℕ} {f : Fin m → ℕ → ℝ} {g : Fin m → ℝ}
    (h : ∀ s, HasSum (f s) (g s)) :
    HasSum (fun k : Fin m → ℕ => ∏ s, f s (k s)) (∏ s, g s) := by
  induction m with
  | zero => simpa using (hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ)))
  | succ m ih =>
    have h' := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    have H := (h 0).mul h' ((h 0).summable.norm.mul_norm h'.summable.norm).of_norm
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ℕ)).hasSum_iff]
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv] using H

private def cf (g c : ℝ) (k : ℕ) := (-1 : ℝ)^k * Ring.choose g k * c^k

private theorem binSum (g c x : ℝ) (hc : |c| < 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => cf g c k * x^k) ((1 - c*x)^g) := by
  have hm : -(c*x) ∈ Metric.eball (0 : ℝ) 1 := by
    have hh : |c*x| < 1 := by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans_lt hc
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hh
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := g)).hasSum_sub hm
  simp only [sub_zero, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, ← sub_eq_add_neg] at h
  apply h.congr_fun
  intro k
  rw [neg_eq_neg_one_mul (c*x), mul_pow, mul_pow, cf]
  ring

private theorem moment {d : ℝ} {a : Fin 1 → ℝ} (hd : -1 < d) (ha : -1 < a 0)
    (l : ℕ) :
    (∫ x in OMA.S_mo_279498.stdSimplex 1, x 0 ^ l * weight d a x) =
      Real.Gamma (d + 1) * Real.Gamma (a 0 + 1 + (l : ℝ)) /
        Real.Gamma (d + 2 + a 0 + (l : ℝ)) := by
  have hz : ∀ᵐ x : Fin 1 → ℝ, x 0 ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact Measure.pi_hyperplane (fun _ : Fin 1 => (volume : Measure ℝ)) 0 0
  have h := wInt (a := fun _ : Fin 1 => a 0 + (l : ℝ)) hd
    (fun _ => by linarith [Nat.cast_nonneg (α := ℝ) l])
  simp only [dirichletBeta, Fin.prod_univ_one, Fin.sum_univ_one] at h
  rw [show a 0 + 1 + (l : ℝ) = a 0 + l + 1 by ring,
    show d + 2 + a 0 + (l : ℝ) = d + 1 + (a 0 + l + 1) by ring, ← h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem (compactS 1).measurableSet] with x hx hm
  have hp := lt_of_le_of_ne (hm.1 0) hx.symm
  simp only [weight, Fin.sum_univ_one, Fin.prod_univ_one, Real.rpow_add hp, Real.rpow_natCast]
  ring

private theorem seriesSum (m : ℕ) (d : ℝ) (g : Fin m → ℝ)
    (a : Fin 1 → ℝ) (c : Fin m → Fin 1 → ℝ)
    (hd : -1 < d) (ha : -1 < a 0) (hc : ∀ s, |c s 0| < 1) :
    HasSum (fun k : Fin m → ℕ =>
      (∏ s, cf (g s) (c s 0) (k s)) *
      (Real.Gamma (d + 1) * Real.Gamma (a 0 + 1 + ∑ s, (k s : ℝ)) /
        Real.Gamma (d + 2 + a 0 + ∑ s, (k s : ℝ)))) (genLauricella 1 m d g a c) := by
  let C (k : Fin m → ℕ) := ∏ s, cf (g s) (c s 0) (k s)
  let F (k : Fin m → ℕ) (x : Fin 1 → ℝ) := C k * (x 0 ^ (∑ s, k s) * weight d a x)
  have coeff : Summable (fun k => ‖C k‖) := by
    have h := multiSum (fun s => binSum (g s) (c s 0) 1 (hc s) ⟨zero_le_one, le_rfl⟩)
    simpa [C] using h.summable.norm
  have hx1 (x : Fin 1 → ℝ) (hx : x ∈ OMA.S_mo_279498.stdSimplex 1) :
      x 0 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 0, by simpa using hx.2⟩
  have he (k : Fin m → ℕ) : (∫ x in OMA.S_mo_279498.stdSimplex 1, F k x) =
      C k * (Real.Gamma (d + 1) * Real.Gamma (a 0 + 1 + ∑ s, (k s : ℝ)) /
        Real.Gamma (d + 2 + a 0 + ∑ s, (k s : ℝ))) := by
    unfold F
    rw [integral_const_mul, moment hd ha, Nat.cast_sum]
  rw [← funext he]
  unfold genLauricella
  apply hasSum_integral_of_dominated_convergence
    (fun k x => ‖C k‖ * weight d a x) (F := F)
  · intro k
    apply Measurable.aestronglyMeasurable
    unfold F weight
    fun_prop
  · intro k
    filter_upwards [ae_restrict_mem (compactS 1).measurableSet] with x hx
    have h := hx1 x hx
    dsimp only [F]
    rw [norm_mul, norm_mul, Real.norm_eq_abs (x 0 ^ _), Real.norm_eq_abs (weight d a x),
      abs_of_nonneg (weight_nonneg d a hx), abs_of_nonneg (pow_nonneg h.1 _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (weight_nonneg d a hx) (pow_le_one₀ h.1 h.2)) (norm_nonneg _)
  · exact Eventually.of_forall fun x => coeff.mul_right _
  · simp_rw [tsum_mul_right]
    exact (wIntegrable hd (a := a) (fun i => by fin_cases i; exact ha)).const_mul _
  · filter_upwards [ae_restrict_mem (compactS 1).measurableSet] with x hx
    have h := (multiSum (fun s => binSum (g s) (c s 0) (x 0) (hc s) (hx1 x hx))).mul_right
      (weight d a x)
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc] at h
    convert h using 1
    · rfl
    simp only [weight, Fin.sum_univ_one, Fin.prod_univ_one]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_279498.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, seriesSum⟩
  · intro n d g a c
    simp [genLauricella, lauricellaFDEuler]
  · intro n m d g a c σ
    unfold genLauricella
    apply integral_congr_ae
    filter_upwards with x
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp σ (fun s => (1 - ∑ j, c s j * x j) ^ g s)]
  · intro n m d g a c h
    simp [genLauricella, Fin.prod_univ_castSucc, h]
  · intro n d g₁ g₂ a c hc
    unfold genLauricella lauricellaFDEuler
    apply setIntegral_congr_fun (compactS n).measurableSet
    intro x hx
    simp [Fin.prod_univ_two, Real.rpow_add (linearPos hc hx)]
  · intro n d a hd ha
    constructor
    · simpa [genLauricella, weight] using wInt hd ha
    · intro m g
      simpa [genLauricella, weight] using wInt hd ha
  · intro n m d g a c
    exact genPos d g a c

