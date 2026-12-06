import OMAStatements.S_mo_417118

/-!
# Mean value theorem for Dirichlet series: the sharp coefficient fails

Credit: @apullin

At time 2π, Fourier duality would give a sampling inequality on the logarithmic
grid with weights asymptotic to its cell lengths. The summable cell errors allow
the resulting point evaluation bound to pass to a weighted closure. Analytic
continuation puts arbitrary real modulations in that closure; their averages
keep their value at the first sample while their squared integrals tend to zero.
-/

open Complex MeasureTheory Set Filter Asymptotics
open scoped FourierTransform SchwartzMap Topology
open FourierTransform

namespace DirichletSharp

noncomputable section

private def B : ℝ := 2 * Real.pi

private theorem B_pos : 0 < B := mul_pos (by norm_num) Real.pi_pos

private def phase (t x : ℝ) : ℂ := Complex.exp ((↑(-B * t * x) : ℂ) * I)

private def node (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1)

private def wt (A : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1 + A)⁻¹

private theorem wt_pos {A : ℝ} (hA : 1 ≤ A) (n : ℕ) : 0 < wt A n := by
  unfold wt
  positivity

private theorem fourier_phase (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕 f) x = ∫ t : ℝ, phase t x * f t := by
  change 𝓕 (f : ℝ → ℂ) x = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp [phase, B, neg_mul, smul_eq_mul]

private theorem parseval_sq (f : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, ‖(𝓕 f) x‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have he (g : 𝓢(ℝ, ℂ)) : ‖g.toLp 2‖ = Real.sqrt (∫ x : ℝ, ‖g x‖ ^ 2) := by
    rw [SchwartzMap.norm_toLp' (by norm_num : (2 : ENNReal) ≠ 0) (by simp)]
    rw [Real.sqrt_eq_rpow]
    norm_num only [ENNReal.toReal_ofNat, invOf_eq_inv]
    congr 1
    congr 1
    ext x
    exact Real.rpow_natCast _ _
  have h := SchwartzMap.norm_fourier_toL2_eq f
  rw [he, he] at h
  exact Real.sqrt_inj (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) |>.mp h

private theorem phase_cpow {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (n : ℂ) ^ (-((↑(t * B) : ℂ) * I)) = phase t (Real.log (n : ℝ)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hnC]
  unfold phase
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using
      (Complex.ofReal_log (Nat.cast_nonneg n : 0 ≤ (n : ℝ))).symm
  rw [hlog]
  push_cast
  congr 1
  ring

private theorem sum_shift {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ n ∈ Finset.range N, f (n + 1) := by
  refine Finset.sum_bij' (fun n _ => n - 1) (fun n _ => n + 1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Finset.mem_Icc, Finset.mem_range]
  all_goals try (intro; omega)
  · intro a ha
    congr 1
    omega

private theorem rescale (h : type_of% @OMA.S_mo_417118.main) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N (a : ℕ → ℂ),
      (∫ t : ℝ in Ioc 0 1, ‖∑ n ∈ Finset.range N, a n * phase t (node n)‖ ^ 2) ≤
        ∑ n ∈ Finset.range N, ((n : ℝ) + 1 + A) * ‖a n‖ ^ 2 := by
  obtain ⟨c₀, c₂, h⟩ := h
  let A := max 1 (c₀ + c₂ / B)
  refine ⟨A, le_max_left _ _, fun N a => ?_⟩
  let H : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 N,
    a (n - 1) * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2
  have he : (∫ t : ℝ in Ioc 0 1,
      ‖∑ n ∈ Finset.range N, a n * phase t (node n)‖ ^ 2) =
      B⁻¹ * ∫ t in (0 : ℝ)..B, H t := by
    have he' (t : ℝ) : H (t * B) =
        ‖∑ n ∈ Finset.range N, a n * phase t (node n)‖ ^ 2 := by
      unfold H
      rw [sum_shift]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      congr 2
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Nat.cast_one, ← Nat.cast_add, phase_cpow (Nat.succ_ne_zero n), node]
      norm_cast
    simp_rw [← he']
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_mul_right H B_pos.ne', zero_mul, one_mul, smul_eq_mul]
  have hh := h B B_pos N (fun n => a (n - 1))
  change (∫ t in (0 : ℝ)..B, H t) ≤ _ at hh
  rw [he]
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr B_pos.le)).trans
  rw [Finset.mul_sum, sum_shift]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have ha : B⁻¹ * (c₀ * B + 2 * Real.pi * ((n : ℝ) + 1) + c₂) ≤
      (n : ℝ) + 1 + A := by
    change B⁻¹ * (c₀ * B + B * ((n : ℝ) + 1) + c₂) ≤ _
    have heq : B⁻¹ * (c₀ * B + B * ((n : ℝ) + 1) + c₂) =
        (n : ℝ) + 1 + (c₀ + c₂ / B) := by
      field_simp [B_pos.ne']
      ring
    rw [heq]
    exact add_le_add_right (le_max_right (1 : ℝ) (c₀ + c₂ / B)) _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)

/-- Dualize the rescaled bound by inserting the conjugate sample values as coefficients. -/
private theorem sampling {A : ℝ} (hA : 1 ≤ A)
    (h : ∀ N (a : ℕ → ℂ),
      (∫ t : ℝ in Ioc 0 1, ‖∑ n ∈ Finset.range N, a n * phase t (node n)‖ ^ 2) ≤
        ∑ n ∈ Finset.range N, ((n : ℝ) + 1 + A) * ‖a n‖ ^ 2)
    (f : 𝓢(ℝ, ℂ)) (hf : Function.support f ⊆ Ioc 0 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, wt A n * ‖(𝓕 f) (node n)‖ ^ 2) ≤
      ∫ x : ℝ, ‖(𝓕 f) x‖ ^ 2 := by
  let F := 𝓕 f
  let a : ℕ → ℂ := fun n => (wt A n : ℂ) * star (F (node n))
  let S : ℝ → ℂ := fun t => ∑ n ∈ Finset.range N, a n * phase t (node n)
  let Q := ∑ n ∈ Finset.range N, wt A n * ‖F (node n)‖ ^ 2
  change Q ≤ ∫ x : ℝ, ‖(𝓕 f) x‖ ^ 2
  have hS : Continuous S := by unfold S; unfold phase; fun_prop
  have hiS : IntegrableOn (fun t => ‖S t‖ ^ 2) (Ioc (0 : ℝ) 1) :=
    (hS.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hif : Integrable (fun t => ‖f t‖ ^ 2) := (f.memLp 2).integrable_norm_pow (by decide)
  have hiSf : IntegrableOn (fun t => S t * f t) (Ioc (0 : ℝ) 1) :=
    (hS.mul f.continuous).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hSa : (∫ t : ℝ in Ioc 0 1, ‖S t‖ ^ 2) ≤ Q := by
    refine (h N a).trans_eq ?_
    refine Finset.sum_congr rfl fun n hn => ?_
    have hp : 0 < (n : ℝ) + 1 + A := by positivity
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, wt]
    rw [abs_of_pos (inv_pos.mpr hp)]
    field_simp [hp.ne']
  have hQ : (∫ t : ℝ in Ioc 0 1, (S t * f t).re) = Q := by
    change (∫ t : ℝ in Ioc 0 1, RCLike.re (S t * f t)) = Q
    rw [integral_re hiSf]
    change (∫ t : ℝ in Ioc 0 1, S t * f t).re = Q
    simp only [S, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
      change Complex.reLm (∑ n ∈ Finset.range N,
        a n * ∫ t : ℝ in Ioc 0 1, phase t (node n) * f t) = Q
      rw [map_sum]
      unfold Q
      refine Finset.sum_congr rfl fun n hn => ?_
      have he : (∫ t : ℝ in Ioc 0 1, phase t (node n) * f t) = F (node n) := by
        change _ = (𝓕 f) (node n)
        rw [fourier_phase]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        have h0 : f t = 0 := by
          by_contra hh
          exact ht (hf hh)
        simp [h0]
      rw [he]
      simp [a, mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · intro n hn
      have hc : Continuous (fun t : ℝ => a n * (phase t (node n) * f t)) := by
        have hz : Continuous (fun t : ℝ => phase t (node n)) := by unfold phase; fun_prop
        exact continuous_const.mul (hz.mul f.continuous)
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [parseval_sq]
  have hab : (∫ t : ℝ in Ioc 0 1, ‖f t‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have h0 : f t = 0 := by
      by_contra hh
      exact ht (hf hh)
    simp [h0]
  have hineq : (2 : ℝ) * (∫ t : ℝ in Ioc 0 1, (S t * f t).re) ≤
      (∫ t : ℝ in Ioc 0 1, ‖S t‖ ^ 2) + (∫ t : ℝ in Ioc 0 1, ‖f t‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_add hiS hif.integrableOn]
    refine integral_mono (hiSf.re.const_mul 2) (hiS.add hif.integrableOn) fun t => ?_
    have hh := Complex.re_le_norm (S t * f t)
    rw [norm_mul] at hh
    nlinarith [sq_nonneg (‖S t‖ - ‖f t‖)]
  linarith

private theorem node_nn (n : ℕ) : 0 ≤ node n := by
  unfold node
  exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem node_mono : Monotone node := by
  intro n m h
  exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.succ_le_succ h))

private theorem node_tendsto : Tendsto node atTop atTop := by
  unfold node
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

private theorem node_gap (n : ℕ) : node (n + 1) - node n ≤ ((n : ℝ) + 1)⁻¹ := by
  unfold node
  rw [← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

private def err (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ)

private theorem err_nn (n : ℕ) : 0 ≤ err n := by unfold err; positivity

private theorem err_summable : Summable err := by
  have hh := (Real.summable_nat_rpow (p := -(3 / 2))).2 (by norm_num)
  change Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hh

private theorem exp_node_bound (n : ℕ) :
    Real.exp (node (n + 1) / 4) ^ 2 * (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 2 * err n := by
  let r := (n : ℝ) + 1
  have hr : 0 < r := by positivity
  have hr1 : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : node (n + 1) = Real.log (r + 1) := by simp [node, r, add_assoc]
  have he : Real.exp (node (n + 1) / 4) ^ 2 = (r + 1) ^ (1 / 2 : ℝ) := by
    rw [hlog, pow_two, ← Real.exp_add, Real.rpow_def_of_pos (by positivity : 0 < r + 1)]
    congr 1
    ring
  have he' : (r + 1) ^ (1 / 2 : ℝ) ≤ 2 * r ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    calc
      Real.sqrt (r + 1) ≤ Real.sqrt (4 * r) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt r := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hpow : r ^ (1 / 2 : ℝ) * r⁻¹ ^ 2 = err n := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    norm_num [err, r]
  rw [he]
  calc
    _ ≤ (2 * r ^ (1 / 2 : ℝ)) * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_right he' (sq_nonneg _)
    _ = _ := by rw [mul_assoc, hpow]

/-- A cell in the logarithmic grid has length at most the reciprocal of its left index.
    The loss from sampling at the endpoint is summable in the weighted norm. -/
private theorem cell_quad {A M : ℝ} (hA : 1 ≤ A) (hM : 0 ≤ M)
    (F F' : ℝ → ℂ) (hd : ∀ x, HasDerivAt F (F' x) x)
    (hb : ∀ x ≥ 0, ‖F x‖ ≤ M * Real.exp (x / 4) ∧ ‖F' x‖ ≤ M * Real.exp (x / 4))
    (n : ℕ) :
    (∫ x in node n..node (n + 1), ‖F x‖ ^ 2) ≤
      wt A n * ‖F (node n)‖ ^ 2 + 2 * (A + 2) * M ^ 2 * err n := by
  let a := node n
  let b := node (n + 1)
  let L := M * Real.exp (b / 4)
  let d := ((n : ℝ) + 1)⁻¹
  let U := ‖F a‖
  have hL : 0 ≤ L := by positivity
  have hab : a ≤ b := node_mono (Nat.le_succ n)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd' : b - a ≤ d := node_gap n
  have hbound (x : ℝ) (hx : x ∈ Icc a b) : ‖F x‖ ≤ L ∧ ‖F' x‖ ≤ L := by
    have hh := hb x ((node_nn n).trans hx.1)
    have hh' : M * Real.exp (x / 4) ≤ L := by
      dsimp [L]
      gcongr
      exact hx.2
    exact ⟨hh.1.trans hh', hh.2.trans hh'⟩
  have hU : U ≤ L := (hbound _ (left_mem_Icc.mpr hab)).1
  have hdiff (x : ℝ) (hx : x ∈ Icc a b) : ‖F x - F a‖ ≤ L * d := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => (hbound x hx).2)
      (convex_Icc a b) (left_mem_Icc.mpr hab) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL)
  have h_sq (x : ℝ) (hx : x ∈ Icc a b) : ‖F x‖ ^ 2 ≤ U ^ 2 + 2 * L ^ 2 * d := by
    have hh : ‖F x‖ - U ≤ L * d :=
      (norm_sub_norm_le (F x) (F a)).trans (hdiff x hx)
    have hsum : 0 ≤ ‖F x‖ + U := by positivity
    have hh' : ‖F x‖ + U ≤ 2 * L := by linarith [(hbound x hx).1]
    calc
      _ = U ^ 2 + (‖F x‖ - U) * (‖F x‖ + U) := by ring
      _ ≤ U ^ 2 + (L * d) * (2 * L) :=
        add_le_add_right (mul_le_mul hh hh' hsum (mul_nonneg hL hd0)) _
      _ = _ := by ring
  have hwt : d - wt A n ≤ A * d ^ 2 := by
    dsimp [d, wt]
    have hr : 0 < (n : ℝ) + 1 := by positivity
    have hrA : 0 < (n : ℝ) + 1 + A := by positivity
    have hh : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 1 + A)⁻¹ =
        A * ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1 + A)⁻¹ := by
      field_simp [hr.ne', hrA.ne']
      ring
    rw [hh, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (by linarith))
      (mul_nonneg (by linarith) (inv_nonneg.mpr hr.le))
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have he :
      L ^ 2 * d ^ 2 ≤ M ^ 2 * (2 * err n) := by
    dsimp [L, d, b]
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_node_bound n) (sq_nonneg _)
  change (∫ x in a..b, ‖F x‖ ^ 2) ≤ wt A n * U ^ 2 + _
  calc
    _ ≤ ∫ x in a..b, (U ^ 2 + 2 * L ^ 2 * d) :=
      intervalIntegral.integral_mono_on hab ((hcont.norm.pow 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) h_sq
    _ = (b - a) * (U ^ 2 + 2 * L ^ 2 * d) := by simp [intervalIntegral.integral_const]; ring
    _ ≤ d * (U ^ 2 + 2 * L ^ 2 * d) := mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = wt A n * U ^ 2 + (d - wt A n) * U ^ 2 + 2 * (L ^ 2 * d ^ 2) := by ring
    _ ≤ wt A n * U ^ 2 + (A * d ^ 2) * L ^ 2 + 2 * (L ^ 2 * d ^ 2) := by
      exact add_le_add_left (add_le_add_right (mul_le_mul hwt (pow_le_pow_left₀
        (norm_nonneg _) hU 2) (sq_nonneg _) (by positivity)) _) _
    _ = wt A n * U ^ 2 + (A + 2) * (L ^ 2 * d ^ 2) := by ring
    _ ≤ _ := by
      calc
        _ ≤ wt A n * U ^ 2 + (A + 2) * (M ^ 2 * (2 * err n)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity)) _
        _ = _ := by ring

private def tailErr (N : ℕ) : ℝ := (∑' n, err n) - ∑ n ∈ Finset.range N, err n

private theorem tailErr_nn (N : ℕ) : 0 ≤ tailErr N :=
  sub_nonneg.mpr (err_summable.sum_le_tsum _ (fun n _ => err_nn n))

private theorem tailErr_zero : Tendsto tailErr atTop (𝓝 0) := by
  have hh : Tendsto (fun _ : ℕ => ∑' n, err n) atTop (𝓝 (∑' n, err n)) := tendsto_const_nhds
  have ht := hh.sub (err_summable.hasSum.tendsto_sum_nat)
  rw [sub_self] at ht
  exact ht

private theorem tendsto_Iic {F : ℝ → ℝ} (hF : Integrable F) :
    Tendsto (fun n => ∫ x in Iic (node n), F x) atTop (𝓝 (∫ x, F x)) := by
  have hUnion : (⋃ n, Iic (node n)) = univ := by
    apply eq_univ_of_forall
    intro x
    rcases (eventually_atTop.mp (node_tendsto.eventually_ge_atTop x)) with ⟨n, hn⟩
    exact mem_iUnion.2 ⟨n, hn n le_rfl⟩
  have hh := tendsto_setIntegral_of_monotone (f := F)
    (fun n : ℕ => measurableSet_Iic (a := node n))
    (fun n m h => Iic_subset_Iic.2 (node_mono h)) hF.integrableOn
  rwa [hUnion, setIntegral_univ] at hh

/-- After subtracting the common continuous tail, the first sample is bounded by
    a truncated integral and a remainder that tends to zero. -/
private theorem truncated_atom {A M : ℝ} (hA : 1 ≤ A) (hM : 0 ≤ M)
    (F F' : ℝ → ℂ) (hd : ∀ x, HasDerivAt F (F' x) x)
    (hb : ∀ x ≥ 0, ‖F x‖ ≤ M * Real.exp (x / 4) ∧ ‖F' x‖ ≤ M * Real.exp (x / 4))
    (hi : Integrable (fun x => ‖F x‖ ^ 2))
    (h : ∀ N, (∑ n ∈ Finset.range N, wt A n * ‖F (node n)‖ ^ 2) ≤ ∫ x, ‖F x‖ ^ 2)
    {N : ℕ} (hN : 0 < N) :
    wt A 0 * ‖F 0‖ ^ 2 ≤ (∫ x in Iic (node N), ‖F x‖ ^ 2) +
      2 * (A + 2) * M ^ 2 * tailErr N := by
  let S := fun K : ℕ => ∑ n ∈ Finset.range K, wt A n * ‖F (node n)‖ ^ 2
  let J := fun K : ℕ => ∫ x in Iic (node K), ‖F x‖ ^ 2
  let C := 2 * (A + 2) * M ^ 2
  have hC : 0 ≤ C := by positivity
  have hstep (K : ℕ) : J (K + 1) ≤ J K + (S (K + 1) - S K) +
      C * (tailErr K - tailErr (K + 1)) := by
    have he : J (K + 1) = J K + ∫ x in node K..node (K + 1), ‖F x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (node_mono (Nat.le_succ K))]
      have heq : Iic (node K) ∪ Ioc (node K) (node (K + 1)) = Iic (node (K + 1)) :=
        by
          ext x
          simp only [mem_union, mem_Iic, mem_Ioc]
          constructor
          · rintro (hx | hx)
            · exact hx.trans (node_mono (Nat.le_succ K))
            · exact hx.2
          · intro hx
            rcases le_or_gt x (node K) with h₁ | h₁
            · exact Or.inl h₁
            · exact Or.inr ⟨h₁, hx⟩
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
        heq]
    have hS : S (K + 1) - S K = wt A K * ‖F (node K)‖ ^ 2 := by
      dsimp [S]; rw [Finset.sum_range_succ]; ring
    have ht : tailErr K - tailErr (K + 1) = err K := by
      dsimp [tailErr]; rw [Finset.sum_range_succ]; ring
    rw [he, hS, ht]
    have hh := cell_quad hA hM F F' hd hb K
    change _ ≤ _ + C * err K at hh
    linarith
  have hind (K : ℕ) (hK : N ≤ K) :
      J K + S N ≤ J N + S K + C * tailErr N - C * tailErr K := by
    induction K, hK using Nat.le_induction with
    | base => ring_nf; rfl
    | succ K hK IH =>
      have hh := hstep K
      linarith
  have hlim : J N + C * tailErr N ≥ S N := by
    have hh : ∀ᶠ K in atTop, J K + S N ≤
        J N + (∫ x, ‖F x‖ ^ 2) + C * tailErr N := by
      filter_upwards [eventually_ge_atTop N] with K hK
      have he := hind K hK
      have hnn := mul_nonneg hC (tailErr_nn K)
      have hSK : S K ≤ _ := h K
      linarith
    have hconv := (tendsto_Iic hi).add_const (S N)
    have hp := le_of_tendsto hconv hh
    linarith
  have hzero : wt A 0 * ‖F 0‖ ^ 2 ≤ S N := by
    have hh : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.2 hN
    simpa [S, node] using Finset.single_le_sum
      (s := Finset.range N) (f := fun n => wt A n * ‖F (node n)‖ ^ 2)
      (fun n _ => mul_nonneg (wt_pos hA n).le (sq_nonneg _)) hh
  exact hzero.trans hlim

private abbrev BC := BoundedContinuousFunction ℝ ℂ

private abbrev Space := BC × BC

private def weight (x : ℝ) : ℝ :=
  Real.exp (-max x 0 / 4) / (1 + x ^ 2)

private theorem weight_pos (x : ℝ) : 0 < weight x := by
  unfold weight
  positivity

private theorem weight_cont : Continuous weight := by
  unfold weight
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  positivity

private def strip : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ 1 / 4}

private theorem strip_real (t : ℝ) : (t : ℂ) ∈ strip := by simp [strip]

private theorem convex_strip : Convex ℝ strip :=
  (convex_halfSpace_ge Complex.imLm.isLinear 0).inter
    (convex_halfSpace_le Complex.imLm.isLinear (1 / 4))

private def freq (x : ℝ) : ℂ := -(x : ℂ) * I

private def ew (z : ℂ) (x : ℝ) : ℂ := (weight x : ℂ) * Complex.exp (z * freq x)

private theorem norm_freq (x : ℝ) : ‖freq x‖ = |x| := by
  simp [freq, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_ew {z : ℂ} (hz : z ∈ strip) (x : ℝ) :
    ‖ew z x‖ ≤ ((1 + x ^ 2))⁻¹ := by
  obtain ⟨h1, h2⟩ := hz
  have h : z.im * x ≤ max x 0 / 4 := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx]
      nlinarith [mul_le_mul_of_nonneg_right h2 hx]
    · rw [max_eq_right hx, zero_div]
      exact mul_nonpos_of_nonneg_of_nonpos h1 hx
  have he : (z * freq x).re = z.im * x := by simp [freq, mul_re, mul_im]
  rw [ew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos x),
    Complex.norm_exp, he, weight, div_mul_eq_mul_div, ← Real.exp_add]
  have hh : Real.exp (-max x 0 / 4 + z.im * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  simpa [one_div] using div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 1 + x ^ 2)

private theorem norm_ew_pow {z : ℂ} (hz : z ∈ strip) (k : ℕ) (hk : k ≤ 2) (x : ℝ) :
    ‖freq x ^ k * ew z x‖ ≤ 1 := by
  rw [norm_mul, norm_pow, norm_freq]
  refine (mul_le_mul_of_nonneg_left (norm_ew hz x) (pow_nonneg (abs_nonneg x) _)).trans ?_
  rw [← div_eq_mul_inv]
  apply (div_le_one (by positivity)).2
  interval_cases k
  · simp [sq_nonneg]
  · simp only [pow_one]
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  · simp [sq_abs]

private def expBC (k : ℕ) (hk : k ≤ 2) (z : ℂ) : BC := by
  classical
  exact if h : z ∈ strip then
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => freq x ^ k * ew z x)
      (by have h := weight_cont; unfold ew freq; fun_prop) 1 (norm_ew_pow h k hk)
  else 0

private theorem expBC_apply (k : ℕ) (hk : k ≤ 2) {z : ℂ} (h : z ∈ strip) (x : ℝ) :
    expBC k hk z x = freq x ^ k * ew z x := by
  classical
  rw [expBC, dif_pos h]
  rfl

private theorem ew_deriv (k : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun u => freq x ^ k * ew u x) (freq x ^ (k + 1) * ew z x) z := by
  have h₁ : HasDerivAt (fun u : ℂ => u * freq x) (freq x) z := by
    simpa using (hasDerivAt_id z).mul_const (freq x)
  have h₂ := (h₁.cexp.const_mul (weight x : ℂ)).const_mul (freq x ^ k)
  have he : freq x ^ k * ((weight x : ℂ) * (Complex.exp (z * freq x) * freq x)) =
      freq x ^ (k + 1) * ew z x := by rw [pow_succ, ew]; ring
  rw [he] at h₂
  exact h₂

private theorem expBC_deriv {z : ℂ} (hz : z ∈ strip) :
    HasDerivWithinAt (expBC 0 (by decide)) (expBC 1 (by decide) z) strip z := by
  have hl (u : ℂ) (hu : u ∈ strip) (x : ℝ) :
      ‖freq x ^ 1 * ew u x - freq x ^ 1 * ew z x‖ ≤ ‖u - z‖ := by
    simpa only [one_mul] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ => (ew_deriv 1 y x).hasDerivWithinAt)
        (fun _ hy => norm_ew_pow hy 2 (by decide) x) convex_strip hz hu
  have hr (u : ℂ) (hu : u ∈ strip) (x : ℝ) :
      ‖ew u x - ew z x - (u - z) * (freq x ^ 1 * ew z x)‖ ≤ ‖u - z‖ ^ 2 := by
    let s := strip ∩ Metric.closedBall z ‖u - z‖
    have hs : Convex ℝ s := convex_strip.inter (convex_closedBall _ _)
    have hzs : z ∈ s := ⟨hz, Metric.mem_closedBall_self (norm_nonneg _)⟩
    have hus : u ∈ s := ⟨hu, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
    let H := fun y : ℂ => freq x ^ 0 * ew y x - (y - z) * (freq x ^ 1 * ew z x)
    have hd (y : ℂ) :
        HasDerivAt H (freq x ^ 1 * ew y x - freq x ^ 1 * ew z x) y := by
      have h := (ew_deriv 0 y x).fun_sub (((hasDerivAt_id y).sub_const z).mul_const
        (freq x ^ 1 * ew z x))
      simpa only [H, Nat.zero_add, id_eq, one_mul] using h
    have hnorm (y : ℂ) (hy : y ∈ s) :
        ‖freq x ^ 1 * ew y x - freq x ^ 1 * ew z x‖ ≤ ‖u - z‖ :=
      (hl y hy.1 x).trans (by simpa [dist_eq_norm] using hy.2)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hd y).hasDerivWithinAt) hnorm hs hzs hus
    have he : H u - H z = ew u x - ew z x - (u - z) * (freq x ^ 1 * ew z x) := by
      dsimp [H]
      ring
    rw [he, ← pow_two] at hh
    exact hh
  apply HasDerivWithinAt.of_isLittleO
  refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
  have hclose : ∀ᶠ u in 𝓝[strip] z, ‖u - z‖ < ε := by
    have hh : Metric.ball z ε ∈ 𝓝[strip] z :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε)
    filter_upwards [hh] with u hu
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hu)
  filter_upwards [self_mem_nhdsWithin, hclose] with u hu hd
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change ‖expBC 0 (by decide) u x - expBC 0 (by decide) z x -
    (u - z) * expBC 1 (by decide) z x‖ ≤ _
  rw [expBC_apply 0 _ hu, expBC_apply 0 _ hz, expBC_apply 1 _ hz]
  simp only [pow_zero, one_mul]
  exact (hr u hu x).trans (by rw [pow_two]; gcongr)

private def vec (z : ℂ) : Space :=
  (expBC 0 (by decide) z, (-z * I) • expBC 0 (by decide) z)

private theorem vec_deriv {z : ℂ} (hz : z ∈ strip) :
    ∃ d, HasDerivWithinAt vec d strip z := by
  have h := expBC_deriv hz
  exact ⟨_, h.prodMk (((hasDerivAt_id z).neg.mul_const I).hasDerivWithinAt.smul h)⟩

private def innerStrip : Set ℂ := {z | 0 < z.im ∧ z.im < 1 / 4}

private theorem isOpen_innerStrip : IsOpen innerStrip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private theorem convex_innerStrip : Convex ℝ innerStrip :=
  (convex_halfSpace_gt Complex.imLm.isLinear 0).inter
    (convex_halfSpace_lt Complex.imLm.isLinear (1 / 4))

private theorem innerStrip_subset : innerStrip ⊆ strip :=
  fun _ h => ⟨h.1.le, h.2.le⟩

private theorem real_mem_closure_inner (t : ℝ) : (t : ℂ) ∈ closure innerStrip := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  let r := min (ε / 2) (1 / 8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrl : r ≤ 1 / 8 := min_le_right _ _
  have hre : r ≤ ε / 2 := min_le_left _ _
  refine ⟨(t : ℂ) + (r : ℂ) * I, ?_, ?_⟩
  · change 0 < ((t : ℂ) + (r : ℂ) * I).im ∧ _ < 1 / 4
    simpa [mul_im] using And.intro hr (show r < 1 / 4 by linarith)
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    linarith

/-- A holomorphic function on a strip with a derivative from within the strip at the
    boundary is determined by its values on any open interval of that boundary. -/
private theorem boundary_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (F : ℂ → E)
    (hd : ∀ z ∈ strip, ∃ d, HasDerivWithinAt F d strip z)
    (hzero : ∀ t : ℝ, t ∈ Ioo (-1 : ℝ) 1 → F t = 0) :
    ∀ t : ℝ, F t = 0 := by
  classical
  let G : ℂ → E := fun z => if 0 ≤ z.im then F z else 0
  let U := Metric.ball (0 : ℂ) (1 / 8 : ℝ)
  have hsmall (z : ℂ) (hz : z ∈ U) : |z.re| < 1 ∧ |z.im| < 1 / 4 := by
    have h : ‖z‖ < 1 / 8 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    exact ⟨(Complex.abs_re_le_norm _).trans_lt (by linarith),
      (Complex.abs_im_le_norm _).trans_lt (by linarith)⟩
  have hatreal (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivWithinAt F 0 strip (t : ℂ) := by
    obtain ⟨d, h⟩ := hd _ (strip_real t)
    have hR := (h.hasFDerivWithinAt.restrictScalars ℝ).comp_hasFDerivAt t
      Complex.ofRealCLM.hasFDerivAt (Filter.Eventually.of_forall strip_real)
    have hdR : HasDerivAt (fun y : ℝ => F (y : ℂ)) d t := by
      simpa [Function.comp_def] using hR.hasDerivAt
    have hzR : HasDerivAt (fun y : ℝ => F (y : ℂ)) 0 t :=
      (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
        exact hzero y hy)
    simpa [hdR.unique hzR] using h
  have hdiff : DifferentiableOn ℂ G U := by
    intro z hz
    obtain ⟨hr, hi⟩ := hsmall z hz
    rcases lt_trichotomy z.im 0 with hneg | heq | hpos
    · apply DifferentiableAt.differentiableWithinAt
      apply HasDerivAt.differentiableAt (f' := (0 : E))
      refine (hasDerivAt_const z (0 : E)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg]
        with w hw
      exact if_neg (not_le.mpr hw)
    · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [heq]
      have hzI : z.re ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hr
      have hF : HasDerivWithinAt F 0 strip z := hz'.symm ▸ hatreal z.re hzI
      have hF0 : F z = 0 := hz'.symm ▸ hzero z.re hzI
      let D := {w : ℂ | w.im ≤ 0}
      have h₁ : HasDerivWithinAt G 0 strip z :=
        hF.congr (fun w hw => if_pos hw.1) (if_pos heq.ge)
      have h₂ : HasDerivWithinAt G 0 (D ∩ U) z := by
        refine (hasDerivWithinAt_const z (D ∩ U) (0 : E)).congr ?_ ?_
        · intro w hw
          rcases lt_or_eq_of_le (show w.im ≤ 0 from hw.1) with hlt | hh
          · exact if_neg (not_le.mpr hlt)
          · have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hh]
            simpa [G, hh] using (show F w = 0 from hw'.symm ▸ hzero w.re
              (abs_lt.mp (hsmall w hw.2).1))
        · simp [G, heq, hF0]
      have hnh : strip ∪ (D ∩ U) ∈ 𝓝 z := by
        apply mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
        intro w hw
        by_cases hw' : 0 ≤ w.im
        · exact Or.inl ⟨hw', ((le_abs_self _).trans_lt (hsmall w hw).2).le⟩
        · exact Or.inr ⟨(lt_of_not_ge hw').le, hw⟩
      exact ((h₁.union h₂).hasDerivAt hnh).differentiableAt.differentiableWithinAt
    · have hs : z ∈ innerStrip := ⟨hpos, (le_abs_self _).trans_lt hi⟩
      obtain ⟨d, hh⟩ := hd z (innerStrip_subset hs)
      have ha := hh.hasDerivAt (mem_of_superset (isOpen_innerStrip.mem_nhds hs) innerStrip_subset)
      apply DifferentiableAt.differentiableWithinAt
      refine ha.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_innerStrip.mem_nhds hs] with w hw
      exact if_pos hw.1.le
  have hband (r : ℝ) (hr : |r| < 1 / 8) : (r : ℂ) * I ∈ U := by
    simpa [U, Metric.mem_ball, dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs] using hr
  let zm : ℂ := ((-(1 / 16) : ℝ) : ℂ) * I
  have hneg : zm.im < 0 := by norm_num [zm, mul_im]
  have hG' : G =ᶠ[𝓝 zm] 0 := by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with w hw
    exact if_neg (not_le.mpr hw)
  have hG := (hdiff.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (hband _ (by norm_num) : zm ∈ U) hG'
  let zp : ℂ := (((1 / 16) : ℝ) : ℂ) * I
  have hz₁ : zp ∈ U := hband _ (by norm_num)
  have hz₂ : zp ∈ innerStrip := by
    change 0 < zp.im ∧ zp.im < 1 / 4
    norm_num [zp, mul_im]
  have hF' : F =ᶠ[𝓝 zp] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₁, isOpen_innerStrip.mem_nhds hz₂] with w hw hw'
    simpa [G, hw'.1.le] using hG hw
  have hFd : DifferentiableOn ℂ F innerStrip := by
    intro z hz
    obtain ⟨d, hh⟩ := hd z (innerStrip_subset hz)
    exact (hh.mono innerStrip_subset).differentiableWithinAt
  have hF := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (hFd.analyticOnNhd isOpen_innerStrip) convex_innerStrip.isPreconnected hz₂ hF'
  intro t
  obtain ⟨d, hh⟩ := hd _ (strip_real t)
  have hC := (hh.continuousWithinAt.mono innerStrip_subset).mem_closure
    (real_mem_closure_inner t) (t := ({0} : Set E)) (fun z hz => hF hz)
  simpa using hC

/-- Modulations in a small real interval correspond to time translations of a fixed bump.
    Quotienting by their closed span turns generation by all real modulations into
    a question of analytic uniqueness. -/
private def small : Submodule ℂ Space :=
  Submodule.span ℂ (vec '' ((Complex.ofReal) '' Ioo (-1 : ℝ) 1))

private theorem mem_small_closure (t : ℝ) : vec t ∈ small.topologicalClosure := by
  let P := small.topologicalClosure
  let hP : IsClosed (P : Set Space) := small.isClosed_topologicalClosure
  let q := P.mkQL
  let H := fun z => q (vec z)
  have hd (z : ℂ) (hz : z ∈ strip) : ∃ d, HasDerivWithinAt H d strip z := by
    obtain ⟨d, hd⟩ := vec_deriv hz
    refine ⟨q d, ?_⟩
    have hh := (q.hasFDerivAt (x := vec z)).comp_hasFDerivWithinAt z hd.hasFDerivWithinAt
    apply HasFDerivWithinAt.hasDerivWithinAt at hh
    simpa [H, Function.comp_def] using hh
  have hzero (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : H t = 0 := by
    apply (Submodule.Quotient.mk_eq_zero P).2
    exact small.le_topologicalClosure (Submodule.subset_span ⟨(t : ℂ), ⟨t, ht, rfl⟩, rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero P).1 (boundary_unique H hd hzero t)

private def bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def base : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private theorem base_apply (x : ℝ) : base x = (bump x : ℂ) := rfl

private def g : 𝓢(ℝ, ℂ) := 𝓕 base

private theorem g_zero_ne : g 0 ≠ 0 := by
  change (𝓕 base) 0 ≠ 0
  rw [fourier_phase]
  simp only [phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, base_apply]
  rw [integral_complex_ofReal (f := (bump : ℝ → ℝ))]
  exact Complex.ofReal_ne_zero.mpr (bump.integral_pos (μ := volume)).ne'

private theorem B_gt : 4 < B := by
  unfold B
  linarith [Real.pi_gt_three]

private def shift (t : ℝ) : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (t / B) base

private theorem shift_support {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Function.support (shift t) ⊆ Ioc 0 1 := by
  intro x hx
  have hx' : x - t / B ∈ Function.support bump := by
    simpa [shift, SchwartzMap.compSubConstCLM_apply, base_apply, Function.mem_support] using hx
  rw [bump.support_eq, Metric.mem_ball, Real.dist_eq] at hx'
  change |x - t / B - 1 / 2| < 1 / 4 at hx'
  have hb := abs_lt.mp hx'
  have ht₁ : -(1 / 4) < t / B := by
    rw [lt_div_iff₀ B_pos]
    linarith [ht.1, B_gt]
  have ht₂ : t / B < 1 / 4 := by
    rw [div_lt_iff₀ B_pos]
    linarith [ht.2, B_gt]
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private theorem shift_phase (t x : ℝ) :
    (𝓕 (shift t)) x = g x * Complex.exp ((t : ℂ) * freq x) := by
  rw [fourier_phase, show g x = (𝓕 base) x from rfl, fourier_phase]
  rw [← MeasureTheory.integral_add_right_eq_self (g := t / B)
    (f := fun u : ℝ => phase u x * shift t u)]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  rw [show shift t (u + t / B) = base u by simp [shift, SchwartzMap.compSubConstCLM_apply]]
  have hh : phase (u + t / B) x = phase u x * Complex.exp ((t : ℂ) * freq x) := by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    unfold freq
    push_cast
    have hB : (B : ℂ) ≠ 0 := by exact_mod_cast B_pos.ne'
    field_simp [hB]
    ring
  rw [hh]
  ring

private def actual (v : Space) (x : ℝ) : ℂ := g x * v.1 x / (weight x : ℂ)

private def actualD (v : Space) (x : ℝ) : ℂ :=
  (deriv g x * v.1 x + g x * v.2 x) / (weight x : ℂ)

private theorem actual_vec (t x : ℝ) :
    actual (vec t) x = g x * Complex.exp ((t : ℂ) * freq x) := by
  have hw : (weight x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (weight_pos x).ne'
  simp only [actual, vec, expBC_apply 0 _ (strip_real t), pow_zero, one_mul, ew]
  field_simp [hw]

private theorem actualD_vec (t x : ℝ) :
    actualD (vec t) x = deriv g x * Complex.exp ((t : ℂ) * freq x) +
      g x * ((-(t : ℂ) * I) * Complex.exp ((t : ℂ) * freq x)) := by
  have hw : (weight x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (weight_pos x).ne'
  simp only [actualD, vec, BoundedContinuousFunction.smul_apply, smul_eq_mul,
    expBC_apply 0 _ (strip_real t), pow_zero, one_mul, ew]
  field_simp [hw]

private theorem actual_hasDeriv (t x : ℝ) :
    HasDerivAt (actual (vec t)) (actualD (vec t) x) x := by
  rw [show actual (vec t) = fun y => g y * Complex.exp ((t : ℂ) * freq y) by
    funext y; rw [actual_vec], actualD_vec]
  have h₁ : HasDerivAt (fun y : ℝ => (t : ℂ) * freq y) (-(t : ℂ) * I) x := by
    have h := (((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt.neg.mul_const I)
      ).const_mul (t : ℂ)
    simpa [freq, mul_neg, neg_mul] using! h
  have h₂ := (g.hasDerivAt x).fun_mul h₁.cexp
  convert! h₂ using 1
  ring

private def actualL (x : ℝ) : Space →ₗ[ℂ] ℂ where
  toFun v := actual v x
  map_add' u v := by
    simp [actual, mul_add, add_div]
  map_smul' c u := by
    simp [actual, smul_eq_mul]
    ring

private def actualDL (x : ℝ) : Space →ₗ[ℂ] ℂ where
  toFun v := actualD v x
  map_add' u v := by
    simp [actualD, add_div, mul_add]
    ring
  map_smul' c u := by
    simp [actualD, smul_eq_mul]
    ring

private theorem realize (v : Space) (hv : v ∈ small) :
    ∃ f : 𝓢(ℝ, ℂ), Function.support f ⊆ Ioc (0 : ℝ) 1 ∧
      (∀ x, actual v x = (𝓕 f) x) ∧ (∀ x, HasDerivAt (actual v) (actualD v x) x) := by
  change v ∈ Submodule.span ℂ _ at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨shift t, shift_support ht, fun x => (actual_vec t x).trans (shift_phase t x).symm,
      actual_hasDeriv t⟩
  | zero =>
    have h (x : ℝ) : actual 0 x = 0 := (actualL x).map_zero
    have hd (x : ℝ) : actualD 0 x = 0 := (actualDL x).map_zero
    refine ⟨0, ?_, ?_, ?_⟩
    · intro x hx
      exact False.elim (hx (by simp))
    · intro x
      simpa using h x
    · intro x
      rw [show actual 0 = fun _ => 0 from funext h, hd]
      exact hasDerivAt_const x _
  | add u v _ _ hu hv =>
    obtain ⟨f, hf, he, hd⟩ := hu
    obtain ⟨k, hk, he', hd'⟩ := hv
    have h (x : ℝ) : actual (u + v) x = actual u x + actual v x := (actualL x).map_add u v
    have hD (x : ℝ) : actualD (u + v) x = actualD u x + actualD v x :=
      (actualDL x).map_add u v
    refine ⟨f + k, ?_, fun x => ?_, fun x => ?_⟩
    · exact (Function.support_add _ _).trans (union_subset hf hk)
    · simp [h, he, he']
    · rw [show actual (u + v) = fun y => actual u y + actual v y from funext h, hD]
      exact (hd x).fun_add (hd' x)
  | smul c u _ hu =>
    obtain ⟨f, hf, he, hd⟩ := hu
    have h (x : ℝ) : actual (c • u) x = c * actual u x := (actualL x).map_smul c u
    have hD (x : ℝ) : actualD (c • u) x = c * actualD u x := (actualDL x).map_smul c u
    refine ⟨c • f, ?_, fun x => ?_, fun x => ?_⟩
    · exact (Function.support_smul_subset_right _ _).trans hf
    · simp [h, he, smul_eq_mul]
    · rw [show actual (c • u) = fun y => c * actual u y from funext h, hD]
      exact (hd x).const_mul c

private theorem decay_quad (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ * (1 + x ^ 2) ^ 2 ≤ C := by
  obtain ⟨C₀, hp₀, h₀⟩ := f.decay 0 0
  obtain ⟨C₄, hp₄, h₄⟩ := f.decay 4 0
  refine ⟨4 * max C₀ C₄, by positivity, fun x => ?_⟩
  have ha : ‖f x‖ ≤ C₀ := by simpa using h₀ x
  have hb : x ^ 4 * ‖f x‖ ≤ C₄ := by
    simpa [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)] using h₄ x
  rcases le_total (x ^ 2) 1 with hx | hx
  · calc
      _ ≤ C₀ * 4 := by gcongr; nlinarith
      _ ≤ 4 * max C₀ C₄ := by rw [mul_comm C₀]; gcongr; exact le_max_left _ _
  · calc
      _ ≤ ‖f x‖ * (4 * x ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have h : (1 + x ^ 2) ^ 2 ≤ (2 * x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith
      _ ≤ 4 * max C₀ C₄ := by
        calc
          _ = 4 * (x ^ 4 * ‖f x‖) := by ring
          _ ≤ _ := by gcongr; exact hb.trans (le_max_right _ _)

private theorem profile_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space) (x : ℝ),
      ‖actual v x‖ ≤ C * ‖v‖ * Real.exp (max x 0 / 4) / (1 + x ^ 2) ∧
      ‖actualD v x‖ ≤ C * ‖v‖ * Real.exp (max x 0 / 4) / (1 + x ^ 2) := by
  obtain ⟨C₁, hp₁, h₁⟩ := decay_quad g
  obtain ⟨C₂, hp₂, h₂⟩ := decay_quad (SchwartzMap.derivCLM ℂ ℂ g)
  refine ⟨C₁ + C₂, by positivity, fun v x => ?_⟩
  have hv₁ : ‖v.1 x‖ ≤ ‖v‖ :=
    (BoundedContinuousFunction.norm_coe_le_norm _ x).trans (norm_fst_le v)
  have hv₂ : ‖v.2 x‖ ≤ ‖v‖ :=
    (BoundedContinuousFunction.norm_coe_le_norm _ x).trans (norm_snd_le v)
  have h₃ (a : ℂ) (K : ℝ) (ha : ‖a‖ * (1 + x ^ 2) ^ 2 ≤ K)
      (b : ℂ) (hb : ‖b‖ ≤ ‖v‖) :
      ‖a * b / (weight x : ℂ)‖ ≤
        K * ‖v‖ * Real.exp (max x 0 / 4) / (1 + x ^ 2) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos x)]
    calc
      _ ≤ (K / (1 + x ^ 2) ^ 2 * ‖v‖) / weight x := by
        apply div_le_div_of_nonneg_right _ (weight_pos x).le
        exact mul_le_mul ((le_div_iff₀ (by positivity)).2 ha) hb (norm_nonneg _)
          ((norm_nonneg _).trans ((le_div_iff₀ (by positivity)).2 ha))
      _ = _ := by
        rw [weight, neg_div, Real.exp_neg]
        field_simp [show (1 + x ^ 2 : ℝ) ≠ 0 by positivity,
          Real.exp_ne_zero (max x 0 / 4)]
  have hu := h₃ (g x) C₁ (h₁ x) (v.1 x) hv₁
  refine ⟨hu.trans ?_, ?_⟩
  · gcongr
    linarith
  have hd : ‖deriv g x‖ * (1 + x ^ 2) ^ 2 ≤ C₂ := by
    simpa only [SchwartzMap.derivCLM_apply] using h₂ x
  rw [actualD, add_div]
  refine (norm_add_le _ _).trans ?_
  have he := add_le_add (h₃ _ C₂ hd _ hv₁) (h₃ _ C₁ (h₁ x) _ hv₂)
  exact he.trans_eq (by ring)

private theorem actual_cont_x (v : Space) : Continuous (actual v) :=
  (g.continuous.mul v.1.continuous).div
    (Complex.continuous_ofReal.comp weight_cont) (fun x => ofReal_ne_zero.mpr (weight_pos x).ne')

private theorem actual_cont_v (x : ℝ) : Continuous (fun v : Space => actual v x) := by
  have hh : Continuous (fun v : BC => v x) :=
    continuous_pi_iff.1 BoundedContinuousFunction.continuous_coe x
  exact (continuous_const.mul (hh.comp continuous_fst)).div_const _

private theorem continuous_trunc {C : ℝ} (hC : 0 < C)
    (hb : ∀ (v : Space) (x : ℝ), ‖actual v x‖ ≤
      C * ‖v‖ * Real.exp (max x 0 / 4) / (1 + x ^ 2)) (b : ℝ) :
    Continuous (fun v : Space => ∫ x in Iic b, ‖actual v x‖ ^ 2) := by
  apply continuous_iff_continuousAt.2
  intro v
  let K := C * (‖v‖ + 1) * Real.exp (max b 0 / 4)
  have hK : 0 ≤ K := by positivity
  have hv : ∀ᶠ w : Space in 𝓝 v, ‖w‖ < ‖v‖ + 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖v‖ < ‖v‖ + 1 by linarith)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => K ^ 2 * (1 + x ^ 2)⁻¹)
    (Filter.Eventually.of_forall fun w =>
      ((actual_cont_x w).norm.pow 2).aestronglyMeasurable) ?_
    ((integrable_inv_one_add_sq.const_mul _).integrableOn) ?_
  · filter_upwards [hv] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hbound : ‖actual w x‖ ≤ K * (1 + x ^ 2)⁻¹ := by
      refine (hb w x).trans ?_
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have he : Real.exp (max x 0 / 4) ≤ Real.exp (max b 0 / 4) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (max_le_max (show x ≤ b from hx) le_rfl) (by norm_num))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw.le hC.le) he (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (K * (1 + x ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = K ^ 2 * ((1 + x ^ 2)⁻¹) ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        have hh : 0 ≤ (1 + x ^ 2 : ℝ)⁻¹ := by positivity
        have hh' : (1 + x ^ 2 : ℝ)⁻¹ ≤ 1 := by
          apply inv_le_one_of_one_le₀
          linarith [sq_nonneg x]
        nlinarith [mul_nonneg hh (sub_nonneg.mpr hh')]
  · exact Filter.Eventually.of_forall fun x => (((actual_cont_v x).norm.pow 2).tendsto v)

private def wave (x : ℝ) : ℂ := Complex.exp (freq x)

private theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, freq, Complex.norm_exp, mul_re]

private def peak (k : ℕ) : Space :=
  (((k : ℂ) + 1)⁻¹) • ∑ j ∈ Finset.range (k + 1), vec (j : ℝ)

private theorem peak_mem (k : ℕ) : peak k ∈ small.topologicalClosure :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => mem_small_closure (j : ℝ))

private def meanPow (k : ℕ) (z : ℂ) : ℂ :=
  ((k : ℂ) + 1)⁻¹ * ∑ j ∈ Finset.range (k + 1), z ^ j

private theorem actual_peak (k : ℕ) (x : ℝ) :
    actual (peak k) x = g x * meanPow k (wave x) := by
  change actualL x (peak k) = _
  rw [peak, map_smul, map_sum]
  simp only [smul_eq_mul, show ∀ v, actualL x v = actual v x from fun _ => rfl, actual_vec]
  simp only [wave, Complex.ofReal_natCast, Complex.exp_nat_mul]
  rw [← Finset.mul_sum]
  unfold meanPow
  ring

private theorem actual_peak_zero (k : ℕ) : actual (peak k) 0 = g 0 := by
  have hp : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [actual_peak]
  simp [meanPow, wave, freq, hp]

private theorem meanPow_norm_le {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) : ‖meanPow k z‖ ≤ 1 := by
  have he : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hl : ‖∑ j ∈ Finset.range (k + 1), z ^ j‖ ≤ (k : ℝ) + 1 := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_pow, hz]
  rw [meanPow, norm_mul, norm_inv, he]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0))

private theorem meanPow_zero {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun k => meanPow k z) atTop (𝓝 0) := by
  have hp (k : ℕ) : ‖∑ j ∈ Finset.range (k + 1), z ^ j‖ ≤ 2 * ‖z - 1‖⁻¹ := by
    have he := congrArg norm (geom_sum_mul z (k + 1))
    rw [norm_mul] at he
    have hle : ‖z ^ (k + 1) - 1‖ ≤ 2 := by
      simpa only [norm_pow, hz, one_pow, norm_one, ← one_add_one_eq_two] using
        (norm_sub_le (z ^ (k + 1)) (1 : ℂ))
    rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), he]
    exact hle
  have hk : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (fun k => ?_) (by simpa using hk.mul_const (2 * ‖z - 1‖⁻¹))
  have he : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [meanPow, norm_mul, norm_inv, he]
  exact mul_le_mul_of_nonneg_left (hp k) (by positivity)

private theorem ae_wave_ne : ∀ᵐ x : ℝ ∂volume, wave x ≠ 1 := by
  rw [ae_iff]
  have hsub : {x : ℝ | wave x = 1} ⊆ range (fun j : ℤ => -(j : ℝ) * B) := by
    intro x hx
    change Complex.exp (freq x) = 1 at hx
    rcases Complex.exp_eq_one_iff.mp hx with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hh := congrArg Complex.im hj
    simp [freq, mul_im] at hh
    unfold B
    linarith
  have ht : ({x : ℝ | wave x = 1} : Set ℝ).Countable := (countable_range _).mono hsub
  simpa using ht.measure_zero volume

private theorem peak_l2_zero :
    Tendsto (fun k => ∫ x : ℝ, ‖actual (peak k) x‖ ^ 2) atTop (𝓝 0) := by
  have hi : Integrable (fun x : ℝ => ‖g x‖ ^ 2) := (g.memLp 2).integrable_norm_pow (by decide)
  have hp (k : ℕ) (x : ℝ) : ‖actual (peak k) x‖ ≤ ‖g x‖ := by
    rw [actual_peak, norm_mul]
    exact (mul_le_mul_of_nonneg_left (meanPow_norm_le (wave_norm x) k) (norm_nonneg _)).trans_eq
      (mul_one _)
  have hh := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
    (F := fun k x => ‖actual (peak k) x‖ ^ 2) (f := fun _ => 0) (fun x => ‖g x‖ ^ 2)
    (Filter.Eventually.of_forall fun k => ((actual_cont_x (peak k)).norm.pow 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hp k x) 2)
    hi ?_
  · simpa using hh
  · filter_upwards [ae_wave_ne] with x hx
    simp_rw [actual_peak]
    simpa using ((meanPow_zero (wave_norm x) hx).const_mul (g x)).norm.pow 2

private theorem peak_l2_integrable (k : ℕ) :
    Integrable (fun x : ℝ => ‖actual (peak k) x‖ ^ 2) := by
  have hi : Integrable (fun x : ℝ => ‖g x‖ ^ 2) := (g.memLp 2).integrable_norm_pow (by decide)
  refine hi.mono' ((actual_cont_x (peak k)).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [actual_peak, norm_mul]
  exact (mul_le_mul_of_nonneg_left (meanPow_norm_le (wave_norm x) k) (norm_nonneg _)).trans_eq
    (mul_one _)

/-- The sharp coefficient would bound a positive point mass by the Lebesgue
    integral even for test functions whose frequency support is arbitrarily large. -/
private theorem no_bound : ¬ (type_of% @OMA.S_mo_417118.main) := by
  intro h
  obtain ⟨A, hA, hbound⟩ := rescale h
  obtain ⟨C, hC, hb⟩ := profile_bounds
  let Q := fun N (v : Space) =>
    (∫ x in Iic (node N), ‖actual v x‖ ^ 2) + 2 * (A + 2) * (C * ‖v‖) ^ 2 * tailErr N
  have htrunc (N : ℕ) (hN : 0 < N) (v : Space) (hv : v ∈ small.topologicalClosure) :
      wt A 0 * ‖actual v 0‖ ^ 2 ≤ Q N v := by
    have hclosed : IsClosed {v : Space | wt A 0 * ‖actual v 0‖ ^ 2 ≤ Q N v} := by
      apply isClosed_le (((actual_cont_v 0).norm.pow 2).const_mul _)
      refine (continuous_trunc hC (fun v x => (hb v x).1) (node N)).add ?_
      fun_prop
    have hsub : (small : Set Space) ⊆ {v : Space | wt A 0 * ‖actual v 0‖ ^ 2 ≤ Q N v} := by
      intro w hw
      obtain ⟨f, hf, he, hd⟩ := realize w hw
      have hi : Integrable (fun x : ℝ => ‖actual w x‖ ^ 2) := by
        simpa only [he] using ((𝓕 f).memLp 2).integrable_norm_pow (by decide)
      have hs (K : ℕ) : (∑ n ∈ Finset.range K, wt A n * ‖actual w (node n)‖ ^ 2) ≤
          ∫ x : ℝ, ‖actual w x‖ ^ 2 := by
        simpa only [he] using sampling hA hbound f hf K
      have hg (x : ℝ) (hx : 0 ≤ x) :
          ‖actual w x‖ ≤ C * ‖w‖ * Real.exp (x / 4) ∧
          ‖actualD w x‖ ≤ C * ‖w‖ * Real.exp (x / 4) := by
        obtain ⟨h₁, h₂⟩ := hb w x
        rw [max_eq_left hx] at h₁ h₂
        have hh : C * ‖w‖ * Real.exp (x / 4) / (1 + x ^ 2) ≤
            C * ‖w‖ * Real.exp (x / 4) :=
          div_le_self (by positivity) (by nlinarith [sq_nonneg x])
        exact ⟨h₁.trans hh, h₂.trans hh⟩
      exact truncated_atom hA (by positivity) _ _ hd hg hi hs hN
    apply hclosed.closure_subset_iff.2 hsub
    rwa [← Submodule.topologicalClosure_coe]
  have hpeak (k : ℕ) : wt A 0 * ‖g 0‖ ^ 2 ≤ ∫ x : ℝ, ‖actual (peak k) x‖ ^ 2 := by
    have hlim : Tendsto (fun N => Q N (peak k)) atTop
        (𝓝 (∫ x : ℝ, ‖actual (peak k) x‖ ^ 2)) := by
      simpa [Q] using
        (tendsto_Iic (peak_l2_integrable k)).add
          (tailErr_zero.const_mul (2 * (A + 2) * (C * ‖peak k‖) ^ 2))
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simpa only [actual_peak_zero] using htrunc N hN (peak k) (peak_mem k)
  have hn := ge_of_tendsto peak_l2_zero (Filter.Eventually.of_forall hpeak)
  exact (not_le_of_gt (mul_pos (wt_pos hA 0) (pow_pos (norm_pos_iff.mpr g_zero_ne) 2))) hn

end

end DirichletSharp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417118.main) :=
  DirichletSharp.no_bound
