import OMAStatements.S_arxiv_2606_09614

-- Problem: arxiv-2606.09614
-- Credit: @apullin
-- Good-lambda integration as in Dindos, Li and Pipher, arXiv:2606.09614.
-- Apply layer cake to scaled powers to avoid changing variables in the integral.

open MeasureTheory Set Filter
open scoped ENNReal

namespace GoodLambda

lemma small_gamma (C₀ B γ₀ : ℝ) (h : 0 < γ₀) :
    ∃ γ ∈ Ioo 0 γ₀, C₀ * γ ^ 2 * B ≤ 1 / 2 := by
  have hc : ContinuousAt (fun γ : ℝ => C₀ * γ ^ 2 * B) 0 := by fun_prop
  have he := hc.eventually_lt (g := fun _ => 1 / 2) continuousAt_const (by norm_num)
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h)).and
    ((he.filter_mono nhdsWithin_le_nhds).mono fun _ hx => hx.le)).exists

lemma absorb_half {X Y : ℝ≥0∞} (hX : X ≠ ∞)
    (h : X ≤ ENNReal.ofReal (1 / 2) * X + Y) : X ≤ 2 * Y := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, div_eq_mul_inv, one_mul, ← ENNReal.div_eq_inv_mul] at h
  have hh : X / 2 ≤ Y := by
    apply ENNReal.le_of_add_le_add_left (a := X / 2) (ENNReal.div_ne_top hX two_ne_zero)
    rwa [ENNReal.add_halves]
  rw [two_mul]
  exact (ENNReal.add_halves X).symm.le.trans (add_le_add hh hh)

lemma scaled_moment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {c q : ℝ} (hc : 0 < c) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal ((f x / c) ^ q) ∂μ) =
      ENNReal.ofReal ((c ^ q)⁻¹) * ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [Real.div_rpow (hf x) hc.le, div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity)]

lemma integrate_tails {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g m : α → ℝ} {D : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hm : ∀ x, 0 ≤ m x)
    (hf' : AEMeasurable f μ) (hg' : AEMeasurable g μ) (hm' : AEMeasurable m μ)
    (ht : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≤
      ENNReal.ofReal D * μ {x | t < m x} + μ {x | t < g x}) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal D * (∫⁻ x, ENNReal.ofReal (m x) ∂μ) +
        ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  have hanti : Antitone (fun t : ℝ => μ {x | t < g x}) :=
    fun _ _ hab => measure_mono fun _ hx => lt_of_le_of_lt hab hx
  rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hf) hf',
      lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hm) hm',
      lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hg) hg',
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right _ hanti.measurable]
  exact setLIntegral_mono' measurableSet_Ioi ht

lemma level_iff {x c t q : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (ht : 0 < t) (hq : 0 < q) :
    t < (x / c) ^ q ↔ c * t ^ q⁻¹ < x := by
  rw [← lt_div_iff₀' hc, ← Real.rpow_lt_rpow_iff
    (Real.rpow_nonneg ht.le _) (div_nonneg hx hc.le) hq, Real.rpow_inv_rpow ht.le hq.ne']

lemma moment_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F G M : α → ℝ} {q κ γ D : ℝ} (hq : 0 < q) (hk : 0 < κ) (hy : 0 < γ)
    (hf : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G x) (hm : ∀ x, 0 ≤ M x)
    (hf' : AEMeasurable F μ) (hg' : AEMeasurable G μ) (hm' : AEMeasurable M μ)
    (ht : ∀ b : ℝ, 0 < b → μ {x | b < F x ∧ G x ≤ γ * b} ≤
      ENNReal.ofReal D * μ {x | κ * b < M x}) :
    (∫⁻ x, ENNReal.ofReal (F x ^ q) ∂μ) ≤
      ENNReal.ofReal D * (ENNReal.ofReal ((κ ^ q)⁻¹) *
        ∫⁻ x, ENNReal.ofReal (M x ^ q) ∂μ) +
      ENNReal.ofReal ((γ ^ q)⁻¹) * ∫⁻ x, ENNReal.ofReal (G x ^ q) ∂μ := by
  rw [← scaled_moment μ hk hm, ← scaled_moment μ hy hg]
  refine integrate_tails μ (fun x => Real.rpow_nonneg (hf x) q)
    (fun x => Real.rpow_nonneg (div_nonneg (hg x) hy.le) q)
    (fun x => Real.rpow_nonneg (div_nonneg (hm x) hk.le) q)
    (hf'.pow aemeasurable_const) ((hg'.div_const γ).pow aemeasurable_const)
    ((hm'.div_const κ).pow aemeasurable_const) ?_
  intro t ht0
  have hflev : ∀ x, t < F x ^ q ↔ t ^ q⁻¹ < F x := fun x => by
    simpa using level_iff (hf x) zero_lt_one ht0 hq
  simp_rw [hflev, fun x => level_iff (hm x) hk ht0 hq,
    fun x => level_iff (hg x) hy ht0 hq]
  refine le_trans ?_ (add_le_add_left (ht (t ^ q⁻¹) (by positivity)) _)
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro x hx
  by_cases h : G x ≤ γ * t ^ q⁻¹
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr (lt_of_not_ge h)

lemma norm_bound {X Y Z : ℝ≥0∞} {D K A R p : ℝ}
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hR : 0 ≤ R) (hp : 0 ≤ p)
    (hs : D * (K * A) ≤ 1 / 2) (hX : X ≠ ∞) (hZ : Z ≤ ENNReal.ofReal A * X)
    (h : X ≤ ENNReal.ofReal D * (ENNReal.ofReal K * Z) + ENNReal.ofReal R * Y) :
    X ^ p ≤ ENNReal.ofReal ((2 * R) ^ p) * Y ^ p := by
  have hb : ENNReal.ofReal D * (ENNReal.ofReal K * Z) ≤ ENNReal.ofReal (1 / 2) * X := by
    calc
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal K * (ENNReal.ofReal A * X)) := by
        gcongr
      _ = ENNReal.ofReal (D * (K * A)) * X := by
        rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hK, mul_assoc, mul_assoc]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hs) _
  have h2 := absorb_half hX (h.trans (add_le_add_left hb _))
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at h2
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp]
  exact ENNReal.rpow_le_rpow h2 hp

end GoodLambda

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09614.main := by
  intro α inst μ q C₀ κ γ₀ A hq hC hk _ hγ₀ _
  have hq' : 0 < q := zero_lt_one.trans hq
  obtain ⟨γ, ⟨hy, hy₀⟩, hs⟩ := GoodLambda.small_gamma C₀ ((κ ^ q)⁻¹ * A) γ₀ hγ₀
  refine ⟨(2 * (γ ^ q)⁻¹) ^ (1 / q), by positivity, ?_⟩
  intro F G MF hf hg hm hf' hg' hm' hM hF hgood
  have h := GoodLambda.moment_bound μ hq' hk hy hf hg hm hf' hg' hm'
    (fun b hb => hgood b hb γ hy hy₀)
  exact GoodLambda.norm_bound (by positivity) (by positivity) (by positivity)
    (by positivity) hs hF hM h
