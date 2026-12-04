import OMAStatements.S_mo_340130
import Mathlib

/- The construction on the unit interval adapts the Lévy–Ciesielski construction in
   OpenAI, math, lean/OAI/Analysis/HardSphere/Bridges/Index.lean and PartialIndex.lean.
   https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/HardSphere/Bridges
   Licensed under the Apache License, Version 2.0. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace Mo340130.Wiener
noncomputable section

abbrev Index := Unit ⊕ (Σ n : ℕ, Fin (2 ^ n))
abbrev Noise := Index → ℝ
abbrev Time := unitInterval
instance : MeasurableSpace C(Time, ℝ) := borel _
instance : BorelSpace C(Time, ℝ) := ⟨rfl⟩

def law : Measure Noise := Measure.infinitePi (fun _ : Index ↦ gaussianReal 0 1)
instance : IsProbabilityMeasure law := by unfold law; infer_instance

lemma coordinate_preserving (i : Index) :
    MeasurePreserving (fun ω : Noise ↦ ω i) law (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi _ _

def tent (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : ℝ :=
  max 0 (1 - |(2 : ℝ) ^ (n + 1) * t - (2 * (k : ℝ) + 1)|)

lemma tent_nonneg (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : 0 ≤ tent n k t :=
  le_max_left _ _

lemma tent_le_one (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : tent n k t ≤ 1 := by
  unfold tent
  exact max_le (by norm_num) (by linarith [abs_nonneg ((2:ℝ)^(n+1)*t-(2*(k:ℝ)+1))])

lemma tent_positive_unique (n : ℕ) (k l : Fin (2 ^ n)) (t : ℝ)
    (hk : 0 < tent n k t) (hl : 0 < tent n l t) : k = l := by
  have hk' : |(2 : ℝ) ^ (n + 1) * t - (2 * (k : ℝ) + 1)| < 1 := by
    simpa only [tent, lt_max_iff, lt_self_iff_false, false_or, sub_pos] using hk
  have hl' : |(2 : ℝ) ^ (n + 1) * t - (2 * (l : ℝ) + 1)| < 1 := by
    simpa only [tent, lt_max_iff, lt_self_iff_false, false_or, sub_pos] using hl
  obtain ⟨hk1, hk2⟩ := abs_lt.mp hk'
  obtain ⟨hl1, hl2⟩ := abs_lt.mp hl'
  have hkl : (k : ℝ) < (l : ℝ) + 1 := by linarith
  have hlk : (l : ℝ) < (k : ℝ) + 1 := by linarith
  have hkl' : k.val < l.val + 1 := by exact_mod_cast hkl
  have hlk' : l.val < k.val + 1 := by exact_mod_cast hlk
  apply Fin.ext
  omega

lemma sum_tent_le_one (n : ℕ) (t : ℝ) : ∑ k, tent n k t ≤ 1 := by
  classical
  by_cases h : ∃ k, 0 < tent n k t
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k]
    · exact tent_le_one n k t
    · intro l _ hl
      exact le_antisymm (le_of_not_gt fun hp ↦ hl (tent_positive_unique n l k t hp hk))
        (tent_nonneg n l t)
    · simp
  · have hz : ∀ k, tent n k t = 0 := fun k ↦
      le_antisymm (le_of_not_gt fun hk ↦ h ⟨k, hk⟩) (tent_nonneg n k t)
    simp [hz]

def tentMap (n : ℕ) (k : Fin (2 ^ n)) : C(Time, ℝ) :=
  ⟨fun t ↦ tent n k t, by unfold tent; fun_prop⟩

def amplitude (n : ℕ) : ℝ := (1/2 : ℝ) * (Real.sqrt 2)⁻¹ ^ n

lemma amplitude_nonneg (n : ℕ) : 0 ≤ amplitude n := by unfold amplitude; positivity

def level (n : ℕ) (ω : Noise) : C(Time, ℝ) :=
  amplitude n • ∑ k : Fin (2 ^ n), ω (.inr ⟨n, k⟩) • tentMap n k

lemma norm_level_le (n : ℕ) (ω : Noise) {M : ℝ} (hM : 0 ≤ M)
    (hω : ∀ k : Fin (2 ^ n), |ω (.inr ⟨n, k⟩)| ≤ M) :
    ‖level n ω‖ ≤ amplitude n * M := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (amplitude_nonneg n) hM)).2
  intro t
  simp only [level, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    smul_eq_mul, tentMap, ContinuousMap.coe_mk, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (amplitude_nonneg n)]
  apply mul_le_mul_of_nonneg_left _ (amplitude_nonneg n)
  calc
    |∑ k, ω (.inr ⟨n, k⟩) * tent n k t| ≤
        ∑ k, |ω (.inr ⟨n, k⟩) * tent n k t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |ω (.inr ⟨n, k⟩)| * tent n k t := by
      simp_rw [abs_mul, abs_of_nonneg (tent_nonneg n _ t)]
    _ ≤ ∑ k, M * tent n k t := Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (hω k) (tent_nonneg n k t)
    _ = M * ∑ k, tent n k t := (Finset.mul_sum ..).symm
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left (sum_tent_le_one n t) hM
    _ = M := mul_one _

def moment : ℝ≥0∞ := (eLpNorm (id : ℝ → ℝ) 4 (gaussianReal 0 1)) ^ 4

lemma moment_ne_top : moment ≠ ∞ := by
  exact ENNReal.pow_ne_top (memLp_id_gaussianReal' (μ := 0) (v := 1) 4
    (by norm_num)).eLpNorm_lt_top.ne

lemma coordinate_tail (i : Index) {a : ℝ} (ha : 0 < a) :
    law {ω | a ≤ |ω i|} ≤ (ENNReal.ofReal a)⁻¹ ^ (4 : ℕ) * moment := by
  have hm := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num))
  have he : eLpNorm (fun ω : Noise ↦ ω i) 4 law =
      eLpNorm (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
    by simpa only [Function.comp_def, id_eq] using
      (eLpNorm_comp_measurePreserving (p := 4) (g := (id : ℝ → ℝ))
        hm.aestronglyMeasurable (coordinate_preserving i))
  have ht := meas_ge_le_mul_pow_eLpNorm_enorm law (p := 4) (by norm_num) (by norm_num)
    (f := fun ω : Noise ↦ ω i)
    (coordinate_preserving i).measurable.aestronglyMeasurable
    (ε := ENNReal.ofReal a) (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) (by simp)
  have hs : {ω : Noise | ENNReal.ofReal a ≤ ‖ω i‖ₑ} = {ω | a ≤ |ω i|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  simpa only [Function.comp_def, id_eq, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
    Nat.cast_ofNat, he, hs, moment] using ht

def badLevel (n : ℕ) : Set Noise :=
  {ω | ∃ k : Fin (2 ^ n), (4/3 : ℝ) ^ n ≤ |ω (.inr ⟨n, k⟩)|}

lemma badLevel_bound (n : ℕ) :
    law (badLevel n) ≤ (ENNReal.ofReal (81/128 : ℝ)) ^ n * moment := by
  have hu : badLevel n = ⋃ k : Fin (2 ^ n), {ω | (4/3 : ℝ)^n ≤ |ω (.inr ⟨n, k⟩)|} := by
    ext ω; simp [badLevel]
  rw [hu]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin (2 ^ n), (ENNReal.ofReal ((4/3 : ℝ)^n))⁻¹ ^ (4 : ℕ) * moment :=
      Finset.sum_le_sum fun k _ ↦ coordinate_tail _ (by positivity)
    _ = (ENNReal.ofReal (81/128 : ℝ))^n * moment := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4/3),
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3), ENNReal.ofReal_ofNat,
        ← mul_assoc]
      rw [ENNReal.inv_pow, ← pow_mul, Nat.mul_comm n 4, pow_mul, ← mul_pow]
      have hq : (2 : ℝ≥0∞) * (4/3)⁻¹ ^ (4 : ℕ) = ENNReal.ofReal (81/128 : ℝ) := by
        have hreal : (2 : ℝ) * (4/3)⁻¹ ^ (4 : ℕ) = 81/128 := by norm_num
        rw [← hreal, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hq]

lemma ae_eventually_coordinates_small : ∀ᵐ ω ∂law, ∀ᶠ n in atTop,
    ∀ k : Fin (2 ^ n), |ω (.inr ⟨n, k⟩)| < (4/3 : ℝ)^n := by
  have hs : (∑' n, law (badLevel n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum badLevel_bound)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    apply ENNReal.mul_ne_top _ moment_ne_top
    simpa only [ENNReal.inv_ne_top] using
      (ne_of_gt (tsub_pos_of_lt (by rw [ENNReal.ofReal_lt_one]; norm_num : (ENNReal.ofReal (81/128 : ℝ)) < 1)))
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with n hn
  simpa only [badLevel, Set.mem_ofPred_eq, not_exists, not_le] using hn

lemma decay_lt_one : (4/3 : ℝ) / Real.sqrt 2 < 1 := by
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [div_lt_one hp]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma summable_level_bound : Summable (fun n : ℕ ↦ amplitude n * (4/3 : ℝ)^n) := by
  have h := (summable_geometric_of_lt_one (by positivity : 0 ≤ (4/3 : ℝ) / Real.sqrt 2)
    decay_lt_one).mul_left (1/2 : ℝ)
  have heq : (fun n : ℕ ↦ amplitude n * (4/3 : ℝ)^n) =
      (fun n : ℕ ↦ (1/2 : ℝ) * ((4/3 : ℝ) / Real.sqrt 2)^n) := by
    funext n
    simp only [amplitude, div_eq_mul_inv, mul_pow]
    ring
  rw [heq]
  exact h

lemma ae_summable_level : ∀ᵐ ω ∂law, Summable (fun n ↦ level n ω) := by
  filter_upwards [ae_eventually_coordinates_small] with ω hω
  apply summable_level_bound.of_norm_bounded_eventually_nat
  filter_upwards [hω] with n hn
  exact norm_level_le n ω (by positivity) (fun k ↦ (hn k).le)

def path (ω : Noise) : C(Time, ℝ) :=
  ω (.inl ()) • ⟨fun t ↦ t.val, continuous_subtype_val⟩ + ∑' n, level n ω

lemma continuous_level (n : ℕ) : Continuous (level n) := by
  unfold level
  fun_prop

lemma measurable_path : Measurable path := by
  unfold path
  apply Measurable.add
  · exact (by fun_prop : Continuous (fun ω : Noise ↦
      ω (.inl ()) • (⟨fun t : Time ↦ t.val, continuous_subtype_val⟩ : C(Time, ℝ)))).measurable
  · exact Measurable.tsum fun n ↦ (continuous_level n).measurable

open Complex in
lemma hasLaw_gaussian_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    {m : ℕ → ℝ} {v : ℕ → ℝ≥0} {m₀ : ℝ} {v₀ : ℝ≥0}
    (hX : ∀ n, HasLaw (X n) (gaussianReal (m n) (v n)) P)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)))
    (hm : Tendsto m atTop (𝓝 m₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    HasLaw Y (gaussianReal m₀ v₀) P := by
  have hmY := aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hX n).aemeasurable) hY
  have := Measure.isProbabilityMeasure_map hmY
  refine ⟨hmY, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hlim : Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop
      (𝓝 (charFun (P.map Y) t)) := by
    have he (Z : Ω → ℝ) (hZ : AEMeasurable Z P) :
        charFun (P.map Z) t = ∫ ω, exp ((t * Z ω : ℝ) * I) ∂P := by
      rw [charFun_apply_real, integral_map hZ (by fun_prop)]
      simp only [ofReal_mul]
    simp_rw [he _ (hX _).aemeasurable, he _ hmY]
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · intro n
      exact ((by fun_prop : Continuous (fun x : ℝ ↦ exp ((t * x : ℝ) * I))).measurable.comp_aemeasurable
        (hX n).aemeasurable).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      exact ae_of_all P fun ω ↦ le_of_eq (norm_exp_ofReal_mul_I _)
    · filter_upwards [hY] with ω hω
      exact continuous_exp.continuousAt.tendsto.comp
        ((continuous_ofReal.tendsto _ |>.comp (tendsto_const_nhds.mul hω)).mul_const I)
  have hlim' : Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop
      (𝓝 (charFun (gaussianReal m₀ v₀) t)) := by
    simp_rw [(hX _).map_eq, charFun_gaussianReal]
    exact continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds.mul (continuous_ofReal.tendsto _ |>.comp hm)).mul_const I).sub
        (((continuous_ofReal.tendsto _ |>.comp (NNReal.continuous_coe.tendsto _ |>.comp hv)).mul_const
          ((t : ℂ)^2)).div_const 2))
  exact tendsto_nhds_unique hlim hlim'

lemma hasLaw_centered_gaussian_sum {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) (hind : iIndepFun X P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal 0 (∑ i, v i)) P := by
  classical
  have hg := hind.hasGaussianLaw_fun_sum (fun i ↦ (hX i).hasGaussianLaw)
  have hmean : ∫ ω, ∑ i, X i ω ∂P = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hX i).hasGaussianLaw.integrable)]
    simp only [(hX _).integral_eq, integral_id_gaussianReal, Finset.sum_const_zero]
  have hvar : Var[fun ω ↦ ∑ i, X i ω; P] = ∑ i, (v i : ℝ) := by
    have hh := IndepFun.variance_sum (s := Finset.univ)
      (fun i _ ↦ (hX i).hasGaussianLaw.memLp_two)
      (fun i _ j _ hij ↦ hind.indepFun hij)
    have he : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by funext ω; simp
    rw [he]
    simpa only [(hX _).variance_eq, variance_id_gaussianReal] using hh
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, hmean, hvar]
  simp only [← NNReal.coe_sum, Real.toNNReal_coe]

def leftIndex (n : ℕ) (k : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨k.val, by have := k.isLt; simp only [pow_succ]; omega⟩
def rightIndex (n : ℕ) (k : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨2^n + k.val, by have := k.isLt; simp only [pow_succ]; omega⟩

lemma sum_split_level (n : ℕ) (f : Fin (2^(n+1)) → ℝ) :
    ∑ k, f k = ∑ k, f (leftIndex n k) + ∑ k, f (rightIndex n k) := by
  let e : Fin (2^n + 2^n) ≃ Fin (2^(n+1)) :=
    finCongr (by simp [pow_succ, Nat.mul_two])
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  rfl

lemma tent_left (n : ℕ) (k : Fin (2^n)) (s : ℝ) :
    tent (n+1) (leftIndex n k) s = tent n k (2*s) := by
  unfold tent leftIndex
  congr 3
  simp only [pow_succ]
  ring

lemma tent_right (n : ℕ) (k : Fin (2^n)) (s : ℝ) :
    tent (n+1) (rightIndex n k) s = tent n k (2*s-1) := by
  unfold tent rightIndex
  congr 3
  simp only [pow_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  ring

lemma tent_nonpos (n : ℕ) (k : Fin (2^n)) {s : ℝ} (hs : s ≤ 0) : tent n k s = 0 := by
  unfold tent
  apply max_eq_left
  have hpow : 0 ≤ (2:ℝ)^(n+1) := by positivity
  have hx : (2:ℝ)^(n+1)*s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpow hs
  rw [abs_of_nonpos (by linarith [show (0:ℝ) ≤ k by positivity])]
  linarith [show (0:ℝ) ≤ k by positivity]

lemma tent_ge_one (n : ℕ) (k : Fin (2^n)) {s : ℝ} (hs : 1 ≤ s) : tent n k s = 0 := by
  have hk : (k : ℝ) + 1 ≤ (2:ℝ)^n := by exact_mod_cast k.isLt
  have hp : 0 < (2:ℝ)^n := by positivity
  have hx : (2:ℝ)^n*2 ≤ (2:ℝ)^n*2*s := le_mul_of_one_le_right (by positivity) hs
  unfold tent
  simp only [pow_succ]
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (2:ℝ)^n*2*s-(2*(k:ℝ)+1))]
  exact max_eq_left (by linarith)

def hatKernel (n : ℕ) (s t : ℝ) : ℝ := ∑ k : Fin (2^n), tent n k s * tent n k t

def weight (n : ℕ) : ℝ := (1/4 : ℝ)*(1/2 : ℝ)^n

def partialBridge (n : ℕ) (s t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, weight m * hatKernel m s t

lemma hatKernel_rec (n : ℕ) (s t : ℝ) :
    hatKernel (n+1) s t = hatKernel n (2*s) (2*t) + hatKernel n (2*s-1) (2*t-1) := by
  unfold hatKernel
  rw [sum_split_level]
  simp only [tent_left, tent_right]

lemma partialBridge_zero_left (n : ℕ) {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) (t : ℝ) :
    partialBridge n s t = 0 := by
  rcases hs with hs | hs <;> simp [partialBridge, hatKernel, tent_nonpos, tent_ge_one, hs]

lemma partialBridge_zero_right (n : ℕ) (s : ℝ) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    partialBridge n s t = 0 := by
  rcases ht with ht | ht <;> simp [partialBridge, hatKernel, tent_nonpos, tent_ge_one, ht]

lemma partialBridge_rec (n : ℕ) (s t : ℝ) :
    partialBridge (n+1) s t = (1/4 : ℝ) * tent 0 0 s * tent 0 0 t +
      (1/2 : ℝ)*(partialBridge n (2*s) (2*t) + partialBridge n (2*s-1) (2*t-1)) := by
  have h0 : hatKernel 0 s t = tent 0 0 s * tent 0 0 t := by
    simp [hatKernel]
  have hx : ∑ m ∈ Finset.range n, weight (m+1)*hatKernel (m+1) s t =
      (1/2 : ℝ)*(partialBridge n (2*s) (2*t) + partialBridge n (2*s-1) (2*t-1)) := by
    simp only [partialBridge, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [hatKernel_rec]
    simp only [weight, pow_succ]
    ring
  change (∑ m ∈ Finset.range (n+1), weight m * hatKernel m s t) = _
  rw [Finset.sum_range_succ', hx, h0]
  simp only [weight, pow_zero, mul_one]
  ring

lemma tent_zero_left {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1/2) : tent 0 0 s = 2*s := by
  simp only [tent, pow_one, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

lemma tent_zero_right {s : ℝ} (h0 : 1/2 ≤ s) (h1 : s ≤ 1) : tent 0 0 s = 2*(1-s) := by
  simp only [tent, pow_one, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  ring

lemma weight_step (n : ℕ) : weight (n+1) = (1/2 : ℝ)*weight n := by
  simp only [weight, pow_succ]
  ring

lemma abs_half_mul (x : ℝ) : |(1/2 : ℝ)*x| = (1/2 : ℝ)*|x| := by
  rw [abs_mul]
  norm_num

lemma partialBridge_error_ordered (n : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    |partialBridge n s t - (s-s*t)| ≤ weight n := by
  induction n generalizing s t with
  | zero =>
      have hnn : 0 ≤ s-s*t := by nlinarith
      have hb : s-s*t ≤ (1/4 : ℝ) := by nlinarith [sq_nonneg (s-1/2)]
      simp only [partialBridge, Finset.range_zero, Finset.sum_empty, zero_sub,
        abs_neg, abs_of_nonneg hnn, weight, pow_zero, mul_one]
      exact hb
  | succ n ih =>
      rw [partialBridge_rec, weight_step]
      by_cases ht2 : t ≤ 1/2
      · have hs2 : s ≤ 1/2 := hst.trans ht2
        rw [tent_zero_left hs hs2, tent_zero_left (hs.trans hst) ht2,
          partialBridge_zero_left n (Or.inl (by linarith : 2*s-1 ≤ 0)), add_zero]
        have hh := ih (s := 2*s) (t := 2*t) (by linarith) (by linarith) (by linarith)
        calc
          _ = (1/2 : ℝ)*|partialBridge n (2*s) (2*t) - (2*s-(2*s)*(2*t))| := by
            rw [← abs_half_mul]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
      · by_cases hs2 : 1/2 ≤ s
        · rw [tent_zero_right hs2 (hst.trans ht), tent_zero_right (hs2.trans hst) ht,
            partialBridge_zero_left n (Or.inr (by linarith : 1 ≤ 2*s)), zero_add]
          have hh := ih (s := 2*s-1) (t := 2*t-1) (by linarith) (by linarith) (by linarith)
          calc
            _ = (1/2 : ℝ)*|partialBridge n (2*s-1) (2*t-1) - ((2*s-1)-(2*s-1)*(2*t-1))| := by
              rw [← abs_half_mul]
              congr 1
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
        · rw [tent_zero_left hs (by linarith), tent_zero_right (by linarith) ht,
            partialBridge_zero_right n _ (Or.inr (by linarith : 1 ≤ 2*t)),
            partialBridge_zero_left n (Or.inl (by linarith : 2*s-1 ≤ 0))]
          have he : (1/4 : ℝ)*(2*s)*(2*(1-t)) + (1/2)*(0+0) - (s-s*t) = 0 := by ring
          rw [he, abs_zero]
          unfold weight
          positivity


lemma partialBridge_symm (n : ℕ) (s t : ℝ) : partialBridge n s t = partialBridge n t s := by
  simp only [partialBridge, hatKernel, mul_comm (tent _ _ s) (tent _ _ t)]

lemma partialBridge_error (n : ℕ) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |partialBridge n s t - (min s t-s*t)| ≤ weight n := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst]
    exact partialBridge_error_ordered n hs.1 ht.2 hst
  · rw [partialBridge_symm, min_eq_right hts, mul_comm s t]
    exact partialBridge_error_ordered n ht.1 hs.2 hts

lemma partialBridge_tendsto {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Filter.Tendsto (fun n ↦ partialBridge n s t) Filter.atTop (𝓝 (min s t-s*t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ partialBridge_error n hs ht)
  change Filter.Tendsto (fun n ↦ weight n) Filter.atTop (𝓝 0)
  simpa only [weight, mul_zero] using
    (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)) :
      Filter.Tendsto (fun n ↦ (1/4:ℝ)*(1/2:ℝ)^n) Filter.atTop (𝓝 ((1/4:ℝ)*0)))

abbrev PartialIndex (n : ℕ) := Unit ⊕ (Σ m : Fin n, Fin (2 ^ m.val))

def partialEmbed (n : ℕ) : PartialIndex n → Index
  | .inl u => .inl u
  | .inr ⟨m,k⟩ => .inr ⟨m.val,k⟩

lemma partialEmbed_injective (n : ℕ) : Function.Injective (partialEmbed n) := by
  intro i j hij
  cases i with
  | inl u =>
    cases j with
    | inl v => exact congrArg Sum.inl (Subsingleton.elim _ _)
    | inr j => cases hij
  | inr i =>
    cases j with
    | inl u => cases hij
    | inr j =>
      obtain ⟨m,k⟩ := i
      obtain ⟨l,q⟩ := j
      simp only [partialEmbed, Sum.inr.injEq] at hij
      cases m; cases l
      cases hij
      rfl

def coefficient (n : ℕ) (t : ℝ) : PartialIndex n → ℝ
  | .inl _ => t
  | .inr ⟨m,k⟩ => amplitude m.val * tent m.val k t

def partialPath (n : ℕ) (ω : Noise) : C(Time,ℝ) :=
  ω (.inl ()) • ⟨fun t ↦ t.val, continuous_subtype_val⟩ +
    ∑ m ∈ Finset.range n, level m ω

lemma partialPath_expansion (n : ℕ) (t : Time) (ω : Noise) :
    partialPath n ω t = ∑ i : PartialIndex n, coefficient n t i * ω (partialEmbed n i) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, coefficient, partialEmbed,
    Fintype.sum_unique, partialPath, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, ContinuousMap.sum_apply, level, tentMap,
    ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∑ k : Fin (2^m),
    amplitude m * tent m k t * ω (.inr ⟨m,k⟩)) n]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

lemma coefficient_covariance (n : ℕ) (s t : ℝ) :
    ∑ i : PartialIndex n, coefficient n s i * coefficient n t i =
      s*t + partialBridge n s t := by
  have hamp (m : ℕ) : amplitude m ^ 2 = weight m := by
    have hs : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    simp only [amplitude, mul_pow, weight]
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul, inv_pow, hs]
    norm_num
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, coefficient, Fintype.sum_unique]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∑ k : Fin (2^m),
    amplitude m * tent m k s * (amplitude m * tent m k t)) n]
  congr 1
  unfold partialBridge
  apply Finset.sum_congr rfl
  intro m _
  rw [hatKernel, Finset.mul_sum, ← hamp]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma independent_coordinates : iIndepFun (fun i ω ↦ ω i) law :=
  iIndepFun_infinitePi (fun _ ↦ measurable_id)

lemma finite_coordinate_law (n : ℕ) (c : PartialIndex n → ℝ) :
    HasLaw (fun ω ↦ ∑ i, c i * ω (partialEmbed n i))
      (gaussianReal 0 (∑ i, NNReal.mk ((c i)^2) (sq_nonneg _))) law := by
  have hh (i : PartialIndex n) : HasLaw (fun ω ↦ c i * ω (partialEmbed n i))
      (gaussianReal 0 (NNReal.mk ((c i)^2) (sq_nonneg _))) law := by
    simpa only [mul_zero, mul_one] using
      gaussianReal_const_mul (coordinate_preserving (partialEmbed n i)).hasLaw (c i)
  exact hasLaw_centered_gaussian_sum hh
    ((independent_coordinates.precomp (partialEmbed_injective n)).comp
      (fun i x ↦ c i*x) (fun i ↦ by fun_prop))

lemma square_sum_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℝ) (f : ι → κ → ℝ) :
    ∑ u, (∑ i, c i*f i u)^2 = ∑ i, ∑ j, c i*c j*(∑ u, f i u*f j u) := by
  simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  ring

lemma ae_partialPath_tendsto : ∀ᵐ ω ∂law,
    Tendsto (fun n ↦ partialPath n ω) atTop (𝓝 (path ω)) := by
  filter_upwards [ae_summable_level] with ω hω
  exact tendsto_const_nhds.add hω.hasSum.tendsto_sum_nat

lemma finite_projection_expansion {ι : Type*} [Fintype ι]
    (n : ℕ) (c : ι → ℝ) (t : ι → Time) (ω : Noise) :
    ∑ i, c i * partialPath n ω (t i) =
      ∑ u : PartialIndex n, (∑ i, c i * coefficient n (t i) u) * ω (partialEmbed n u) := by
  simp_rw [partialPath_expansion, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma finite_projection_variance {ι : Type*} [Fintype ι]
    (n : ℕ) (c : ι → ℝ) (t : ι → Time) :
    ∑ u : PartialIndex n, (∑ i, c i * coefficient n (t i) u)^2 =
      ∑ i, ∑ j, c i*c j*((t i : ℝ)*(t j : ℝ)+partialBridge n (t i) (t j)) := by
  rw [square_sum_covariance]
  simp_rw [coefficient_covariance]

lemma finite_projection_law {ι : Type*} [Fintype ι]
    (n : ℕ) (c : ι → ℝ) (t : ι → Time) :
    HasLaw (fun ω ↦ ∑ i, c i * partialPath n ω (t i))
      (gaussianReal 0 (Real.toNNReal
        (∑ i, ∑ j, c i*c j*((t i : ℝ)*(t j : ℝ)+partialBridge n (t i) (t j))))) law := by
  have hh := finite_coordinate_law n (fun u ↦ ∑ i, c i * coefficient n (t i) u)
  simp_rw [finite_projection_expansion]
  convert hh using 2
  rw [← finite_projection_variance]
  change Real.toNNReal (∑ u : PartialIndex n,
    ((NNReal.mk ((∑ i, c i * coefficient n (t i) u)^2) (sq_nonneg _) : ℝ≥0) : ℝ)) = _
  rw [← NNReal.coe_sum, Real.toNNReal_coe]

lemma path_projection_law {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (t : ι → Time) :
    HasLaw (fun ω ↦ ∑ i, c i * path ω (t i))
      (gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, c i*c j*min (t i : ℝ) (t j : ℝ)))) law := by
  refine hasLaw_gaussian_of_ae_tendsto (fun n ↦ finite_projection_law n c t) ?_
    tendsto_const_nhds ?_
  · filter_upwards [ae_partialPath_tendsto] with ω hω
    apply tendsto_finsetSum
    intro i _
    exact tendsto_const_nhds.mul ((continuous_eval_const (t i)).tendsto _ |>.comp hω)
  · apply continuous_real_toNNReal.tendsto _ |>.comp
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    have hh := ((tendsto_const_nhds (x := (t i : ℝ)*(t j : ℝ))).add
      (partialBridge_tendsto (t i).property (t j).property)).const_mul (c i*c j)
    convert hh using 1
    congr 1
    ring

lemma finite_linear_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma finite_path_gaussian {ι : Type*} [Fintype ι] (t : ι → Time) :
    HasGaussianLaw (fun ω i ↦ path ω (t i)) law := by
  classical
  have hm : Measurable (fun ω i ↦ path ω (t i)) :=
    measurable_pi_lambda _ fun coordinate ↦
      (continuous_eval_const (t coordinate)).measurable.comp measurable_path
  constructor
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  refine ⟨0, Real.toNNReal (∑ i, ∑ j,
    L (Pi.single i 1)*L (Pi.single j 1)*min (t i : ℝ) (t j : ℝ)), ?_⟩
  rw [Measure.map_map L.continuous.measurable hm]
  convert (path_projection_law (fun i ↦ L (Pi.single i 1)) t).map_eq using 1
  congr 1
  funext ω
  exact finite_linear_projection L _

lemma path_isGaussianProcess : IsGaussianProcess (fun t ω ↦ path ω t) law where
  hasGaussianLaw I := finite_path_gaussian (fun t : I ↦ t.val)

lemma path_eval_law (t : Time) :
    HasLaw (fun ω ↦ path ω t) (gaussianReal 0 (Real.toNNReal t.val)) law := by
  simpa using path_projection_law (fun _ : Unit ↦ (1:ℝ)) (fun _ ↦ t)

lemma path_mean (t : Time) : ∫ ω, path ω t ∂law = 0 := by
  rw [(path_eval_law t).integral_eq, integral_id_gaussianReal]

lemma path_variance (t : Time) : Var[fun ω ↦ path ω t; law] = t.val := by
  rw [(path_eval_law t).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ t.property.1]

lemma path_add_law (s t : Time) :
    HasLaw (fun ω ↦ path ω s + path ω t)
      (gaussianReal 0 ((s:ℝ)+(t:ℝ)+2*min (s:ℝ) (t:ℝ)).toNNReal) law := by
  have hh := path_projection_law (fun _ : Bool ↦ (1:ℝ)) (fun b ↦ if b then s else t)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, min_self] at hh
  convert hh using 1
  congr 1
  congr 1
  rw [min_comm (t:ℝ) (s:ℝ)]
  ring

lemma path_covariance (s t : Time) :
    cov[fun ω ↦ path ω s, fun ω ↦ path ω t; law] = min (s:ℝ) (t:ℝ) := by
  have hs : 0 ≤ (s:ℝ) := s.property.1
  have ht : 0 ≤ (t:ℝ) := t.property.1
  have hmin : 0 ≤ min (s:ℝ) (t:ℝ) := le_min hs ht
  have hvar := variance_fun_add (path_eval_law s).hasGaussianLaw.memLp_two
    (path_eval_law t).hasGaussianLaw.memLp_two
  rw [path_variance s, path_variance t, (path_add_law s t).variance_eq,
    variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)] at hvar
  linarith

end
end Mo340130.Wiener

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Mo340130
noncomputable section

section
variable {Ω S T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : T → Ω → ℝ}

lemma gaussian_two_terms (hB : IsGaussianProcess B P) (o : T)
    (f : S → T) (a b : S → ℝ) :
    IsGaussianProcess (fun s ω => a s * B (f s) ω + b s * B o ω) P := by
  classical
  apply hB.of_isGaussianProcess
  intro s
  let I : Finset T := {f s, o}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun := fun x => a s * x ⟨f s, by simp [I]⟩ + b s * x ⟨o, by simp [I]⟩
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  exact ⟨I, L, fun _ => rfl⟩

lemma integral_two_terms (hB : IsGaussianProcess B P) (hmean : ∀ t, ∫ ω, B t ω ∂P = 0)
    (s o : T) (a b : ℝ) : ∫ ω, a * B s ω + b * B o ω ∂P = 0 := by
  rw [integral_add, integral_const_mul, integral_const_mul, hmean, hmean, mul_zero, mul_zero, add_zero]
  all_goals exact (hB.hasGaussianLaw_eval _).integrable.const_mul _

lemma covariance_two_terms (hB : IsGaussianProcess B P)
    (s t o : T) (a b c d : ℝ) :
    cov[fun ω => a * B s ω + b * B o ω, fun ω => c * B t ω + d * B o ω; P] =
      a * c * cov[B s, B t; P] + a * d * cov[B s, B o; P] +
      (b * c * cov[B o, B t; P] + b * d * cov[B o, B o; P]) := by
  have := hB.isProbabilityMeasure
  have hm (k : ℝ) (u : T) : MemLp (k • B u) 2 P :=
    (hB.hasGaussianLaw_eval u).memLp_two.const_smul k
  change cov[a • B s + b • B o, c • B t + d • B o; P] = _
  rw [covariance_add_left (hm a s) (hm b o) ((hm c t).add (hm d o)),
    covariance_add_right (hm a s) (hm c t) (hm d o),
    covariance_add_right (hm b o) (hm c t) (hm d o)]
  simp only [covariance_smul_left, covariance_smul_right, mul_assoc]
  ring

end

/-- A fractional linear clock on the unit interval. -/
def clock (k t : ℝ) : ℝ := k ^ 2 * t / (1 + (k ^ 2 - 1) * t)

lemma clock_denominator {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    1 ≤ 1 + (k ^ 2 - 1) * t := by
  have hq : 0 ≤ k ^ 2 - 1 := by nlinarith
  linarith [mul_nonneg hq ht]

lemma clock_mapsTo {k : ℝ} (hk : 1 ≤ k) : MapsTo (clock k) (Icc 0 1) (Icc 0 1) := by
  intro t ht
  have hd := zero_lt_one.trans_le (clock_denominator hk ht.1)
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) ht.1) hd.le, ?_⟩
  rw [clock, div_le_iff₀ hd]
  linarith [ht.2]

lemma clock_mono {k : ℝ} (hk : 1 ≤ k) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    clock k s ≤ clock k t := by
  have h₁ := zero_lt_one.trans_le (clock_denominator hk hs)
  have h₂ := zero_lt_one.trans_le (clock_denominator hk (hs.trans hst))
  rw [clock, clock, div_le_div_iff₀ h₁ h₂]
  nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hst)]

lemma clock_one {k : ℝ} (hk : 1 ≤ k) : clock k 1 = 1 := by
  have hk₀ : k ≠ 0 := by linarith
  simp [clock, pow_ne_zero _ hk₀]

lemma clock_continuous_nonneg {k : ℝ} (hk : 1 ≤ k) :
    Continuous (fun t : ℝ≥0 => (clock k t).toNNReal) := by
  unfold clock
  apply continuous_real_toNNReal.comp
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  exact (zero_lt_one.trans_le (clock_denominator hk t.coe_nonneg)).ne'

def tiltAmp (k t : ℝ) : ℝ := (1 + (k ^ 2 - 1) * t) / k

lemma tiltAmp_pos {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) : 0 < tiltAmp k t := by
  exact div_pos (zero_lt_one.trans_le (clock_denominator hk ht)) (by linarith)

lemma tiltAmp_clock {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    tiltAmp k t * clock k t = k * t := by
  have hk₀ : k ≠ 0 := by linarith
  have hd := (zero_lt_one.trans_le (clock_denominator hk ht)).ne'
  unfold tiltAmp clock
  field_simp [hk₀, hd]

lemma tiltAmp_one {k : ℝ} (hk : 1 ≤ k) : tiltAmp k 1 = k := by
  have hk₀ : k ≠ 0 := by linarith
  unfold tiltAmp
  field_simp
  ring

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- Change the Brownian clock before time one and compensate with the endpoint. -/
def tilted (B : ℝ≥0 → Ω → ℝ) (k : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ 1 then tiltAmp k t * B (clock k t).toNNReal ω + (1 - k) * t * B 1 ω
  else B t ω

lemma tilted_le (B : ℝ≥0 → Ω → ℝ) (k : ℝ) {t : ℝ≥0} (ht : t ≤ 1) :
    tilted B k t = fun ω => tiltAmp k t * B (clock k t).toNNReal ω + (1 - k) * t * B 1 ω := by
  funext ω
  simp [tilted, ht]

lemma tilted_gt (B : ℝ≥0 → Ω → ℝ) (k : ℝ) {t : ℝ≥0} (ht : ¬ t ≤ 1) :
    tilted B k t = B t := by
  funext ω
  simp [tilted, ht]

lemma tilted_one (B : ℝ≥0 → Ω → ℝ) {k : ℝ} (hk : 1 ≤ k) (ω : Ω) :
    tilted B k 1 ω = B 1 ω := by
  simp [tilted, clock_one hk, tiltAmp_one hk]
  ring

lemma tilted_continuous {k : ℝ} (hk : 1 ≤ k) (ω : Ω) (hB : Continuous (B · ω)) :
    Continuous (tilted B k · ω) := by
  apply Continuous.if (p := fun t : ℝ≥0 => t ≤ 1) ?_ ?_ hB
  · intro t ht
    have ht' : t = 1 := mem_singleton_iff.mp (frontier_Iic_subset (1 : ℝ≥0) ht)
    subst t
    simpa [tilted] using tilted_one B hk ω
  · have hBC := hB.comp (clock_continuous_nonneg hk)
    change Continuous (fun t : ℝ≥0 => B (clock k t).toNNReal ω) at hBC
    unfold tiltAmp
    exact (Continuous.mul (by fun_prop) hBC).add (by fun_prop)

variable [MeasurableSpace Ω] {P : Measure Ω}

lemma tilted_isBrownian {k : ℝ} (hk : 1 ≤ k) (hB : IsBrownianReal B P) :
    IsBrownianReal (tilted B k) P := by
  have hG := hB.isGaussianProcess
  have hG' : IsGaussianProcess (tilted B k) P := by
    apply (gaussian_two_terms hG 1 (fun t : ℝ≥0 => if t ≤ 1 then (clock k t).toNNReal else t)
      (fun t => if t ≤ 1 then tiltAmp k t else 1)
      (fun t => if t ≤ 1 then (1 - k) * t else 0)).congr
    intro t
    exact ae_of_all _ fun ω => by by_cases ht : t ≤ 1 <;> simp [tilted, ht]
  refine ⟨hG'.isPreBrownianReal_of_covariance (fun t => ?_) (fun s t hst => ?_),
    hB.cont.mono (fun ω hω => tilted_continuous hk ω hω)⟩
  · by_cases ht : t ≤ 1
    · rw [tilted_le B k ht]
      exact integral_two_terms hG hB.integral_eval _ _ _ _
    · rw [tilted_gt B k ht]
      exact hB.integral_eval t
  · have hk₀ : k ≠ 0 := by linarith
    have hc (u : ℝ≥0) (hu : u ≤ 1) : clock k (u : ℝ) ∈ Icc 0 1 :=
      clock_mapsTo hk ⟨u.coe_nonneg, by exact_mod_cast hu⟩
    have hcast (u : ℝ≥0) (hu : u ≤ 1) :
        ((clock k (u : ℝ)).toNNReal : ℝ) = clock k u :=
      Real.coe_toNNReal _ (hc u hu).1
    by_cases hs : s ≤ 1
    · by_cases ht : t ≤ 1
      · rw [tilted_le B k hs, tilted_le B k ht]
        rw [covariance_two_terms hG]
        simp only [hB.covariance_eval, NNReal.coe_min, NNReal.coe_one,
          hcast s hs, hcast t ht, min_self]
        rw [min_eq_left (clock_mono hk s.coe_nonneg (by exact_mod_cast hst)),
          min_eq_left (hc s hs).2, min_eq_right (hc t ht).2]
        rw [show tiltAmp k s * tiltAmp k t * clock k s =
          tiltAmp k t * (tiltAmp k s * clock k s) by ring,
          show tiltAmp k s * ((1 - k) * (t : ℝ)) * clock k s =
          ((1 - k) * (t : ℝ)) * (tiltAmp k s * clock k s) by ring,
          show (1 - k) * (s : ℝ) * tiltAmp k t * clock k t =
          (1 - k) * (s : ℝ) * (tiltAmp k t * clock k t) by ring,
          tiltAmp_clock hk s.coe_nonneg, tiltAmp_clock hk t.coe_nonneg]
        unfold tiltAmp
        field_simp
        ring
      · have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (le_of_not_ge ht)
        have hright : B t = (fun ω => (1 : ℝ) * B t ω + (0 : ℝ) * B 1 ω) := by simp
        rw [tilted_le B k hs, tilted_gt B k ht, hright, covariance_two_terms hG]
        simp only [mul_one, mul_zero, zero_mul, add_zero]
        simp only [hB.covariance_eval, NNReal.coe_min, NNReal.coe_one, hcast s hs]
        rw [min_eq_left ((hc s hs).2.trans ht'), min_eq_left ht', tiltAmp_clock hk s.coe_nonneg]
        ring
    · have ht : ¬ t ≤ 1 := fun ht => hs (hst.trans ht)
      rw [tilted_gt B k hs, tilted_gt B k ht, hB.covariance_eval, min_eq_left hst]

end
end Mo340130

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Mo340130.Wiener
noncomputable section

/-- Turn a Brownian bridge on the unit interval into Brownian motion on the half-line. -/
def liftTime (t : ℝ≥0) : Time :=
  ⟨(t : ℝ) / (1 + t), div_nonneg t.coe_nonneg (by positivity),
    (div_le_one₀ (by positivity)).2 (by linarith)⟩

lemma liftTime_continuous : Continuous liftTime := by
  refine Continuous.subtype_mk ?_ _
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  positivity

lemma liftTime_mono : Monotone liftTime := by
  intro s t hst
  change (s : ℝ) / (1 + s) ≤ (t : ℝ) / (1 + t)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  nlinarith

def brownian (t : ℝ≥0) (ω : Noise) : ℝ :=
  (1 + (t : ℝ)) * path ω (liftTime t) + (-(t : ℝ)) * path ω 1

lemma brownian_continuous (ω : Noise) : Continuous (brownian · ω) := by
  unfold brownian
  have h := (path ω).continuous.comp liftTime_continuous
  exact (Continuous.mul (by fun_prop) h).add (by fun_prop)

lemma brownian_isBrownian : IsBrownianReal brownian law := by
  have hG := gaussian_two_terms path_isGaussianProcess 1 liftTime
    (fun t => 1 + (t : ℝ)) (fun t => -(t : ℝ))
  refine ⟨hG.isPreBrownianReal_of_covariance ?_ ?_, ae_of_all _ brownian_continuous⟩
  · intro t
    exact integral_two_terms path_isGaussianProcess path_mean _ _ _ _
  · intro s t hst
    rw [covariance_two_terms path_isGaussianProcess]
    simp only [path_covariance, show ((1 : Time) : ℝ) = 1 from rfl, min_self,
      min_eq_left (show (liftTime s : ℝ) ≤ (liftTime t : ℝ) from liftTime_mono hst),
      min_eq_left (liftTime s).property.2, min_eq_right (liftTime t).property.2]
    change (1 + (s : ℝ)) * (1 + (t : ℝ)) * ((s : ℝ) / (1 + (s : ℝ))) +
      (1 + (s : ℝ)) * (-(t : ℝ)) * ((s : ℝ) / (1 + (s : ℝ))) +
      ((-(s : ℝ)) * (1 + (t : ℝ)) * ((t : ℝ) / (1 + (t : ℝ))) +
        (-(s : ℝ)) * (-(t : ℝ)) * 1) = s
    have hs₀ : 1 + (s : ℝ) ≠ 0 := by positivity
    have ht₀ : 1 + (t : ℝ) ≠ 0 := by positivity
    field_simp [hs₀, ht₀]
    ring

end
end Mo340130.Wiener

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Mo340130

lemma betaDensity_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 ≤ betaPDFReal a b t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · exact (betaPDFReal_pos ht.1 ht.2 ha hb).le
  · simp [betaPDFReal, show ¬ (0 < t ∧ t < 1) from ht]

lemma integrable_beta_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    Integrable g (betaMeasure a b) ↔ Integrable (fun t => betaPDFReal a b t * g t) := by
  rw [betaMeasure, integrable_withDensity_iff_integrable_smul'
    (f := betaPDF a b) (by unfold betaPDF; fun_prop)
    (ae_of_all _ fun t => ENNReal.ofReal_lt_top)]
  simp only [betaPDF, ENNReal.toReal_ofReal (betaDensity_nonneg ha hb _), smul_eq_mul]

lemma beta_density_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (betaPDFReal a b) := by
  have := isProbabilityMeasureBeta ha hb
  simpa using (integrable_beta_iff ha hb (fun _ => 1)).mp (integrable_const 1)

lemma beta_negative_power {a r : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => t ^ (-r)) (betaMeasure a a) ↔ r < a := by
  have hcalc (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      betaPDFReal a a t * t ^ (-r) =
        (1 / beta a a) * t ^ (a - 1 - r) * (1 - t) ^ (a - 1) := by
    rw [betaPDFReal, if_pos (show 0 < t ∧ t < 1 from ht),
      show a - 1 - r = (a - 1) + (-r) by ring, Real.rpow_add ht.1]
    ring
  rw [integrable_beta_iff ha ha]
  constructor
  · intro h
    let c := min 1 ((1 / 2 : ℝ) ^ (a - 1))
    have hc : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
    have hc_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : c ≤ (1 - t) ^ (a - 1) := by
      by_cases h₀ : 0 ≤ a - 1
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) (by linarith [ht.2]) h₀)
      · have h' := Real.rpow_le_rpow_of_nonpos (x := 1 - t) (y := 1)
          (by linarith [ht.2]) (by linarith [ht.1]) (le_of_not_ge h₀)
        exact (min_le_left _ _).trans (by simpa using h')
    have hlocal : IntegrableOn (fun t : ℝ => t ^ (a - 1 - r)) (Ioo 0 (1 / 2)) := by
      apply (h.integrableOn.const_mul (beta a a / c)).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _), hcalc t ht']
      calc
        t ^ (a - 1 - r) = (c * t ^ (a - 1 - r)) / c := by field_simp
        _ ≤ ((1 - t) ^ (a - 1) * t ^ (a - 1 - r)) / c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_le t ht)
            (Real.rpow_nonneg ht.1.le _)) hc.le
        _ = beta a a / c * (1 / beta a a * t ^ (a - 1 - r) * (1 - t) ^ (a - 1)) := by
          field_simp [(beta_pos ha ha).ne']
    have h' := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mp hlocal
    linarith
  · intro hr
    have ha' : 0 < a - r := sub_pos.mpr hr
    have h := (beta_density_integrable ha' ha).const_mul (beta (a - r) a / beta a a)
    apply h.congr
    filter_upwards with t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [hcalc t ht, betaPDFReal, if_pos (show 0 < t ∧ t < 1 from ht),
        show a - r - 1 = a - 1 - r by ring]
      field_simp [(beta_pos ha' ha).ne', (beta_pos ha ha).ne']
    · have ht' : ¬ (0 < t ∧ t < 1) := ht
      simp [betaPDFReal, ht']

lemma beta_positive_ae {a b : ℝ} :
    ∀ᵐ t ∂betaMeasure a b, t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change betaMeasure a b (Ioo (0 : ℝ) 1)ᶜ = 0
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo.compl]
  apply setLIntegral_eq_zero measurableSet_Ioo.compl
  intro t ht
  have ht' : ¬ (0 < t ∧ t < 1) := ht
  simp [betaPDF, betaPDFReal, ht']

lemma hasLaw_beta_negative_power {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a r : ℝ} (ha : 0 < a) (hX : HasLaw X (betaMeasure a a) P) :
    Integrable (fun ω => X ω ^ (-r)) P ↔ r < a := by
  rw [← beta_negative_power ha, ← hX.map_eq, integrable_map_measure]
  · rfl
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact hX.aemeasurable

lemma beta_shape_eq_of_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a b c C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hX : HasLaw X (betaMeasure a a) P) (hY : HasLaw Y (betaMeasure b b) P)
    (h : ∀ᵐ ω ∂P, c * X ω ≤ Y ω ∧ Y ω ≤ C * X ω) : a = b := by
  have hXp : ∀ᵐ ω ∂P, 0 < X ω := by
    exact ((hX.ae_iff (measurableSet_setOfPred.mp measurableSet_Ioo)).2 beta_positive_ae).mono
      fun _ hx => hx.1
  have hle {U V : Ω → ℝ} {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
      (hUp : ∀ᵐ ω ∂P, 0 < U ω)
      (hUV : ∀ᵐ ω ∂P, d * U ω ≤ V ω) (hUi : Integrable (fun ω => U ω ^ (-r)) P)
      (hV : AEMeasurable V P) : Integrable (fun ω => V ω ^ (-r)) P := by
    have hm : Measurable (fun t : ℝ => t ^ (-r)) := by fun_prop
    apply (hUi.const_mul (d ^ (-r))).mono' (hm.comp_aemeasurable hV).aestronglyMeasurable
    filter_upwards [hUp, hUV] with ω hω hω'
    have hp := mul_pos hd hω
    change ‖V ω ^ (-r)‖ ≤ d ^ (-r) * U ω ^ (-r)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp.le.trans hω') _), ← Real.mul_rpow hd.le hω.le]
    exact Real.rpow_le_rpow_of_nonpos hp hω' (neg_nonpos.mpr hr)
  apply le_antisymm
  · by_contra! hba
    have hUi := (hasLaw_beta_negative_power (r := b) ha hX).2 hba
    exact lt_irrefl b ((hasLaw_beta_negative_power hb hY).1
      (hle hc hb.le hXp (h.mono fun _ hx => hx.1) hUi hY.aemeasurable))
  · by_contra! hab
    have hYp : ∀ᵐ ω ∂P, 0 < Y ω := by
      filter_upwards [hXp, h] with ω hω hω'
      exact (mul_pos hc hω).trans_le hω'.1
    have hYX : ∀ᵐ ω ∂P, C⁻¹ * Y ω ≤ X ω := by
      filter_upwards [h] with ω hω
      rw [← div_eq_inv_mul, div_le_iff₀ hC]
      simpa [mul_comm] using hω.2
    have hVi := (hasLaw_beta_negative_power (r := a) hb hY).2 hab
    exact lt_irrefl a ((hasLaw_beta_negative_power ha hX).1
      (hle (inv_pos.mpr hC) ha.le hYp hYX hVi hX.aemeasurable))

end Mo340130

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Mo340130
noncomputable section

def inverseClock (k u : ℝ) : ℝ := u / (k ^ 2 - (k ^ 2 - 1) * u)

lemma inverseClock_denominator {k u : ℝ} (hk : 1 ≤ k) (hu : u ≤ 1) :
    1 ≤ k ^ 2 - (k ^ 2 - 1) * u := by
  have hq : 0 ≤ k ^ 2 - 1 := by nlinarith
  linarith [mul_nonneg hq (sub_nonneg.mpr hu)]

lemma inverseClock_mapsTo {k : ℝ} (hk : 1 ≤ k) :
    MapsTo (inverseClock k) (Icc 0 1) (Icc 0 1) := by
  intro u hu
  have hd := inverseClock_denominator hk hu.2
  exact ⟨div_nonneg hu.1 (zero_le_one.trans hd),
    (div_le_one₀ (zero_lt_one.trans_le hd)).2 (hu.2.trans hd)⟩

lemma inverseClock_clock {k t : ℝ} (hk : 1 ≤ k) (ht : t ∈ Icc 0 1) :
    inverseClock k (clock k t) = t := by
  have hd := (zero_lt_one.trans_le (clock_denominator hk ht.1)).ne'
  have hd' := (zero_lt_one.trans_le (inverseClock_denominator hk (clock_mapsTo hk ht).2)).ne'
  have h : clock k t * (1 + (k ^ 2 - 1) * t) = k ^ 2 * t :=
    div_mul_cancel₀ _ hd
  apply (div_eq_iff hd').2
  linear_combination h

lemma clock_inverseClock {k u : ℝ} (hk : 1 ≤ k) (hu : u ∈ Icc 0 1) :
    clock k (inverseClock k u) = u := by
  have hd := (zero_lt_one.trans_le (inverseClock_denominator hk hu.2)).ne'
  have hd' := (zero_lt_one.trans_le (clock_denominator hk (inverseClock_mapsTo hk hu).1)).ne'
  have h : inverseClock k u * (k ^ 2 - (k ^ 2 - 1) * u) = u :=
    div_mul_cancel₀ _ hd
  apply (div_eq_iff hd').2
  linear_combination h

lemma fractional_lipschitz {a b c : ℝ} {K : ℝ≥0} (hK : |a*b| ≤ K)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ b + c*t) :
    LipschitzOnWith K (fun t => a*t / (b+c*t)) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' := zero_lt_one.trans_le (hd x hx)
  have hy' := zero_lt_one.trans_le (hd y hy)
  have hd' : 1 ≤ (b+c*x)*(b+c*y) := one_le_mul_of_one_le_of_one_le (hd x hx) (hd y hy)
  rw [Real.dist_eq, Real.dist_eq]
  rw [show a*x / (b+c*x) - a*y / (b+c*y) = (a*b)*(x-y) / ((b+c*x)*(b+c*y)) by
    rw [div_sub_div _ _ hx'.ne' hy'.ne']
    congr 1
    ring]
  rw [abs_div, abs_mul, abs_of_pos (mul_pos hx' hy')]
  exact (div_le_self (by positivity) hd').trans (mul_le_mul_of_nonneg_right hK (abs_nonneg _))

lemma clock_lipschitz {k : ℝ} (hk : 1 ≤ k) :
    LipschitzOnWith ((k ^ 2).toNNReal) (clock k) (Icc 0 1) := by
  apply fractional_lipschitz (a := k ^ 2) (b := 1) (c := k ^ 2 - 1)
  · simp [Real.coe_toNNReal _ (sq_nonneg k), abs_of_nonneg (sq_nonneg k)]
  · exact fun _ ht => clock_denominator hk ht.1

lemma inverseClock_lipschitz {k : ℝ} (hk : 1 ≤ k) :
    LipschitzOnWith ((k ^ 2).toNNReal) (inverseClock k) (Icc 0 1) := by
  have hK : |(1 : ℝ) * k ^ 2| ≤ ((k ^ 2).toNNReal : ℝ) := by
    rw [one_mul, abs_of_nonneg (sq_nonneg k), Real.coe_toNNReal _ (sq_nonneg k)]
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ k ^ 2 + -(k ^ 2 - 1) * t := by
    simpa only [neg_mul, ← sub_eq_add_neg] using inverseClock_denominator hk ht.2
  have hf : (fun t : ℝ => 1 * t / (k ^ 2 + -(k ^ 2 - 1) * t)) = inverseClock k := by
    funext t
    simp only [inverseClock, one_mul, neg_mul, sub_eq_add_neg]
  rw [← hf]
  exact fractional_lipschitz hK hd

lemma volume_unit_ne_top : volume (Icc (0 : ℝ) 1) ≠ ∞ := by simp [Real.volume_Icc]

lemma realVolume_image_le {f : ℝ → ℝ} {S : Set ℝ} {K : ℝ≥0}
    (hS : S ⊆ Icc 0 1) (hf : LipschitzOnWith K f (Icc 0 1)) :
    volume.real (f '' S) ≤ (K : ℝ) * volume.real S := by
  have h := (hf.mono hS).hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at h
  have htop : (K : ℝ≥0∞) * volume S ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      ((measure_mono hS).trans_lt (lt_top_iff_ne_top.mpr volume_unit_ne_top)).ne
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using ENNReal.toReal_mono htop h

variable {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)

lemma occupation_le_one (x : ℝ) (ω : Ω) :
    OMA.S_mo_340130.occupation B x ω ≤ 1 := by
  unfold OMA.S_mo_340130.occupation
  calc
    _ ≤ volume.real (Icc (0 : ℝ) 1) :=
      measureReal_mono (fun _ ht => ht.1) volume_unit_ne_top
    _ = 1 := by norm_num [Real.volume_real_Icc]

lemma tilted_occupation_eq {k : ℝ} (hk : 1 ≤ k) (ω : Ω) :
    OMA.S_mo_340130.occupation (tilted B k) (1 - k) ω =
      volume.real {t : ℝ | t ∈ Icc 0 1 ∧ 0 < B (clock k t).toNNReal ω} := by
  unfold OMA.S_mo_340130.occupation
  congr 1
  ext t
  constructor
  all_goals
    rintro ⟨ht, h⟩
    have htc := Real.coe_toNNReal _ (ht.1 : 0 ≤ t)
    have hle : t.toNNReal ≤ 1 := by
      exact_mod_cast (show (t.toNNReal : ℝ) ≤ (1 : ℝ) by rw [htc]; exact ht.2)
    have he : (1 - k) * t * tilted B k 1 ω < tilted B k t.toNNReal ω ↔
        0 < B (clock k t).toNNReal ω := by
      rw [tilted_one B hk, tilted_le B k hle, htc]
      rw [lt_add_iff_pos_left, mul_pos_iff_of_pos_left (tiltAmp_pos hk ht.1)]
    exact ⟨ht, by first | exact he.mp h | exact he.mpr h⟩

lemma occupation_comparable {k : ℝ} (hk : 1 ≤ k) (ω : Ω) :
    (k ^ 2)⁻¹ * OMA.S_mo_340130.occupation B 0 ω ≤
      OMA.S_mo_340130.occupation (tilted B k) (1 - k) ω ∧
    OMA.S_mo_340130.occupation (tilted B k) (1 - k) ω ≤
      k ^ 2 * OMA.S_mo_340130.occupation B 0 ω := by
  let S := {t : ℝ | t ∈ Icc 0 1 ∧ 0 < B t.toNNReal ω}
  let T := {t : ℝ | t ∈ Icc 0 1 ∧ 0 < B (clock k t).toNNReal ω}
  have hST : clock k '' T = S := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨clock_mapsTo hk hu.1, hu.2⟩
    · intro ht
      refine ⟨inverseClock k t, ⟨inverseClock_mapsTo hk ht.1, ?_⟩, clock_inverseClock hk ht.1⟩
      rw [clock_inverseClock hk ht.1]
      exact ht.2
  have hTS : inverseClock k '' S = T := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨inverseClock_mapsTo hk hu.1, ?_⟩
      rw [clock_inverseClock hk hu.1]
      exact hu.2
    · intro ht
      exact ⟨clock k t, ⟨clock_mapsTo hk ht.1, ht.2⟩, inverseClock_clock hk ht.1⟩
  rw [tilted_occupation_eq B hk]
  have h0 : OMA.S_mo_340130.occupation B 0 ω = volume.real S := by
    simp [OMA.S_mo_340130.occupation, S]
  rw [h0]
  change (k ^ 2)⁻¹ * volume.real S ≤ volume.real T ∧ volume.real T ≤ k ^ 2 * volume.real S
  have h₁ := realVolume_image_le (S := T) (fun _ ht => ht.1) (clock_lipschitz hk)
  have h₂ := realVolume_image_le (S := S) (fun _ ht => ht.1) (inverseClock_lipschitz hk)
  rw [hST, Real.coe_toNNReal _ (sq_nonneg k)] at h₁
  rw [hTS, Real.coe_toNNReal _ (sq_nonneg k)] at h₂
  refine ⟨?_, h₂⟩
  rw [← div_eq_inv_mul, div_le_iff₀ (by nlinarith : 0 < k ^ 2), mul_comm]
  exact h₁

end
end Mo340130

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Mo340130
noncomputable section

def stretch (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 1)

lemma stretch_ge_one (n : ℕ) : 1 ≤ stretch n := by
  simp [stretch]

lemma stretch_sq (n : ℕ) : stretch n ^ 2 = (n : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

lemma clock_tendsto_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (clock (stretch n) t).toNNReal) atTop (𝓝 1) := by
  have hden : Tendsto (fun n : ℕ => 1 + (n : ℝ) * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
  have h := tendsto_const_nhds (x := 1 - t) |>.div_atTop hden
  have h' : Tendsto (fun n => clock (stretch n) t) atTop (𝓝 1) := by
    have htend := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
    simp only [sub_zero] at htend
    apply htend.congr
    intro n
    rw [clock, stretch_sq, add_sub_cancel_right]
    field_simp [show 1 + (n : ℝ) * t ≠ 0 by positivity]
    ring
  simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto 1).comp h'

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- As the clock speeds up, almost all the time lies near its right endpoint. -/
lemma tilted_occupation_tendsto (ω : Ω) (hω : Continuous (B · ω)) (hne : B 1 ω ≠ 0) :
    Tendsto (fun n => OMA.S_mo_340130.occupation (tilted B (stretch n)) (1 - stretch n) ω)
      atTop (𝓝 (if 0 < B 1 ω then 1 else 0)) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  have hν : ν univ = 1 := by simp [ν, Real.volume_Icc]
  have : IsProbabilityMeasure ν := ⟨hν⟩
  let S (n : ℕ) := {t : ℝ | 0 < B (clock (stretch n) t).toNNReal ω}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    have hm : Measurable (fun t : ℝ => (clock (stretch n) t).toNNReal) := by
      unfold clock
      fun_prop
    exact measurableSet_lt measurable_const (hω.measurable.comp hm)
  let f (n : ℕ) : ℝ → ℝ := (S n).indicator (fun _ => 1)
  have he (n : ℕ) :
      OMA.S_mo_340130.occupation (tilted B (stretch n)) (1 - stretch n) ω =
        ∫ t, f n t ∂ν := by
    rw [tilted_occupation_eq B (stretch_ge_one n)]
    change _ = ∫ t, (S n).indicator (fun _ => (1 : ℝ)) t ∂ν
    rw [integral_indicator (hS n), setIntegral_const, smul_eq_mul, mul_one]
    change _ = ((volume : Measure ℝ).restrict (Icc 0 1)).real (S n)
    rw [measureReal_restrict_apply (hS n), inter_comm]
    rfl
  have hlim : Tendsto (fun n => ∫ t, f n t ∂ν) atTop
      (𝓝 (∫ _ : ℝ, (if 0 < B 1 ω then (1 : ℝ) else 0) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · exact fun n => (measurable_const.indicator (hS n)).aestronglyMeasurable
    · intro n
      exact ae_of_all ν fun t => by by_cases ht : t ∈ S n <;> simp [f, ht]
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1)),
        ae_mono (Measure.restrict_le_self (s := Icc (0 : ℝ) 1)) (volume.ae_ne (0 : ℝ))]
        with t ht htz
      have hval := (hω.tendsto 1).comp (clock_tendsto_one (lt_of_le_of_ne ht.1 htz.symm))
      by_cases hp : 0 < B 1 ω
      · simp only [if_pos hp]
        apply tendsto_const_nhds.congr'
        filter_upwards [hval.eventually (lt_mem_nhds hp)] with n hn
        have hmem : t ∈ S n := hn
        simp [f, hmem]
      · have hn : B 1 ω < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
        simp only [if_neg hp]
        apply tendsto_const_nhds.congr'
        filter_upwards [hval.eventually (gt_mem_nhds hn)] with n hn'
        have hmem : t ∉ S n := not_lt_of_gt hn'
        simp [f, hmem]
  simp only [integral_const, measureReal_def, hν, ENNReal.toReal_one, one_smul] at hlim
  simpa only [he] using hlim

lemma brownian_endpoint_ne_zero [MeasurableSpace Ω] {P : Measure Ω}
    (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P, B 1 ω ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := (1 : ℝ≥0)) (by norm_num)
  apply ((hB.hasLaw_eval 1).ae_iff (p := fun t => t ≠ 0) (by fun_prop)).2
  exact (gaussianReal 0 1).ae_ne 0

/-- The two-sided bounds force a single shape, whereas the limiting law is on the endpoints. -/
lemma not_all_occupations_beta [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hB : IsBrownianReal B P)
    (h : ∀ (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → ∀ x : ℝ,
      ∃ y : ℝ, 0 < y ∧ HasLaw (OMA.S_mo_340130.occupation W x) (betaMeasure y y) P) :
    False := by
  obtain ⟨a, ha, haLaw⟩ := h B hB 0
  let U (n : ℕ) := OMA.S_mo_340130.occupation (tilted B (stretch n)) (1 - stretch n)
  have hU (n : ℕ) : HasLaw (U n) (betaMeasure a a) P := by
    have hk := stretch_ge_one n
    obtain ⟨b, hb, hbLaw⟩ := h _ (tilted_isBrownian hk hB) (1 - stretch n)
    have hk₂ : 0 < stretch n ^ 2 := by nlinarith
    have hab := beta_shape_eq_of_comparison ha hb (inv_pos.mpr hk₂) hk₂ haLaw hbLaw
      (ae_of_all _ (occupation_comparable B hk))
    simpa only [U, ← hab] using hbLaw
  let g (t : ℝ) := t * (1 - t)
  have hg : Continuous g := by unfold g; fun_prop
  have hlim : Tendsto (fun n => ∫ ω, g (U n ω) ∂P) atTop (𝓝 0) := by
    have hd := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ω => g (U n ω))
      (f := fun _ => 0) (fun _ => 1)
      (fun n => (hg.measurable.comp_aemeasurable (hU n).aemeasurable).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · simpa using hd
    · intro n
      exact ae_of_all _ fun ω => by
        have h₀ : 0 ≤ U n ω := ENNReal.toReal_nonneg
        have h₁ : U n ω ≤ 1 := occupation_le_one _ _ _
        have hnonneg : 0 ≤ U n ω * (1 - U n ω) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
        rw [show g (U n ω) = U n ω * (1 - U n ω) from rfl, Real.norm_of_nonneg hnonneg]
        nlinarith [sq_nonneg (U n ω)]
    · filter_upwards [hB.cont, brownian_endpoint_ne_zero hB] with ω hω hne
      have ht := (hg.tendsto _).comp (tilted_occupation_tendsto ω hω hne)
      by_cases hp : 0 < B 1 ω <;> simpa [U, g, hp, Function.comp_def] using ht
  have hconst (n : ℕ) : (∫ ω, g (U n ω) ∂P) = ∫ t, g t ∂betaMeasure a a :=
    (hU n).integral_comp hg.measurable.aestronglyMeasurable
  simp_rw [hconst] at hlim
  have hz : (∫ t, g t ∂betaMeasure a a) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have hgpos : ∀ᵐ t ∂betaMeasure a a, 0 < g t :=
    (beta_positive_ae (a := a) (b := a)).mono fun t ht => mul_pos ht.1 (sub_pos.mpr ht.2)
  have hgi : Integrable g (betaMeasure a a) := by
    apply (integrable_const (1 : ℝ)).mono' hg.measurable.aestronglyMeasurable
    filter_upwards [beta_positive_ae (a := a) (b := a)] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))]
    nlinarith [sq_nonneg t]
  have hgs : Function.support g =ᵐ[betaMeasure a a] univ :=
    hgpos.mono fun t ht => propext (iff_true_intro (ne_of_gt ht))
  have hp : 0 < ∫ t, g t ∂betaMeasure a a := by
    apply (integral_pos_iff_support_of_nonneg_ae (hgpos.mono fun _ ht => ht.le) hgi).2
    rw [measure_congr hgs, measure_univ]
    exact zero_lt_one
  exact hp.ne' hz

end
end Mo340130

open MeasureTheory ProbabilityTheory Mo340130
open scoped NNReal


-- Problem: mo-340130
-- Credit: @apullin
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340130.main) := by
  intro h
  let P : Measure (ULift Wiener.Noise) := Wiener.law.map ULift.up
  let W (t : ℝ≥0) (ω : ULift Wiener.Noise) := Wiener.brownian t ω.down
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Wiener.law.map ULift.up))
  have hDown : HasLaw (ULift.down : ULift Wiener.Noise → Wiener.Noise) Wiener.law P := by
    refine ⟨measurable_down.aemeasurable, ?_⟩
    change (Wiener.law.map ULift.up).map ULift.down = Wiener.law
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  have hW : IsBrownianReal W P := by
    refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun ω => Wiener.brownian_continuous ω.down⟩
    exact (Wiener.brownian_isBrownian.hasLaw I).comp hDown
  exact not_all_occupations_beta P hW (fun V hV => h P V hV)
