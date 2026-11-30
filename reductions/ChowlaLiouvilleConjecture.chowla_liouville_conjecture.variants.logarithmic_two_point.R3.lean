import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
Reduction of the logarithmic two-point Chowla theorem following Tao, Forum
Math. Pi 4 (2016), e8, arXiv:1509.05422. The three inputs are entropy decrement
at a bounded scale, short interval Fourier uniformity, and a prime fourth
moment bound. The proof reindexes the divisibility graph exactly, controls its
cutoff error and the cyclic block boundary, and performs the Fourier argument.
-/

-- Credit: @apullin

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3

open AddChar ArithmeticFunction Filter Finset Topology
open scoped ComplexConjugate ZMod

noncomputable section

/-- Entropy decrement: on some block length in a bounded range, the logarithmic
mean of the divisibility graph differs little from the model with weights 1/p. -/
def H1 : Prop :=
  let logWeightedSum (f : ℕ → ℝ) (N : ℕ) :=
    ∑ i ∈ range N, ((i : ℝ) + 1)⁻¹ * f (i + 1)
  let logMean (N : ℕ) (f : ℕ → ℝ) : ℝ := logWeightedSum f N / (harmonic N : ℝ)
  let correlation (a n : ℕ) : ℝ := (liouville n : ℝ) * (liouville (n + a) : ℝ)
  let band (q M : ℕ) : Finset ℕ := (Ioc (M / (2 * q)) (M / q)).filter Nat.Prime
  let primeMass (q M : ℕ) : ℝ := ∑ p ∈ band q M, (p : ℝ)⁻¹
  let graph (a q M n : ℕ) : ℝ :=
    ∑ p ∈ band q M, ∑ j ∈ range (M - p * a),
      if p ∣ n + j then correlation (p * a) (n + j) else 0
  let model (a q M n : ℕ) : ℝ :=
    ∑ p ∈ band q M, (p : ℝ)⁻¹ * ∑ j ∈ range (M - p * a), correlation (p * a) (n + j)
  ∀ a q : ℕ, 0 < a → 2 * a ≤ q → ∀ η : ℝ, 0 < η → ∀ M₀ : ℕ, 2 ≤ M₀ →
    ∃ M₁ : ℕ, M₀ ≤ M₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∃ M ∈ Icc M₀ M₁, |logMean N (fun n => graph a q M n - model a q M n)| ≤
        η * ((M : ℝ) * primeMass q M)

/-- Short interval Fourier uniformity: the mean modulus of an individual
normalized Fourier coefficient is small, uniformly in the frequency. -/
def H2 : Prop :=
  let logWeightedSum (f : ℕ → ℝ) (N : ℕ) :=
    ∑ i ∈ range N, ((i : ℝ) + 1)⁻¹ * f (i + 1)
  let logMean (N : ℕ) (f : ℕ → ℝ) : ℝ := logWeightedSum f N / (harmonic N : ℝ)
  let wordFourier {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (k : ZMod M) : ℂ :=
    (M : ℂ)⁻¹ * ZMod.dft (fun j => (f j : ℂ)) k
  let word (M : ℕ) (n : ℕ) (j : ZMod M) : ℝ := ArithmeticFunction.liouville (n + j.val)
  ∀ δ : ℝ, 0 < δ → ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ᶠ N : ℕ in atTop, ∀ k : ZMod M,
      logMean N (fun n => ‖wordFourier (word M n) k‖) ≤ δ

/-- The normalized reciprocal prime weights have bounded Fourier fourth moment. -/
def H3 : Prop :=
  let shiftKernel {M : ℕ} [NeZero M] {ι : Type} (P : Finset ι) (w : ι → ℝ) (t : ι → ZMod M) (k : ZMod M) : ℂ :=
    ∑ p ∈ P, (w p : ℂ) * ZMod.stdAddChar (t p * k)
  let band (q M : ℕ) : Finset ℕ := (Ioc (M / (2 * q)) (M / q)).filter Nat.Prime
  let primeMass (q M : ℕ) : ℝ := ∑ p ∈ band q M, (p : ℝ)⁻¹
  let weight (q M p : ℕ) : ℝ := (p : ℝ)⁻¹ / primeMass q M
  let shift (a M p : ℕ) : ZMod M := (p * a : ℕ)
  ∀ a q : ℕ, 0 < a → 2 * a ≤ q → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
    ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      (∑ k : ZMod M, ‖shiftKernel (band q M) (weight q M) (shift a M) k‖ ^ 4) ≤ C

lemma harmonic_eq_range (N : ℕ) :
    (harmonic N : ℝ) = ∑ i ∈ range N, ((i : ℝ) + 1)⁻¹ := by
  simp [harmonic]

lemma harmonic_tendsto_atTop : Tendsto (fun N : ℕ => (harmonic N : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono log_add_one_le_harmonic
  exact Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

lemma harmonic_div_log_tendsto_one :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_harmonic_sub_log.div_atTop ht).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [ht.eventually_gt_atTop 0] with N hn
  field_simp
  ring

lemma sum_Icc_eq_range_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n) = ∑ i ∈ range N, f (i + 1) := by
  rw [range_eq_Ico, sum_Ico_add' f 0 N (c := 1)]
  simp [Ico_add_one_right_eq_Icc]

lemma liouville_real_sq {n : ℕ} (hn : n ≠ 0) : (liouville n : ℝ) ^ 2 = 1 := by
  rw [liouville_apply hn]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [pow_right_comm]
  norm_num

lemma abs_liouville_real_le (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [liouville_apply hn, abs_pow]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
  intro h₁ h₂ h₃

  let logWeightedSum (f : ℕ → ℝ) (N : ℕ) :=
    ∑ i ∈ range N, ((i : ℝ) + 1)⁻¹ * f (i + 1)

  let logMean (N : ℕ) (f : ℕ → ℝ) : ℝ := logWeightedSum f N / (harmonic N : ℝ)

  have logMean_eq_sum_Icc (N : ℕ) (f : ℕ → ℝ) :
      logMean N f = (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ * f n) / (harmonic N : ℝ) := by
    simp only [logMean, logWeightedSum, sum_Icc_eq_range_succ, Nat.cast_add, Nat.cast_one]

  have logMean_sub (N : ℕ) (f g : ℕ → ℝ) :
      logMean N (fun n => f n - g n) = logMean N f - logMean N g := by
    simp only [logMean, logWeightedSum, mul_sub, sum_sub_distrib, sub_div]

  have logMean_const_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
      logMean N (fun n => c * f n) = c * logMean N f := by
    simp only [logMean, logWeightedSum, ← mul_div_assoc, mul_sum, mul_left_comm c]

  have logMean_sum {ι : Type} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
      logMean N (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, logMean N (f i) := by
    simp only [logMean, logWeightedSum, mul_sum, sum_div]
    exact sum_comm

  have logMean_nonneg (N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : 0 ≤ logMean N f := by
    unfold logMean logWeightedSum
    rw [harmonic_eq_range]
    exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (by positivity) (hf _)) (by positivity)

  have logMean_mono (N : ℕ) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
      logMean N f ≤ logMean N g := by
    simpa only [logMean_sub, sub_nonneg] using logMean_nonneg N (fun n => sub_nonneg.mpr (h n))

  have logMean_abs_le (N : ℕ) (f : ℕ → ℝ) :
      |logMean N f| ≤ logMean N (fun n => |f n|) := by
    have hN : 0 ≤ (harmonic N : ℝ) := by rw [harmonic_eq_range]; positivity
    unfold logMean logWeightedSum
    rw [abs_div, abs_of_nonneg hN]
    apply div_le_div_of_nonneg_right _ hN
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    exact sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (by positivity)]

  have logMean_const {N : ℕ} (hN : 0 < (harmonic N : ℝ)) (c : ℝ) :
      logMean N (fun _ => c) = c := by
    unfold logMean logWeightedSum
    rw [← sum_mul, ← harmonic_eq_range]
    field_simp

  have logMean_add (N : ℕ) (f g : ℕ → ℝ) :
      logMean N (fun n => f n + g n) = logMean N f + logMean N g := by
    simp only [logMean, logWeightedSum, mul_add, sum_add_distrib, add_div]

  have tendsto_logNorm_difference_zero {f : ℕ → ℝ} (B : ℝ) (h : ∀ N, |f N| ≤ B) :
      Tendsto (fun N : ℕ => f N / (harmonic N : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
      (harmonic_tendsto_atTop.const_div_atTop B)
    filter_upwards [harmonic_tendsto_atTop.eventually_gt_atTop 0] with N hN
    rw [abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right (h N) hN.le

  have logWeightedSum_shift_one_bound (f : ℕ → ℝ) {B : ℝ}
      (hf : ∀ n, |f n| ≤ B) (N : ℕ) :
      |logWeightedSum (fun n => f (n + 1)) N - logWeightedSum f N| ≤ 2 * B := by
    let w (i : ℕ) := ((i : ℝ) + 1)⁻¹
    have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
    have hw' (i : ℕ) : w (i + 1) ≤ w i := by
      dsimp [w]
      apply inv_anti₀ (by positivity)
      push_cast
      linarith
    have heq : logWeightedSum (fun n => f (n + 1)) N - logWeightedSum f N =
        (∑ i ∈ range N, (w i - w (i + 1)) * f (i + 1 + 1)) +
          (w N * f (N + 1) - f 1) := by
      have h1 : logWeightedSum f (N + 1) = logWeightedSum f N + w N * f (N + 1) :=
        sum_range_succ _ _
      have h2 : logWeightedSum f (N + 1) = (∑ i ∈ range N, w (i + 1) * f (i + 1 + 1)) + f 1 := by
        simpa [w, logWeightedSum] using (sum_range_succ' (fun i => w i * f (i + 1)) N)
      simp only [sub_mul, sum_sub_distrib]
      change (∑ i ∈ range N, w i * f (i + 1 + 1)) - _ = _
      linarith only [h1, h2]
    rw [heq]
    apply (abs_add_le ..).trans
    have hs : |∑ i ∈ range N, (w i - w (i + 1)) * f (i + 1 + 1)| ≤ (1 - w N) * B := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ range N, (w i - w (i + 1)) * B := by
          exact sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw' i))]
            exact mul_le_mul_of_nonneg_left (hf _) (sub_nonneg.mpr (hw' i))
        _ = _ := by
          rw [← sum_mul, sum_range_sub']
          simp [w]
    have he : |w N * f (N + 1) - f 1| ≤ w N * B + B := by
      calc
        _ ≤ |w N * f (N + 1)| + |f 1| := by
          simpa using abs_sub_le (w N * f (N + 1)) (0 : ℝ) (f 1)
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (hw N)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hf _) (hw N)) (hf _)
    linarith only [he, hs]

  have tendsto_logMean_shift_difference_zero (f : ℕ → ℝ) {B : ℝ}
      (hf : ∀ n, |f n| ≤ B) (j : ℕ) :
      Tendsto (fun N => logMean N (fun n => f (n + j)) - logMean N f) atTop (𝓝 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let g (n : ℕ) := f (n + j)
      have h := tendsto_logNorm_difference_zero (2 * B)
        (fun N => logWeightedSum_shift_one_bound g (fun n => hf (n + j)) N)
      simp only [sub_div] at h
      have h' := h.add ih
      rw [zero_add] at h'
      exact h'.congr fun N => by
        change (logMean N (fun n => f (n + 1 + j)) - logMean N g) +
          (logMean N g - logMean N f) = _
        rw [show (fun n : ℕ => f (n + 1 + j)) = (fun n => f (n + (j + 1))) from
          funext fun n => by congr 1; omega]
        ring

  let correlation (a n : ℕ) : ℝ := (liouville n : ℝ) * (liouville (n + a) : ℝ)

  have abs_correlation_le (a n : ℕ) : |correlation a n| ≤ 1 := by
    unfold correlation
    rw [abs_mul]
    exact mul_le_one₀ (abs_liouville_real_le _) (abs_nonneg _) (abs_liouville_real_le _)

  have correlation_dilate {p : ℕ} (hp : 0 < p) (a n : ℕ) :
      correlation (p * a) (p * n) = correlation a n := by
    unfold correlation
    rw [← Nat.mul_add]
    simp only [liouville_apply_mul, Int.cast_mul]
    calc
      _ = (liouville p : ℝ) ^ 2 * ((liouville n : ℝ) * (liouville (n + a) : ℝ)) := by ring
      _ = _ := by simp [liouville_real_sq hp.ne']

  have sum_Icc_divisor (f : ℕ → ℝ) (N : ℕ) {p : ℕ} (hp : 0 < p) :
      (∑ n ∈ Icc 1 N, if p ∣ n then f n else 0) = ∑ k ∈ Icc 1 (N / p), f (p * k) := by
    rw [← sum_filter]
    symm
    refine sum_bij (fun k _ => p * k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' (by omega))
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hkN
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro n hn
      obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
      refine ⟨k, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hp).mpr ?_⟩, rfl⟩
      · by_contra! hk
        have : k = 0 := by omega
        simp [this] at hn1
      · simpa [Nat.mul_comm] using hnN

  have logWeightedSum_div_cutoff_bound (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
      (N : ℕ) {p : ℕ} (hp : 0 < p) :
      |logWeightedSum f (N / p) - logWeightedSum f N| ≤ (p : ℝ) := by
    let K := N / p
    have hK : K ≤ N := Nat.div_le_self _ _
    let w (i : ℕ) := ((i : ℝ) + 1)⁻¹ * f (i + 1)
    have he : logWeightedSum f N = logWeightedSum f K + ∑ i ∈ Ico K N, w i :=
      (sum_range_add_sum_Ico w hK).symm
    change |logWeightedSum f K - logWeightedSum f N| ≤ _
    rw [he, sub_add_cancel_left, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hbound : (N : ℝ) ≤ (p : ℝ) * ((K : ℝ) + 1) := by
      exact_mod_cast (show N ≤ p * (K + 1) from by
        dsimp [K]
        have hrem := Nat.mod_lt N hp
        have hquot := Nat.div_add_mod N p
        rw [Nat.mul_succ]
        omega)
    calc
      _ ≤ ∑ i ∈ Ico K N, ((K : ℝ) + 1)⁻¹ := by
        apply sum_le_sum
        intro i hi
        have hiK : (K : ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
        dsimp [w]
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc
          _ ≤ ((i : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hf _) (by positivity)
          _ ≤ _ := by simpa using inv_anti₀ (by positivity : 0 < (K : ℝ) + 1) (by linarith : (K : ℝ) + 1 ≤ i + 1)
      _ = ((N - K : ℕ) : ℝ) / ((K : ℝ) + 1) := by simp [Nat.card_Ico, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by rw [Nat.cast_sub hK]; linarith)

  have logMean_divisor_correlation (N a : ℕ) {p : ℕ} (hp : 0 < p) :
      logMean N (fun n => if p ∣ n then correlation (p * a) n else 0) =
        (p : ℝ)⁻¹ * logWeightedSum (correlation a) (N / p) / (harmonic N : ℝ) := by
    rw [logMean_eq_sum_Icc N (fun n => if p ∣ n then correlation (p * a) n else 0)]
    congr 1
    simp only [mul_ite, mul_zero, sum_Icc_divisor _ _ hp]
    have he : logWeightedSum (correlation a) (N / p) =
        ∑ n ∈ Icc 1 (N / p), (n : ℝ)⁻¹ * correlation a n := by
      simp only [logWeightedSum, sum_Icc_eq_range_succ, Nat.cast_add, Nat.cast_one]
    rw [he, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [correlation_dilate hp, Nat.cast_mul, mul_inv]
    ring

  have tendsto_logMean_dilation_shift_error (a j : ℕ) {p : ℕ} (hp : 0 < p) :
      Tendsto (fun N => logMean N (fun n => if p ∣ n + j then correlation (p * a) (n + j) else 0) -
        (p : ℝ)⁻¹ * logMean N (correlation a)) atTop (𝓝 0) := by
    let g (n : ℕ) := if p ∣ n then correlation (p * a) n else 0
    have hg (n : ℕ) : |g n| ≤ 1 := by
      dsimp [g]
      split_ifs
      · exact abs_correlation_le _ _
      · simp
    have hshift := tendsto_logMean_shift_difference_zero g hg j
    have hcut := tendsto_logNorm_difference_zero (p : ℝ)
      (fun N => logWeightedSum_div_cutoff_bound (correlation a) (abs_correlation_le a) N hp)
    have hdil := hcut.const_mul ((p : ℝ)⁻¹)
    rw [mul_zero] at hdil
    have h := hshift.add hdil
    rw [add_zero] at h
    refine h.congr fun N => ?_
    change logMean N (fun n => g (n + j)) - logMean N g + (p : ℝ)⁻¹ *
      ((logWeightedSum (correlation a) (N / p) - logWeightedSum (correlation a) N) / (harmonic N : ℝ)) =
        logMean N (fun n => g (n + j)) - (p : ℝ)⁻¹ * logMean N (correlation a)
    have he : logMean N g = _ := logMean_divisor_correlation N a hp
    rw [he, sub_div, mul_sub]
    simp only [logMean]
    ring

  -- Fourier inversion and a bound for averaging circular shifts.

  let wordFourier {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (k : ZMod M) : ℂ :=
    (M : ℂ)⁻¹ * ZMod.dft (fun j => (f j : ℂ)) k

  let cyclicCorrelation {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t : ZMod M) : ℝ :=
    (∑ j : ZMod M, f j * f (j + t)) / (M : ℝ)

  have norm_char {M : ℕ} [NeZero M] (k : ZMod M) : ‖ZMod.stdAddChar k‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]

  have conj_char {M : ℕ} [NeZero M] (k : ZMod M) : conj (ZMod.stdAddChar (-k)) = ZMod.stdAddChar k := by
    simp only [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← map_neg_eq_inv, neg_neg]

  have cyclicCorrelation_fourier {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t : ZMod M) :
      (cyclicCorrelation f t : ℂ) =
        ∑ k : ZMod M, ZMod.stdAddChar (t * k) * ((‖wordFourier f k‖ ^ 2 : ℝ) : ℂ) := by
    let g : ZMod M → ℂ := fun j => (f j : ℂ)
    let F : ZMod M → ℂ := ZMod.dft g
    have hInv (j : ZMod M) : g j = (M : ℂ)⁻¹ *
        ∑ k : ZMod M, ZMod.stdAddChar (j * k) * F k := by
      have h := congr_fun (ZMod.dft.symm_apply_apply g) j
      simpa only [ZMod.invDFT_apply, smul_eq_mul, F, mul_comm] using h.symm
    have hConj (k : ZMod M) : (∑ j : ZMod M, ZMod.stdAddChar (j * k) * g j) = conj (F k) := by
      simp only [F, ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, g, Complex.conj_ofReal, conj_char]
    have heq : (∑ j : ZMod M, g j * g (j + t)) =
        (M : ℂ)⁻¹ * ∑ k : ZMod M, ZMod.stdAddChar (t * k) * (conj (F k) * F k) := by
      calc
        _ = ∑ j : ZMod M, g j * ((M : ℂ)⁻¹ *
            ∑ k : ZMod M, ZMod.stdAddChar ((j + t) * k) * F k) := by
          exact sum_congr rfl fun j _ => congrArg (g j * ·) (hInv (j + t))
        _ = _ := by
          simp_rw [mul_left_comm (g _) ((M : ℂ)⁻¹), ← mul_sum]
          congr 1
          simp_rw [mul_sum]
          rw [sum_comm]
          apply sum_congr rfl
          intro k _
          rw [← hConj, mul_left_comm _ _ (F k)]
          simp only [sum_mul, add_mul, map_add_eq_mul]
          apply sum_congr rfl
          intro j _
          ring
    simp only [cyclicCorrelation, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    change (∑ j : ZMod M, g j * g (j + t)) / (M : ℂ) = _
    rw [heq, div_eq_mul_inv, mul_right_comm ((M : ℂ)⁻¹), mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [Complex.conj_mul', wordFourier, norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast, F]
    ring

  have wordFourier_bound {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : ∀ j, |f j| ≤ 1) (k : ZMod M) :
      ‖wordFourier f k‖ ≤ 1 := by
    have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    have hsum : ‖ZMod.dft (fun j => (f j : ℂ)) k‖ ≤ M := by
      rw [ZMod.dft_apply]
      calc
        _ ≤ ∑ j : ZMod M, ‖ZMod.stdAddChar (-(j * k)) • (f j : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : ZMod M, (1 : ℝ) := by
          exact sum_le_sum fun j _ => by simpa [smul_eq_mul, norm_mul, norm_char, Real.norm_eq_abs] using hf j
        _ = _ := by simp [ZMod.card]
    simp only [wordFourier, norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel₀ hM)

  have wordFourier_energy_le {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : ∀ j, |f j| ≤ 1) :
      (∑ k : ZMod M, ‖wordFourier f k‖ ^ 2) ≤ 1 := by
    have h : cyclicCorrelation f 0 = ∑ k : ZMod M, ‖wordFourier f k‖ ^ 2 := by
      apply Complex.ofReal_injective
      simpa only [zero_mul, map_zero_eq_one, one_mul, ← Complex.ofReal_sum] using
        cyclicCorrelation_fourier f (0 : ZMod M)
    rw [← h]
    unfold cyclicCorrelation
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
    apply (div_le_iff₀ hM).mpr
    rw [one_mul, ← show (∑ _ : ZMod M, (1 : ℝ)) = M by simp [ZMod.card]]
    apply sum_le_sum
    intro j _
    rw [add_zero, ← sq]
    have hsq := (sq_le_sq₀ (abs_nonneg (f j)) zero_le_one).mpr (hf j)
    simpa only [sq_abs, one_pow] using hsq

  let shiftKernel {M : ℕ} [NeZero M] {ι : Type} (P : Finset ι) (w : ι → ℝ) (t : ι → ZMod M) (k : ZMod M) : ℂ :=
    ∑ p ∈ P, (w p : ℂ) * ZMod.stdAddChar (t p * k)

  have shiftKernel_bound {M : ℕ} [NeZero M] {ι : Type} (P : Finset ι) (w : ι → ℝ) (t : ι → ZMod M)
      (hw : ∀ p ∈ P, 0 ≤ w p) (hs : (∑ p ∈ P, w p) = 1) (k : ZMod M) :
      ‖shiftKernel P w t k‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans_eq ?_
    rw [← hs]
    exact sum_congr rfl fun p hp => by simp [Real.norm_eq_abs, abs_of_nonneg (hw p hp)]

  let major {M : ℕ} [NeZero M] {ι : Type} (P : Finset ι) (w : ι → ℝ) (t : ι → ZMod M) (θ : ℝ) : Finset (ZMod M) :=
    univ.filter (fun k => θ < ‖shiftKernel P w t k‖)

  have major_card_bound {M : ℕ} [NeZero M] {ι : Type} (P : Finset ι) (w : ι → ℝ) (t : ι → ZMod M)
      {θ C : ℝ} (hθ : 0 < θ) (hm : (∑ k : ZMod M, ‖shiftKernel P w t k‖ ^ 4) ≤ C) :
      ((major P w t θ).card : ℝ) ≤ C / θ ^ 4 := by
    apply (le_div_iff₀ (pow_pos hθ _)).mpr
    calc
      _ = ∑ _k ∈ major P w t θ, θ ^ 4 := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ major P w t θ, ‖shiftKernel P w t k‖ ^ 4 := by
        apply sum_le_sum
        intro k hk
        have h := (mem_filter.mp hk).2.le
        gcongr
      _ ≤ ∑ k : ZMod M, ‖shiftKernel P w t k‖ ^ 4 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ C := hm

  have cyclic_shift_average_bound {M : ℕ} [NeZero M] {ι : Type} (P : Finset ι) (w : ι → ℝ) (t : ι → ZMod M)
      (hw : ∀ p ∈ P, 0 ≤ w p) (hs : (∑ p ∈ P, w p) = 1) (f : ZMod M → ℝ)
      (hf : ∀ j, |f j| ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) :
      |∑ p ∈ P, w p * cyclicCorrelation f (t p)| ≤
        θ + ∑ k ∈ major P w t θ, ‖wordFourier f k‖ := by
    have he : ((∑ p ∈ P, w p * cyclicCorrelation f (t p) : ℝ) : ℂ) =
        ∑ k : ZMod M, shiftKernel P w t k * ((‖wordFourier f k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, cyclicCorrelation_fourier, shiftKernel]
      simp_rw [mul_sum]
      rw [sum_comm]
      simp only [sum_mul, mul_assoc]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, norm_pow, norm_norm]
    calc
      _ ≤ ∑ k : ZMod M, (θ * ‖wordFourier f k‖ ^ 2 +
          if θ < ‖shiftKernel P w t k‖ then ‖wordFourier f k‖ else 0) := by
        apply sum_le_sum
        intro k _
        by_cases hk : θ < ‖shiftKernel P w t k‖
        · rw [if_pos hk]
          have hF := wordFourier_bound f hf k
          have hK := shiftKernel_bound P w t hw hs k
          have hF' : ‖wordFourier f k‖ ^ 2 ≤ ‖wordFourier f k‖ := by
            nlinarith [mul_nonneg (norm_nonneg (wordFourier f k)) (sub_nonneg.mpr hF)]
          calc
            _ ≤ 1 * ‖wordFourier f k‖ ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
            _ ≤ _ := by have := mul_nonneg hθ (sq_nonneg ‖wordFourier f k‖); linarith
        · rw [if_neg hk, add_zero]
          exact mul_le_mul_of_nonneg_right (le_of_not_gt hk) (sq_nonneg _)
      _ = θ * (∑ k : ZMod M, ‖wordFourier f k‖ ^ 2) + ∑ k ∈ major P w t θ, ‖wordFourier f k‖ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter]
        try rfl
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (wordFourier_energy_le f hf) hθ
        simpa only [mul_one] using add_le_add h (le_refl (∑ k ∈ major P w t θ, ‖wordFourier f k‖))

  -- The finite prime bands, and comparison of the graph and Fourier model.

  let band (q M : ℕ) : Finset ℕ := (Ioc (M / (2 * q)) (M / q)).filter Nat.Prime

  let primeMass (q M : ℕ) : ℝ := ∑ p ∈ band q M, (p : ℝ)⁻¹

  let graph (a q M n : ℕ) : ℝ :=
    ∑ p ∈ band q M, ∑ j ∈ range (M - p * a),
      if p ∣ n + j then correlation (p * a) (n + j) else 0

  let model (a q M n : ℕ) : ℝ :=
    ∑ p ∈ band q M, (p : ℝ)⁻¹ * ∑ j ∈ range (M - p * a), correlation (p * a) (n + j)

  let graphMass (a q M : ℕ) : ℝ :=
    ∑ p ∈ band q M, ((M - p * a : ℕ) : ℝ) * (p : ℝ)⁻¹

  have band_prime {q M p : ℕ} (hp : p ∈ band q M) : p.Prime := (mem_filter.mp hp).2

  have band_mul_le {q M p : ℕ} (hq : 0 < q) (hp : p ∈ band q M) : p * q ≤ M :=
    (Nat.le_div_iff_mul_le hq).mp (mem_Ioc.mp (mem_filter.mp hp).1).2

  have band_shift_le {a q M p : ℕ} (hq : 0 < q) (haq : a ≤ q) (hp : p ∈ band q M) :
      p * a ≤ M := (Nat.mul_le_mul_left p haq).trans (band_mul_le hq hp)

  have primeMass_pos {q M : ℕ} (hq : 0 < q) (hM : 2 * q ≤ M) : 0 < primeMass q M := by
    have hlo : 0 < M / (2 * q) := Nat.div_pos hM (by omega)
    obtain ⟨p, hprime, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul _ hlo.ne'
    have hpq : p * q ≤ M := by
      calc
        _ ≤ (2 * (M / (2 * q))) * q := Nat.mul_le_mul_right _ hp₂
        _ = (M / (2 * q)) * (2 * q) := by ring
        _ ≤ M := Nat.div_mul_le_self _ _
    have hp : p ∈ band q M := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp₁, (Nat.le_div_iff_mul_le hq).mpr hpq⟩, hprime⟩
    have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
    change 0 < ∑ r ∈ band q M, (r : ℝ)⁻¹
    exact (inv_pos.mpr hp₀).trans_le (single_le_sum (f := fun r : ℕ => (r : ℝ)⁻¹)
      (fun r _ => inv_nonneg.mpr (Nat.cast_nonneg r)) hp)

  let word (M : ℕ) (n : ℕ) (j : ZMod M) : ℝ := ArithmeticFunction.liouville (n + j.val)

  let weight (q M p : ℕ) : ℝ := (p : ℝ)⁻¹ / primeMass q M

  let shift (a M p : ℕ) : ZMod M := (p * a : ℕ)

  have weight_nonneg {q M : ℕ} (hR : 0 < primeMass q M) (p : ℕ) :
      0 ≤ weight q M p := by unfold weight; positivity

  have sum_weight_eq_one {q M : ℕ} (hR : 0 < primeMass q M) :
      (∑ p ∈ band q M, weight q M p) = 1 := by
    simp only [weight, ← sum_div]
    change primeMass q M / primeMass q M = 1
    exact div_self hR.ne'

  have word_bound (M n : ℕ) (j : ZMod M) : |word M n j| ≤ 1 :=
    abs_liouville_real_le _

  have cyclic_word_sum {M : ℕ} [NeZero M] (n d : ℕ) :
      (∑ j : ZMod M, word M n j * word M n (j + (d : ZMod M))) =
        ∑ j ∈ range M, word M n (j : ZMod M) * word M n ((j + d : ℕ) : ZMod M) := by
    refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt)
      (fun j _ k _ h => ZMod.val_injective M h) ?_ ?_
    · intro k hk
      exact ⟨(k : ZMod M), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hk)⟩
    · intro j _
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]

  have cyclic_word_boundary {M : ℕ} [NeZero M] {d : ℕ} (hd : d ≤ M) (n : ℕ) :
      |(∑ j : ZMod M, word M n j * word M n (j + (d : ZMod M))) -
        ∑ j ∈ range (M - d), correlation d (n + j)| ≤ (d : ℝ) := by
    let F (j : ℕ) := word M n (j : ZMod M) * word M n ((j + d : ℕ) : ZMod M)
    rw [cyclic_word_sum]
    change |(∑ j ∈ range M, F j) - ∑ j ∈ range (M - d), correlation d (n + j)| ≤ _
    have hgood : (∑ j ∈ range (M - d), correlation d (n + j)) = ∑ j ∈ range (M - d), F j := by
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      have hjd : j + d < M := by omega
      have hjM : j < M := by omega
      simp only [F, word, correlation, ZMod.val_natCast_of_lt hjd, ZMod.val_natCast_of_lt hjM, Nat.add_assoc]
    rw [hgood, ← sum_range_add_sum_Ico F (Nat.sub_le M d), add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Ico (M - d) M, (1 : ℝ) := by
        apply sum_le_sum
        intro j _
        dsimp [F]
        rw [abs_mul]
        exact mul_le_one₀ (word_bound M n _) (abs_nonneg _) (word_bound M n _)
      _ = _ := by simp [Nat.card_Ico, Nat.sub_sub_self hd]

  let cyclicModel (a q M : ℕ) [NeZero M] (n : ℕ) : ℝ :=
    ∑ p ∈ band q M, weight q M p * cyclicCorrelation (word M n) (shift a M p)

  have boundary_model_le {a q M : ℕ} [NeZero M] {η : ℝ} (hη : 0 ≤ η) (hq : 0 < q)
      (haq : a ≤ q) (har : (a : ℝ) ≤ η * (q : ℝ)) (hR : 0 < primeMass q M) (n : ℕ) :
      |((M : ℝ) * primeMass q M) * cyclicModel a q M n - model a q M n| ≤
        η * ((M : ℝ) * primeMass q M) := by
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
    have heq : ((M : ℝ) * primeMass q M) * cyclicModel a q M n =
        ∑ p ∈ band q M, (p : ℝ)⁻¹ * ∑ j : ZMod M,
          word M n j * word M n (j + shift a M p) := by
      unfold cyclicModel
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      simp only [weight, cyclicCorrelation]
      field_simp [hMp.ne', hR.ne']
    rw [heq]
    unfold model
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ band q M, (p : ℝ)⁻¹ * (η * (M : ℝ)) := by
        apply sum_le_sum
        intro p hp
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹)]
        unfold shift
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (cyclic_word_boundary (band_shift_le hq haq hp) n).trans ?_
        have hpq : (p : ℝ) * q ≤ M := by exact_mod_cast band_mul_le hq hp
        rw [Nat.cast_mul]
        calc
          _ ≤ (p : ℝ) * (η * (q : ℝ)) := mul_le_mul_of_nonneg_left har (by positivity)
          _ = η * ((p : ℝ) * q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpq hη
      _ = _ := by rw [← sum_mul]; unfold primeMass; ring

  have model_control (h₂ : H2) (h₃ : H3) (a q : ℕ) (ha : 0 < a) (haq : 2 * a ≤ q)
      (η : ℝ) (hη : 0 < η) (har : (a : ℝ) ≤ η * (q : ℝ)) :
      ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → 0 < primeMass q M ∧
        ∀ᶠ N : ℕ in atTop, |logMean N (model a q M)| ≤ 3 * η * ((M : ℝ) * primeMass q M) := by
    obtain ⟨C, hC, M₃, hmoment⟩ := h₃ a q ha haq
    let K := C / η ^ 4
    have hK : 0 ≤ K := by dsimp [K]; positivity
    let δ := η / (K + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨M₂, hFourier⟩ := h₂ δ hδ
    refine ⟨max (2 * q) (max M₂ M₃), ?_⟩
    intro M hM hM2
    have hM₀ : max M₂ M₃ ≤ M := (le_max_right _ _).trans hM
    have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    let : NeZero M := ⟨by omega⟩
    have hM₄ := hmoment M ((le_max_right _ _).trans hM₀)
    have hR := primeMass_pos (show 0 < q by omega) ((le_max_left _ _).trans hM)
    refine ⟨hR, ?_⟩
    let W := (M : ℝ) * primeMass q M
    have hW : 0 ≤ W := (mul_pos hMp hR).le
    let A := major (band q M) (weight q M) (shift a M) η
    have hA : (A.card : ℝ) ≤ K := major_card_bound _ _ _ hη hM₄
    let B (n : ℕ) := ∑ k ∈ A, ‖wordFourier (word M n) k‖
    have pointwise (n : ℕ) : |model a q M n| ≤ W * (2 * η + B n) := by
      have hb := boundary_model_le hη.le (show 0 < q by omega) (show a ≤ q by omega) har hR n
      have hf : |cyclicModel a q M n| ≤ η + B n :=
        cyclic_shift_average_bound _ _ _ (fun p _ => weight_nonneg hR p) (sum_weight_eq_one hR)
          (word M n) (word_bound M n) hη.le
      calc
        _ ≤ |W * cyclicModel a q M n - model a q M n| + |W * cyclicModel a q M n| := by
          have h := abs_sub_le (model a q M n) (W * cyclicModel a q M n) (0 : ℝ)
          simp only [sub_zero] at h
          rw [abs_sub_comm (model a q M n) (W * cyclicModel a q M n)] at h
          exact h
        _ ≤ η * W + W * (η + B n) := by
          rw [abs_mul, abs_of_nonneg hW]
          exact add_le_add hb (mul_le_mul_of_nonneg_left hf hW)
        _ = _ := by ring
    filter_upwards [hFourier M ((le_max_left _ _).trans hM₀), harmonic_tendsto_atTop.eventually_gt_atTop 0]
      with N hN hHN
    have hB : logMean N B ≤ η := by
      unfold B
      rw [logMean_sum N A (fun k n => ‖wordFourier (word M n) k‖)]
      calc
        _ ≤ ∑ _k ∈ A, δ := sum_le_sum fun k _ => hN k
        _ = (A.card : ℝ) * δ := by simp [nsmul_eq_mul]
        _ ≤ K * δ := mul_le_mul_of_nonneg_right hA hδ.le
        _ ≤ η := by
          dsimp [δ]
          rw [← mul_div_assoc]
          apply (div_le_iff₀ (by positivity : 0 < K + 1)).mpr
          nlinarith only [hη]
    calc
      _ ≤ logMean N (fun n => |model a q M n|) := logMean_abs_le _ _
      _ ≤ logMean N (fun n => W * (2 * η + B n)) := logMean_mono N pointwise
      _ = W * (2 * η + logMean N B) := by
        rw [logMean_const_mul N W (fun n => 2 * η + B n), logMean_add N (fun _ => 2 * η) B,
          logMean_const hHN]
      _ ≤ W * (2 * η + η) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hB) hW
      _ = _ := by change W * (2 * η + η) = 3 * η * W; ring

  have tendsto_graph_error (a q M : ℕ) :
      Tendsto (fun N => logMean N (graph a q M) - graphMass a q M * logMean N (correlation a))
        atTop (𝓝 0) := by
    have inner (p : ℕ) (hp : p ∈ band q M) :
        Tendsto (fun N =>
          logMean N (fun n => ∑ j ∈ range (M - p * a),
            if p ∣ n + j then correlation (p * a) (n + j) else 0) -
          ((M - p * a : ℕ) : ℝ) * (p : ℝ)⁻¹ * logMean N (correlation a)) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (range (M - p * a))
        (fun j _ => tendsto_logMean_dilation_shift_error a j (band_prime hp).pos)
      simp only [sum_const_zero] at h
      refine h.congr fun N => ?_
      rw [sum_sub_distrib, ← logMean_sum N (range (M - p * a))
        (fun j n => if p ∣ n + j then correlation (p * a) (n + j) else 0)]
      simp only [sum_const, card_range, nsmul_eq_mul, mul_assoc]
    have h := tendsto_finsetSum (band q M) inner
    simp only [sum_const_zero] at h
    refine h.congr fun N => ?_
    rw [sum_sub_distrib, ← logMean_sum N (band q M)
      (fun p n => ∑ j ∈ range (M - p * a), if p ∣ n + j then correlation (p * a) (n + j) else 0),
      ← sum_mul]
    try rfl

  have graphMass_lower {a q M : ℕ} (hq : 0 < q) (haq : 2 * a ≤ q) :
      (M : ℝ) * primeMass q M / 2 ≤ graphMass a q M := by
    unfold primeMass graphMass
    rw [mul_sum, sum_div]
    apply sum_le_sum
    intro p hp
    have hpq := band_mul_le hq hp
    have hpa : p * (2 * a) ≤ M := (Nat.mul_le_mul_left p haq).trans hpq
    rw [show p * (2 * a) = 2 * (p * a) by ring] at hpa
    have hpad : p * a ≤ M := by omega
    have hcast : (2 : ℝ) * ((p * a : ℕ) : ℝ) ≤ M := by exact_mod_cast hpa
    calc
      _ = (M : ℝ) / 2 * (p : ℝ)⁻¹ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Nat.cast_sub hpad]
        linarith

  have tendsto_correlation_of_model (h₁ : H1)
      (hm : ∀ a q : ℕ, 0 < a → 2 * a ≤ q → ∀ η : ℝ, 0 < η → (a : ℝ) ≤ η * (q : ℝ) →
        ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → 0 < primeMass q M ∧
          ∀ᶠ N : ℕ in atTop, |logMean N (model a q M)| ≤ 3 * η * ((M : ℝ) * primeMass q M))
      (a : ℕ) (ha : 0 < a) : Tendsto (fun N => logMean N (correlation a)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let η := ε / 16
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨q, hqbig⟩ := exists_nat_gt ((2 : ℝ) * a + (a : ℝ) / η)
    have haq : 2 * a ≤ q := by
      have hau : (0 : ℝ) ≤ (a : ℝ) / η := by positivity
      exact_mod_cast (show (2 : ℝ) * a ≤ q by linarith)
    have hqpos : 0 < q := by omega
    have har : (a : ℝ) ≤ η * (q : ℝ) := by
      have ht : (a : ℝ) / η ≤ q := by
        linarith [show 0 ≤ (2 : ℝ) * (a : ℝ) by positivity]
      simpa [mul_comm] using (div_le_iff₀ hη).mp ht
    obtain ⟨L, hL⟩ := hm a q ha haq η hη har
    let M₀ := max L 2
    obtain ⟨M₁, _, hchosen⟩ := h₁ a q ha haq η hη M₀ (le_max_right _ _)
    have hall : ∀ᶠ N : ℕ in atTop, ∀ M ∈ Icc M₀ M₁,
        |logMean N (model a q M)| ≤ 3 * η * ((M : ℝ) * primeMass q M) ∧
        |logMean N (graph a q M) - graphMass a q M * logMean N (correlation a)| <
          η * ((M : ℝ) * primeMass q M) := by
      apply (eventually_all_finset _).2
      intro M hM
      have hLM : L ≤ M := (le_max_left _ _).trans (mem_Icc.mp hM).1
      have hM2 : 2 ≤ M := (le_max_right _ _).trans (mem_Icc.mp hM).1
      obtain ⟨hmass, hmodel⟩ := hL M hLM hM2
      refine hmodel.and ?_
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      exact (tendsto_graph_error a q M).abs.eventually (p := fun r => r < η * ((M : ℝ) * primeMass q M))
        (gt_mem_nhds (by simpa only [abs_zero] using mul_pos hη (mul_pos hMpos hmass)))
    filter_upwards [hchosen, hall] with N hchoice hbounds
    obtain ⟨M, hM, herr⟩ := hchoice
    obtain ⟨hmodel, hgraph⟩ := hbounds M hM
    change |logMean N (fun n => graph a q M n - model a q M n)| ≤
      η * ((M : ℝ) * primeMass q M) at herr
    rw [logMean_sub N (graph a q M) (model a q M)] at herr
    have hM2 : 2 ≤ M := (le_max_right _ _).trans (mem_Icc.mp hM).1
    have hmass := (hL M ((le_max_left _ _).trans (mem_Icc.mp hM).1) hM2).1
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    let W := (M : ℝ) * primeMass q M
    have hW : 0 < W := mul_pos hMpos hmass
    have hlow : W / 2 ≤ graphMass a q M := graphMass_lower hqpos haq
    have hgpos : 0 ≤ graphMass a q M := by linarith
    let c := logMean N (correlation a)
    have hc₁ : |graphMass a q M * c| ≤
        |logMean N (graph a q M) - graphMass a q M * c| +
          |logMean N (graph a q M) - logMean N (model a q M)| +
            |logMean N (model a q M)| := by
      calc
        _ ≤ |logMean N (graph a q M) - graphMass a q M * c| + |logMean N (graph a q M)| := by
          have h := abs_sub_le (graphMass a q M * c) (logMean N (graph a q M)) (0 : ℝ)
          simp only [sub_zero] at h
          rw [abs_sub_comm (graphMass a q M * c) (logMean N (graph a q M))] at h
          exact h
        _ ≤ _ := by
          have ht : |logMean N (graph a q M)| ≤
              |logMean N (graph a q M) - logMean N (model a q M)| + |logMean N (model a q M)| := by
            simpa only [sub_zero] using abs_sub_le (logMean N (graph a q M)) (logMean N (model a q M)) 0
          rw [add_assoc]
          exact add_le_add le_rfl ht
    rw [abs_mul, abs_of_nonneg hgpos] at hc₁
    have hc₂ : (W / 2) * |c| ≤ 5 * η * W := by
      apply (mul_le_mul_of_nonneg_right hlow (abs_nonneg _)).trans
      apply hc₁.trans
      have hb₁ : |logMean N (graph a q M) - graphMass a q M * c| ≤ η * W := hgraph.le
      have hb₂ : |logMean N (graph a q M) - logMean N (model a q M)| ≤ η * W := herr
      have hb₃ : |logMean N (model a q M)| ≤ 3 * η * W := hmodel
      exact (add_le_add (add_le_add hb₁ hb₂) hb₃).trans_eq (by ring)
    have hc₃ : |c| ≤ 10 * η := by
      apply (mul_le_mul_iff_right₀ hW).mp
      nlinarith only [hc₂]
    rw [Real.dist_eq, sub_zero]
    change |c| < ε
    dsimp [η] at hc₃
    linarith only [hc₃, hε]

  have target_of_logMean
      (h : ∀ a : ℕ, 0 < a → Tendsto (fun N => logMean N (correlation a)) atTop (𝓝 0)) :
      type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
    intro a ha
    have hp := (h a ha).mul harmonic_div_log_tendsto_one
    rw [zero_mul] at hp
    apply hp.congr'
    filter_upwards [harmonic_tendsto_atTop.eventually_ne_atTop 0] with N hN
    rw [logMean_eq_sum_Icc N (correlation a), div_mul_div_cancel₀ hN]
    simp only [correlation, div_eq_inv_mul]

  exact target_of_logMean (tendsto_correlation_of_model h₁ (model_control h₂ h₃))

end

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3
