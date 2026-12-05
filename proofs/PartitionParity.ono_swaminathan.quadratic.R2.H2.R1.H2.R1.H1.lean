import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1

/-!
The odd-prime modular equation of Nicolas and Serre, Theorem 3.1 and its proof
(arXiv:1204.1036, doi:10.1016/j.crma.2012.03.013).

We first construct a weight-twelve level-one form from Jacobi theta functions so that its
reduction is the odd-square series. The symmetric functions of its p + 1 transforms are
again level-one forms. Their q-expansions can be reduced by a coefficientwise additive
projection from the algebraic integers to the field of order two. A Sturm bound shows that
these projected series are polynomials in the odd-square series.
-/

open scoped UpperHalfPlane ModularForm MatrixGroups Manifold Topology
open Function Periodic UpperHalfPlane Complex Filter
open MatrixGroups
open PowerSeries (coeff)
noncomputable section

namespace OddSquareEquation

/- Absolute convergence allows multiplication of the analytic series by formal convolution. -/
private def SeriesAt (x : ℂ) (F : PowerSeries ℂ) (v : ℂ) : Prop :=
  Summable (fun n : ℕ => ‖coeff n F * x ^ n‖) ∧
    HasSum (fun n : ℕ => coeff n F * x ^ n) v

private theorem seriesAt_const (x c : ℂ) : SeriesAt x (PowerSeries.C c) c := by
  unfold SeriesAt
  have e (n : ℕ) : coeff n (PowerSeries.C c) * x ^ n = if n = 0 then c else 0 := by
    by_cases h : n = 0 <;> simp [PowerSeries.coeff_C, h]
  have en (n : ℕ) : ‖coeff n (PowerSeries.C c) * x ^ n‖ = if n = 0 then ‖c‖ else 0 := by
    rw [e]
    split <;> simp
  exact ⟨by simpa only [en] using (hasSum_ite_eq 0 ‖c‖).summable,
    by simpa only [e] using hasSum_ite_eq 0 c⟩

private theorem SeriesAt.add {x f g a b} (hf : SeriesAt x f a) (hg : SeriesAt x g b) :
    SeriesAt x (f + g) (a + b) := by
  unfold SeriesAt
  simp only [map_add, add_mul]
  exact ⟨(hf.1.add hg.1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _),
    hf.2.add hg.2⟩

private theorem SeriesAt.mul {x f g a b} (hf : SeriesAt x f a) (hg : SeriesAt x g b) :
    SeriesAt x (f * g) (a * b) := by
  let u : ℕ → ℂ := fun n => coeff n f * x ^ n
  let v : ℕ → ℂ := fun n => coeff n g * x ^ n
  have hu : Summable (fun n => ‖u n‖) := hf.1
  have hv : Summable (fun n => ‖v n‖) := hg.1
  have hua : (∑' n, u n) = a := hf.2.tsum_eq
  have hvb : (∑' n, v n) = b := hg.2.tsum_eq
  have he : (fun n => coeff n (f * g) * x ^ n) =
      fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, u ij.1 * v ij.2 := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij h => ?_
    have hh : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    rw [← hh, pow_add]
    dsimp [u, v]
    ring
  unfold SeriesAt
  simp only [congrFun he]
  refine ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm (f := u) (g := v) hu hv, ?_⟩
  have hC := hasSum_sum_range_mul_of_summable_norm (f := u) (g := v) hu hv
  rw [hua, hvb] at hC
  have hd (n : ℕ) := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => u i * v j) n
  simpa only [hd] using hC

private theorem SeriesAt.neg {x f a} (hf : SeriesAt x f a) : SeriesAt x (-f) (-a) := by
  unfold SeriesAt
  simp only [map_neg, neg_mul, norm_neg]
  exact ⟨hf.1, hf.2.neg⟩

private theorem SeriesAt.sub {x f g a b} (hf : SeriesAt x f a) (hg : SeriesAt x g b) :
    SeriesAt x (f - g) (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem SeriesAt.pow {x f a} (hf : SeriesAt x f a) (n : ℕ) : SeriesAt x (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using seriesAt_const x 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem SeriesAt.expand {x f a} {k : ℕ} (hk : k ≠ 0)
    (hf : SeriesAt (x ^ k) f a) : SeriesAt x (f.expand k hk) a := by
  have hi : Function.Injective (fun n : ℕ => k * n) := fun m n h => by
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  have eq (n : ℕ) : coeff (k * n) (f.expand k hk) * x ^ (k * n) = coeff n f * (x ^ k) ^ n := by
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  have hz (n : ℕ) (hn : n ∉ Set.range (fun m => k * m)) :
      coeff n (f.expand k hk) * x ^ n = 0 := by
    have hd : ¬ k ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
    simp [PowerSeries.coeff_expand, hd]
  constructor
  · have hn := (hi.hasSum_iff (f := fun n => ‖coeff n (f.expand k hk) * x ^ n‖)
        (a := ∑' n : ℕ, ‖coeff n f * (x ^ k) ^ n‖)
        (fun n hn => by simp [hz n hn])).mp
    exact (hn (by simpa only [Function.comp_def, eq] using hf.1.hasSum)).summable
  · exact (hi.hasSum_iff hz).mp (by simpa only [Function.comp_def, eq] using hf.2)

private theorem SeriesAt.rescale {x f a} (c : ℂ) (hf : SeriesAt (c * x) f a) :
    SeriesAt x (PowerSeries.rescale c f) a := by
  have eq (n : ℕ) : coeff n (PowerSeries.rescale c f) * x ^ n = coeff n f * (c * x) ^ n := by
    rw [PowerSeries.coeff_rescale, mul_pow]
    ring
  simpa only [SeriesAt, eq] using hf

private theorem qParam_pow_nat (h : ℝ) (k : ℕ) (hk : k ≠ 0) (z : ℂ) :
    qParam h z ^ k = qParam (h / k) z := by
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  by_cases hz : h = 0
  · simp [hz]
  field_simp

private theorem sp_mem (k : ℕ) : (k : ℝ) ∈ (𝒮ℒ).strictPeriods := by
  simpa [nsmul_eq_mul] using (𝒮ℒ).strictPeriods.nsmul_mem one_mem_strictPeriods_SL k

private def levelOneFromST {k : ℤ} (f : ℍ → ℂ)
    (hS : f ∣[k] ModularGroup.S = f) (hT : f ∣[k] ModularGroup.T = f)
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact SlashInvariantForm.slash_action_generators_SL2Z hS hT γ
  holo' := hhol
  bdd_at_cusps' := fun hc => (OnePoint.isBoundedAt_iff_forall_SL2Z hc).2 (fun γ _ => by
    rw [SlashInvariantForm.slash_action_generators_SL2Z hS hT γ]
    exact hbdd)

private theorem seriesAt_qExpansion {k : ℤ} (f : ModularForm 𝒮ℒ k) {h : ℝ} (hh : 0 < h)
    (hp : h ∈ (𝒮ℒ).strictPeriods) (τ : ℍ) :
    SeriesAt (qParam h τ) (qExpansion h f) (f τ) := by
  refine ⟨?_, ModularForm.hasSum_qExpansion f hh hp τ⟩
  have hs := UpperHalfPlane.hasSum_qExpansion_of_norm_lt hh
    (SlashInvariantFormClass.periodic_comp_ofComplex f hp)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)
    (q := (‖qParam h τ‖ : ℂ))
    (by simpa using Periodic.norm_qParam_lt_one hh τ.im_pos)
  simpa only [smul_eq_mul, Complex.norm_real, norm_norm, norm_mul, norm_pow] using hs.summable.norm

set_option maxHeartbeats 600000 in
private theorem qExpansion_expand {k : ℤ} (f : ModularForm 𝒮ℒ k) (n : ℕ) (hn : n ≠ 0) :
    qExpansion n f = (qExpansion 1 f).expand n hn := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  ext m
  symm
  refine ModularFormClass.qExpansion_coeff_unique hn' (sp_mem n) (f := f)
    (c := fun m => coeff m ((qExpansion 1 f).expand n hn)) (fun τ => ?_) m
  have hq : qParam n τ ^ n = qParam 1 τ := by rw [qParam_pow_nat _ n hn, div_self hn'.ne']
  have hs := (seriesAt_qExpansion f one_pos one_mem_strictPeriods_SL τ)
  rw [← hq] at hs
  simpa only [smul_eq_mul] using (hs.expand hn).2

/- The theta functions in the local parameter of width eight. -/
private def squares (k : ℕ) : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk fun n => if ∃ m, k * m ^ 2 = n then 1 else 0

private theorem squares_at {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    SeriesAt x ((squares k).map (Int.castRingHom ℂ)) (∑' m : ℕ, x ^ (k * m ^ 2)) := by
  classical
  have he (n : ℕ) : coeff n ((squares k).map (Int.castRingHom ℂ)) * x ^ n =
      if ∃ m, k * m ^ 2 = n then x ^ n else 0 := by
    by_cases hn : ∃ m, k * m ^ 2 = n <;> simp [squares, hn]
  have hsum : Summable (fun n : ℕ => ‖coeff n ((squares k).map (Int.castRingHom ℂ)) * x ^ n‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) hx).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [he]
    split <;> simp [pow_nonneg (norm_nonneg x)]
  refine ⟨hsum, ?_⟩
  have hi : Function.Injective (fun m : ℕ => k * m ^ 2) := by
    intro a b hab
    have h := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) hab
    exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) h
  have hz : ∀ n ∉ Set.range (fun m => k * m ^ 2),
      coeff n ((squares k).map (Int.castRingHom ℂ)) * x ^ n = 0 := by
    intro n hn
    rw [he, if_neg (show ¬ ∃ m, k * m ^ 2 = n from hn)]
  have q (m : ℕ) : coeff (k * m ^ 2) ((squares k).map (Int.castRingHom ℂ)) * x ^ (k * m ^ 2) =
      x ^ (k * m ^ 2) := by rw [he, if_pos ⟨m, rfl⟩]
  have hs := (hi.hasSum_iff hz).mpr hsum.of_norm.hasSum
  rw [show (fun n => coeff n ((squares k).map (Int.castRingHom ℂ)) * x ^ n) ∘
      (fun m => k * m ^ 2) = (fun m => x ^ (k * m ^ 2)) from funext q] at hs
  exact (hi.hasSum_iff hz).mp (by simpa only [Function.comp_def, q] using hs.summable.hasSum)

private theorem cast_int_two : (Int.castRingHom ℂ) 2 = 2 := by norm_num

private def thetaSq (k : ℕ) : PowerSeries ℤ := PowerSeries.C 2 * squares k - 1
private def thetaOdd : PowerSeries ℤ := squares 1 - squares 4
private def thetaSign : PowerSeries ℤ := PowerSeries.C 2 * thetaSq 16 - thetaSq 4

private theorem thetaSq_at {x z : ℂ} (hx : ‖x‖ < 1) (hz : 0 < z.im)
    {k : ℕ} (hk : k ≠ 0) (hq : x ^ k = exp (Real.pi * Complex.I * z)) :
    SeriesAt x ((thetaSq k).map (Int.castRingHom ℂ)) (jacobiTheta z) := by
  have h := squares_at hx k hk
  have hs : (∑' n : ℕ, x ^ (k * n ^ 2)) = (jacobiTheta z + 1) / 2 := by
    simp_rw [pow_mul x k, hq, ← Complex.exp_nat_mul]
    have he (n : ℕ) : (↑(n ^ 2) : ℂ) * (↑Real.pi * Complex.I * z) =
        ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * z := by push_cast; ring
    simp_rw [he]
    apply HasSum.tsum_eq
    rw [← hasSum_nat_add_iff' 1]
    convert! hasSum_nat_jacobiTheta hz using 1
    · ext n
      push_cast
      rfl
    · simp; ring
  have ht := ((seriesAt_const x 2).mul h).sub (seriesAt_const x 1)
  rw [hs, show (2 : ℂ) * ((jacobiTheta z + 1) / 2) - 1 = jacobiTheta z by ring] at ht
  simpa only [thetaSq, map_sub, map_mul, map_one, PowerSeries.map_C, cast_int_two] using ht

private def thetaB (z : ℂ) := (jacobiTheta (z / 4) - jacobiTheta z) / 2
private def thetaC (z : ℂ) := 2 * jacobiTheta (4 * z) - jacobiTheta z
private def thetaD (z : ℂ) := (jacobiTheta z * thetaB z * thetaC z) ^ (8 : ℕ)
private def thetaD8 : PowerSeries ℤ := (thetaSq 4 * thetaOdd * thetaSign) ^ 8

private theorem theta_width8 (τ : ℍ) :
    SeriesAt (qParam 8 τ) ((thetaSq 4).map (Int.castRingHom ℂ)) (jacobiTheta τ) ∧
    SeriesAt (qParam 8 τ) (thetaOdd.map (Int.castRingHom ℂ)) (thetaB τ) ∧
    SeriesAt (qParam 8 τ) (thetaSign.map (Int.castRingHom ℂ)) (thetaC τ) := by
  let x := qParam 8 τ
  have hx : ‖x‖ < 1 := Periodic.norm_qParam_lt_one (by norm_num) τ.im_pos
  have hq (k : ℕ) : x ^ k = exp (Real.pi * Complex.I * ((k : ℂ) * τ / 4)) := by
    rw [show x = qParam 8 τ from rfl, qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ha := thetaSq_at hx τ.im_pos (k := 4) (by decide)
    (by rw [hq]; congr 1; ring)
  have hb := thetaSq_at hx (z := (τ : ℂ) / 4) (by simpa using div_pos τ.im_pos (by norm_num : (0 : ℝ) < 4))
    (k := 1) (by decide) (by rw [hq]; simp)
  have hc := thetaSq_at hx (z := 4 * (τ : ℂ)) (by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) τ.im_pos)
    (k := 16) (by decide) (by rw [hq]; congr 1; norm_num; ring)
  refine ⟨ha, ?_, ?_⟩
  · have h := (seriesAt_const x (1 / 2)).mul (hb.sub ha)
    rw [show 1 / 2 * (jacobiTheta ((τ : ℂ) / 4) - jacobiTheta τ) = thetaB τ by unfold thetaB; ring] at h
    convert h using 1
    simp only [thetaSq, thetaOdd, map_sub, map_mul, map_one, PowerSeries.map_C,
      cast_int_two]
    rw [sub_sub_sub_cancel_right, ← mul_sub, ← mul_assoc, ← map_mul]
    norm_num
  · simpa only [thetaSign, thetaC, map_sub, map_mul, PowerSeries.map_C, cast_int_two] using ((seriesAt_const x 2).mul hc).sub ha

private theorem thetaD_at (τ : ℍ) :
    SeriesAt (qParam 8 τ) (thetaD8.map (Int.castRingHom ℂ)) (thetaD τ) := by
  obtain ⟨ha, hb, hc⟩ := theta_width8 τ
  simpa only [thetaD8, thetaD, map_pow, map_mul] using ((ha.mul hb).mul hc).pow 8

private def oddSquares (R : Type*) [Zero R] [One R] : PowerSeries R := by
  classical
  exact PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0

private theorem even_scaled_square (k n : ℕ) : (∃ m : ℕ, (4 * k) * m ^ 2 = n) ↔
    (∃ m : ℕ, k * m ^ 2 = n ∧ Even m) := by
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m + m, by ring, ⟨m, rfl⟩⟩
  · rintro ⟨_, rfl, t, rfl⟩
    exact ⟨t, by ring⟩

private theorem thetaOdd_eq : thetaOdd = oddSquares ℤ := by
  classical
  ext n
  have h4 : (∃ a : ℕ, 4 * a ^ 2 = n) ↔ ∃ a : ℕ, a ^ 2 = n ∧ Even a := by
    simpa only [mul_one, one_mul] using even_scaled_square 1 n
  simp only [thetaOdd, map_sub, squares, PowerSeries.coeff_mk, oddSquares, one_mul, h4]
  by_cases hs : IsSquare n
  · obtain ⟨m, rfl⟩ := hs
    have ha : ∃ a : ℕ, a ^ 2 = m * m := ⟨m, by ring⟩
    have he : (∃ a : ℕ, a ^ 2 = m * m ∧ Even a) ↔ Even m := by
      constructor
      · rintro ⟨a, ha, he⟩
        have ham : a = m := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
          (by simpa [pow_two] using ha)
        simpa [ham] using he
      · intro h
        exact ⟨m, by ring, h⟩
    have hp : IsSquare (m * m) := ⟨m, rfl⟩
    rw [if_pos ha, he]
    rcases Nat.even_or_odd m with ho | ho
    · simp [ho, hp, (Nat.not_odd_iff_even.mpr (ho.mul_right m))]
    · simp [Nat.not_even_iff_odd.mpr ho, ho.mul ho, hp]
  · have ha : ¬ ∃ a : ℕ, a ^ 2 = n := by
      rintro ⟨a, rfl⟩
      exact hs ⟨a, by ring⟩
    have hb : ¬ ∃ a : ℕ, a ^ 2 = n ∧ Even a := by
      rintro ⟨a, h, _⟩
      exact ha ⟨a, h⟩
    simp [hs, ha, hb]

private def zeta (n : ℕ) := exp (2 * (Real.pi : ℂ) * Complex.I / n)

private theorem zeta_pow (n : ℕ) (hn : n ≠ 0) : zeta n ^ n = 1 :=
  (Complex.isPrimitiveRoot_exp n hn).pow_eq_one

private theorem zeta8_four : zeta 8 ^ (4 : ℕ) = -1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  rw [show ((4 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (8 : ℕ)) =
    (Real.pi : ℂ) * Complex.I by norm_num; ring]
  exact Complex.exp_pi_mul_I

private theorem sq_odd_mod8 {n : ℕ} (h : Odd n) : n ^ 2 % 8 = 1 := by
  have hr : n % 8 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    exact Nat.odd_iff.mp h
  rw [Nat.pow_mod]
  have hl := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases (n % 8) <;> norm_num at *

private theorem odd_rescale :
    PowerSeries.rescale (zeta 8) (thetaOdd.map (Int.castRingHom ℂ)) =
      PowerSeries.C (zeta 8) * (thetaOdd.map (Int.castRingHom ℂ)) := by
  classical
  ext n
  rw [thetaOdd_eq, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, oddSquares, PowerSeries.coeff_mk]
  split_ifs with h
  · obtain ⟨a, rfl⟩ := h.2
    rw [← pow_two] at h ⊢
    have ha := (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp h.1
    rw [pow_eq_pow_mod (a ^ 2) (zeta_pow 8 (by decide)), sq_odd_mod8 ha, pow_one]
  · simp

open scoped Classical in
private theorem thetaSq_coeff (k n : ℕ) :
    coeff n ((thetaSq k).map (Int.castRingHom ℂ)) =
      2 * (if ∃ m : ℕ, k * m ^ 2 = n then 1 else 0) - (if n = 0 then 1 else 0) := by
  classical
  simp only [thetaSq, map_sub, map_mul, map_one, PowerSeries.map_C, cast_int_two,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_map, squares,
    PowerSeries.coeff_mk]
  split_ifs <;> simp_all

private theorem thetaSq_rescale :
    PowerSeries.rescale (zeta 8) ((thetaSq 4).map (Int.castRingHom ℂ)) =
      thetaSign.map (Int.castRingHom ℂ) := by
  classical
  ext n
  have hf : coeff n (thetaSign.map (Int.castRingHom ℂ)) =
    2 * coeff n ((thetaSq 16).map (Int.castRingHom ℂ)) -
        coeff n ((thetaSq 4).map (Int.castRingHom ℂ)) := by
    simp only [thetaSign, map_sub, map_mul, PowerSeries.map_C, cast_int_two, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_rescale, hf, thetaSq_coeff, thetaSq_coeff]
  have h16 : (∃ m : ℕ, 16 * m ^ 2 = n) ↔ ∃ m : ℕ, 4 * m ^ 2 = n ∧ Even m :=
    even_scaled_square 4 n
  have h16imp : (∃ m : ℕ, 16 * m ^ 2 = n) → ∃ m : ℕ, 4 * m ^ 2 = n :=
    fun h => let ⟨m, hm, _⟩ := h16.mp h; ⟨m, hm⟩
  by_cases hz : n = 0
  · subst n
    norm_num
  · by_cases ha : ∃ m : ℕ, 4 * m ^ 2 = n
    · obtain ⟨m, hm⟩ := ha
      simp only [if_pos (show ∃ m : ℕ, 4 * m ^ 2 = n from ⟨m, hm⟩), if_neg hz]
      subst n
      rw [pow_mul, zeta8_four]
      rcases Nat.even_or_odd m with he | ho
      · have hp : (-1 : ℂ) ^ (m ^ 2) = 1 := (he.pow_of_ne_zero (by decide)).neg_one_pow
        rw [hp, if_pos ((even_scaled_square 4 _).mpr ⟨m, rfl, he⟩)]
        norm_num
      · have hn : ¬ ∃ a : ℕ, 16 * a ^ 2 = 4 * m ^ 2 := by
          intro hn
          have ⟨a, ha, hEven⟩ := (even_scaled_square 4 _).mp hn
          have ham : a = m := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
            (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ha)
          exact Nat.not_even_iff_odd.mpr ho (ham ▸ hEven)
        rw [ho.pow.neg_one_pow, if_neg hn]
        norm_num
    · simp [ha, hz, mt h16imp ha]

private theorem qParam_T_eight (τ : ℍ) :
    qParam 8 (ModularGroup.T • τ : ℍ) = zeta 8 * qParam 8 τ := by
  rw [UpperHalfPlane.modular_T_smul, coe_vadd, qParam, qParam, zeta, ← Complex.exp_add]
  congr 1
  norm_num
  ring

private theorem theta_T (τ : ℍ) : jacobiTheta (ModularGroup.T • τ : ℍ) = thetaC τ := by
  have ha := (theta_width8 (ModularGroup.T • τ)).1
  rw [qParam_T_eight] at ha
  have ht := ha.rescale (zeta 8)
  rw [thetaSq_rescale] at ht
  exact ht.2.unique (theta_width8 τ).2.2.2

private theorem thetaD_T (τ : ℍ) : thetaD (ModularGroup.T • τ : ℍ) = thetaD τ := by
  let τ' := ModularGroup.T • τ
  have hb := (theta_width8 τ).2.1
  have hb' := (theta_width8 τ').2.1
  rw [show qParam 8 τ' = zeta 8 * qParam 8 τ from qParam_T_eight τ] at hb'
  have ha1 := theta_T τ
  have h2 := hb'.rescale (zeta 8)
  rw [odd_rescale] at h2
  have hb1 := h2.2.unique ((seriesAt_const (qParam 8 τ) (zeta 8)).mul hb).2
  have hc1 : thetaC τ' = jacobiTheta τ := by
    rw [← theta_T τ', show (ModularGroup.T • τ' : ℍ) = (ModularGroup.T ^ 2) • τ by
      rw [pow_two, mul_smul], jacobiTheta_T_sq_smul]
  change thetaD τ' = thetaD τ
  unfold thetaD
  rw [ha1, hb1, hc1, show thetaC (τ : ℂ) * (zeta 8 * thetaB τ) * jacobiTheta τ =
    zeta 8 * (jacobiTheta τ * thetaB τ * thetaC τ) by ring,
    mul_pow, zeta_pow 8 (by decide), one_mul]

private def kappa (z : ℂ) := (-Complex.I * z) ^ (1 / 2 : ℂ)

private theorem kappa_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    kappa (r * z) = (Real.sqrt r : ℂ) * kappa z := by
  have hz' : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  unfold kappa
  rw [show -Complex.I * (r * z) = (r : ℂ) * (-Complex.I * z) by ring,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz'),
    Complex.log_ofReal_mul hr hz', add_mul, Complex.exp_add,
    Complex.ofReal_log hr.le, ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.cpow_def_of_ne_zero hz']
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]
  push_cast
  rfl

private theorem kappa_pow (z : ℂ) : kappa z ^ (24 : ℕ) = z ^ (12 : ℕ) := by
  rw [kappa, ← Complex.cpow_mul_nat]
  rw [show (1 / 2 : ℂ) * (24 : ℕ) = (12 : ℕ) by norm_num,
    Complex.cpow_natCast, mul_pow]
  have hI : (-Complex.I) ^ (4 : ℕ) = 1 := by
    rw [(by decide : Even (4 : ℕ)).neg_pow, Complex.I_pow_four]
  rw [show (-Complex.I) ^ (12 : ℕ) = 1 by
    rw [show (12 : ℕ) = 4 * 3 by decide, pow_mul, hI, one_pow], one_mul]

private theorem theta_invert (z : ℍ) :
    jacobiTheta (-1 / (z : ℂ)) = kappa z * jacobiTheta z := by
  have h := jacobiTheta_S_smul z
  rw [UpperHalfPlane.modular_S_smul] at h
  simpa only [kappa, neg_div, one_div, inv_neg] using h

private theorem thetaD_S (τ : ℍ) :
    thetaD (ModularGroup.S • τ : ℍ) = (τ : ℂ) ^ (12 : ℕ) * thetaD τ := by
  let z : ℂ := τ
  have hz : z ≠ 0 := UpperHalfPlane.ne_zero τ
  have hzpos : 0 < z.im := τ.im_pos
  let z₁ : ℍ := ⟨4 * z, by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hzpos⟩
  let z₂ : ℍ := ⟨z / 4, by simpa using div_pos hzpos (by norm_num : (0 : ℝ) < 4)⟩
  have h₁ : kappa (4 * z) = 2 * kappa z := by
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [hs, ofReal_ofNat] using kappa_mul (by norm_num : (0 : ℝ) < 4) hz
  have h₂ : kappa (z / 4) = kappa z / 2 := by
    have hs : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h := kappa_mul (by norm_num : (0 : ℝ) < (1 / 4)) hz
    rw [hs, show (↑(1 / 4 : ℝ) : ℂ) * z = z / 4 by push_cast; ring,
      show (↑(1 / 2 : ℝ) : ℂ) * kappa z = kappa z / 2 by push_cast; ring] at h
    exact h
  have hb : thetaB (-1 / z) = kappa z * thetaC z / 2 := by
    have h := theta_invert z₁
    change jacobiTheta (-1 / (4 * z)) = kappa (4 * z) * jacobiTheta (4 * z) at h
    rw [thetaB, show (-1 / z) / 4 = -1 / (4 * z) by ring, h, h₁, theta_invert τ, thetaC]
    ring
  have hc : thetaC (-1 / z) = 2 * kappa z * thetaB z := by
    have h := theta_invert z₂
    change jacobiTheta (-1 / (z / 4)) = kappa (z / 4) * jacobiTheta (z / 4) at h
    rw [thetaC, show 4 * (-1 / z) = -1 / (z / 4) by
      field_simp, h, h₂, theta_invert τ, thetaB]
    ring
  rw [show ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / z by
      rw [UpperHalfPlane.modular_S_smul]; simp [z, neg_div, one_div],
    thetaD, theta_invert τ, hb, hc, thetaD]
  rw [show kappa z * jacobiTheta z * (kappa z * thetaC z / 2) *
    (2 * kappa z * thetaB z) = kappa z ^ (3 : ℕ) *
        (jacobiTheta z * thetaB z * thetaC z) by ring,
    mul_pow, ← pow_mul, show 3 * 8 = 24 by decide, kappa_pow]

private theorem holo_from_complex (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z) : MDiff (fun τ : ℍ => f τ) := by
  intro τ
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have h : ∀ᶠ w in 𝓝 (τ : ℂ), 0 < w.im :=
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have heq : (fun w : ℂ => f (ofComplex w)) =ᶠ[𝓝 (τ : ℂ)] f :=
    h.mono fun w hw => by
      change f (ofComplex w) = f w
      rw [ofComplex_apply_of_im_pos hw]
  exact (hf τ τ.im_pos).congr_of_eventuallyEq heq

private theorem thetaD_diff (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ thetaD z := by
  have ha := differentiableAt_jacobiTheta hz
  have hb := (differentiableAt_jacobiTheta (τ := z / 4)
    (by simpa using div_pos hz (by norm_num : (0 : ℝ) < 4))).comp z
      (differentiableAt_id.div_const (4 : ℂ))
  have hc := (differentiableAt_jacobiTheta (τ := 4 * z)
    (by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hz)).comp z
      (differentiableAt_id.const_mul (4 : ℂ))
  exact ((ha.mul ((hb.sub ha).div_const 2)).mul ((hc.const_mul 2).sub ha)).pow 8

private theorem thetaD_holo : MDiff (fun τ : ℍ => thetaD τ) :=
  holo_from_complex thetaD thetaD_diff

private def levelOneFromTransformation {k : ℕ} (f : ℍ → ℂ)
    (hS : ∀ τ : ℍ, f (ModularGroup.S • τ) = (τ : ℂ) ^ k * f τ)
    (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ)
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) : ModularForm 𝒮ℒ (k : ℤ) := by
  refine levelOneFromST f ?_ ?_ hhol hbdd
  · funext τ
    rw [ModularForm.SL_slash_apply, hS, ModularGroup.denom_S, zpow_neg, zpow_natCast,
      mul_comm ((τ : ℂ) ^ k), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ τ.ne_zero), mul_one]
  · funext τ
    rw [ModularForm.SL_slash_apply, hT]
    have ht : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
      rw [ModularGroup.denom_apply]
      change (((0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((1 : ℤ) : ℝ) : ℂ) = 1
      norm_num
    rw [ht, one_zpow, mul_one]

private def thetaMF : ModularForm 𝒮ℒ 12 :=
  levelOneFromTransformation (fun τ => thetaD τ) thetaD_S thetaD_T thetaD_holo
    (UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion (by norm_num : (0 : ℝ) < 8)
      (fun τ => by simpa only [smul_eq_mul] using (thetaD_at τ).2))

private theorem expand_inj {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (PowerSeries.expand k hk (R := R)) := by
  intro f g h
  ext n
  simpa only [PowerSeries.coeff_expand_mul] using congrArg (coeff (k * n)) h

/- Comparing widths one and eight constructs the integral level-one expansion. -/
private def thetaLift : PowerSeries ℤ := PowerSeries.mk fun n => coeff (8 * n) thetaD8

private theorem theta_q8 :
    thetaD8.map (Int.castRingHom ℂ) = qExpansion 8 thetaMF := by
  ext n
  exact ModularFormClass.qExpansion_coeff_unique (by norm_num) (sp_mem 8) (f := thetaMF)
    (c := fun m => coeff m (thetaD8.map (Int.castRingHom ℂ)))
    (fun τ => by
      change HasSum (fun m => coeff m (thetaD8.map (Int.castRingHom ℂ)) • qParam 8 τ ^ m) (thetaD τ)
      simpa only [smul_eq_mul] using (thetaD_at τ).2) n

private theorem thetaLift_C :
    thetaLift.map (Int.castRingHom ℂ) = qExpansion 1 thetaMF := by
  ext n
  rw [PowerSeries.coeff_map, thetaLift, PowerSeries.coeff_mk, ← PowerSeries.coeff_map, theta_q8]
  change coeff (8 * n) (qExpansion (↑(8 : ℕ) : ℝ) thetaMF) = _
  rw [qExpansion_expand thetaMF 8 (by decide), PowerSeries.coeff_expand_mul]

private theorem thetaLift_expand : thetaLift.expand 8 (by decide) = thetaD8 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [PowerSeries.map_expand, thetaLift_C, theta_q8]
  exact (qExpansion_expand thetaMF 8 (by decide)).symm

private theorem oddSquares_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (oddSquares R).map f = oddSquares S := by
  classical
  ext n
  simp only [PowerSeries.coeff_map, oddSquares, PowerSeries.coeff_mk, apply_ite, map_one, map_zero]
  split_ifs <;> rfl

private theorem expand_two (f : PowerSeries (ZMod 2)) : f.expand 2 (by decide) = f ^ 2 := by
  have h := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h

private theorem expand_eight (f : PowerSeries (ZMod 2)) : f.expand 8 (by decide) = f ^ 8 := by
  change (f.expand (2 * (2 * 2)) (by decide)) = f ^ ((2 * 2) * 2)
  rw [PowerSeries.expand_mul, PowerSeries.expand_mul, expand_two, expand_two, expand_two,
    ← pow_mul, ← pow_mul] <;> decide

private theorem thetaLift_mod_two :
    thetaLift.map (Int.castRingHom (ZMod 2)) = oddSquares (ZMod 2) := by
  apply expand_inj (k := 8) (by decide)
  rw [← PowerSeries.map_expand, thetaLift_expand, expand_eight]
  have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  have hm : -(1 : PowerSeries (ZMod 2)) = 1 := by
    rw [← map_one (PowerSeries.C (R := ZMod 2)), ← map_neg]
    exact congrArg PowerSeries.C (by decide : -(1 : ZMod 2) = 1)
  simp only [thetaD8, thetaOdd_eq, thetaSq, thetaSign, map_pow, map_mul, map_sub, map_one,
    PowerSeries.map_C, h2, map_zero, zero_mul, zero_sub, hm, one_mul, mul_one, oddSquares_map]

private theorem oddSquares_0 : coeff 0 (oddSquares ℤ) = 0 := by
  simp [oddSquares]

private theorem oddSquares_1 : coeff 1 (oddSquares ℤ) = 1 := by
  simp [oddSquares, show IsSquare (1 : ℕ) from ⟨1, rfl⟩]

private theorem thetaLift_0 : coeff 0 thetaLift = 0 := by
  have h : PowerSeries.constantCoeff thetaOdd = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, thetaOdd_eq, oddSquares_0]
  simp [thetaLift, thetaD8, PowerSeries.coeff_zero_eq_constantCoeff, h]

private theorem thetaLift_1 : coeff 1 thetaLift = 1 := by
  obtain ⟨U, hU⟩ : PowerSeries.X ∣ thetaOdd :=
    PowerSeries.X_dvd_iff.mpr (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      thetaOdd_eq, oddSquares_0])
  have hU1 : PowerSeries.constantCoeff U = 1 := by
    have h := congrArg (coeff 1) hU
    rw [thetaOdd_eq, oddSquares_1, ← pow_one (PowerSeries.X (R := ℤ))] at h
    change 1 = coeff (0 + 1) (PowerSeries.X ^ 1 * U) at h
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    exact h.symm
  have h0 (k : ℕ) : PowerSeries.constantCoeff (thetaSq k) = 1 := by
    have h_sq : PowerSeries.constantCoeff (squares k) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, squares, PowerSeries.coeff_mk]
      rw [if_pos ⟨0, by simp⟩]
    rw [thetaSq, map_sub, map_mul, PowerSeries.constantCoeff_C, h_sq, map_one]
    norm_num
  rw [thetaLift, PowerSeries.coeff_mk, Nat.mul_one]
  rw [thetaD8, hU, show thetaSq 4 * (PowerSeries.X * U) * thetaSign =
      PowerSeries.X * (thetaSq 4 * U * thetaSign) by ring, mul_pow]
  change coeff (0 + 8) (PowerSeries.X ^ 8 * ((thetaSq 4 * U * thetaSign) ^ 8)) = 1
  rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [thetaSign, map_pow, map_mul, map_sub, PowerSeries.constantCoeff_C, hU1, h0]
  norm_num

private def eFour : ModularForm 𝒮ℒ 4 := ModularForm.E₄

private def eFourLift : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

private theorem eFourLift_C :
    eFourLift.map (Int.castRingHom ℂ) = qExpansion 1 eFour := by
  ext n
  rw [PowerSeries.coeff_map, eFourLift, PowerSeries.coeff_mk, eFour,
    EisensteinSeries.E_qExpansion_coeff (by decide) (by decide)]
  by_cases hn : n = 0
  · simp [hn]
  · norm_num [hn, show bernoulli 4 = -1 / 30 by decide +kernel]

private theorem eFourLift_0 : coeff 0 eFourLift = 1 := by simp [eFourLift]

private theorem eFourLift_mod_two :
    eFourLift.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext n
  rw [PowerSeries.coeff_map, eFourLift, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have h : (240 : ZMod 2) = 0 := by decide
  split_ifs <;> simp [h]

private theorem coe_S (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]
  simp [neg_div, one_div]

private theorem coe_T (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, coe_vadd]
  norm_num [add_comm]

private theorem thetaD_sl (γ : SL(2, ℤ)) (τ : ℍ) :
    thetaD (γ • τ : ℍ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℕ) * thetaD τ := by
  have h := SlashInvariantForm.slash_action_eqn'' thetaMF
    (γ := (γ : GL (Fin 2) ℝ)) (show (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ, rfl⟩) τ
  change thetaD (γ • τ : ℍ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * thetaD τ at h
  simpa only [show (12 : ℤ) = (12 : ℕ) by rfl, zpow_natCast] using h

private theorem thetaD_shift (τ : ℍ) :
    thetaD ((τ : ℂ) + 1) = thetaD τ := by
  rw [← coe_T]
  exact thetaD_T τ

private def scaleH (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  ⟨(p : ℂ) * τ, by
    have hh : (0 : ℝ) < p := by exact_mod_cast hp
    simpa [Complex.mul_im] using mul_pos hh τ.im_pos⟩

private def branchH (p : ℕ) (hp : 0 < p) (j : ℕ) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + j) / p, by
    have hh : (0 : ℝ) < p := by exact_mod_cast hp
    simpa [Complex.div_natCast_im] using div_pos τ.im_pos hh⟩

private theorem scaleH_coe (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    ((scaleH p hp τ : ℍ) : ℂ) = (p : ℂ) * τ := rfl

private theorem branchH_coe (p : ℕ) (hp : 0 < p) (j : ℕ) (τ : ℍ) :
    ((branchH p hp j τ : ℍ) : ℂ) = ((τ : ℂ) + j) / p := rfl

/- The p + 1 branches and their permutations under the generators S and T. -/
section Branches

variable {p : ℕ} [hp : Fact p.Prime]

private def branch (a : Option (ZMod p)) (τ : ℍ) : ℂ :=
  match a with
  | none => (p : ℂ) ^ (12 : ℕ) * thetaD (scaleH p hp.out.pos τ)
  | some a => thetaD (branchH p hp.out.pos a.val τ)

private def tIndex : Equiv.Perm (Option (ZMod p)) :=
  Equiv.optionCongr (Equiv.addRight 1)

private def sIndexFun : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some a => if a = 0 then none else some (-a⁻¹)

private theorem sIndex_inv : Function.Involutive (sIndexFun (p := p)) := by
  intro a
  cases a with
  | none => simp [sIndexFun]
  | some a =>
    by_cases ha : a = 0 <;> simp [sIndexFun, ha]

private def sIndex : Equiv.Perm (Option (ZMod p)) where
  toFun := sIndexFun
  invFun := sIndexFun
  left_inv := sIndex_inv
  right_inv := sIndex_inv

private theorem branch_T (a : Option (ZMod p)) (τ : ℍ) :
    branch a (ModularGroup.T • τ) = branch (tIndex a) τ := by
  cases a with
  | none =>
    change (p : ℂ) ^ (12 : ℕ) * thetaD ((scaleH p hp.out.pos (ModularGroup.T • τ) : ℍ) : ℂ) =
      (p : ℂ) ^ (12 : ℕ) * thetaD (scaleH p hp.out.pos τ)
    rw [scaleH_coe, coe_T]
    have h (n : ℕ) : thetaD ((scaleH p hp.out.pos τ : ℂ) + n) =
        thetaD (scaleH p hp.out.pos τ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        let w : ℍ := (n : ℝ) +ᵥ scaleH p hp.out.pos τ
        have hw : (w : ℂ) = (scaleH p hp.out.pos τ : ℂ) + n := by
          simpa only [w, coe_vadd, ofReal_natCast] using
            (add_comm (n : ℂ) (scaleH p hp.out.pos τ : ℂ))
        rw [← hw, thetaD_shift w, hw, ih]
    congr 1
    rw [show (p : ℂ) * ((τ : ℂ) + 1) = ((scaleH p hp.out.pos τ : ℍ) : ℂ) + p by
      rw [scaleH_coe]; ring, h]
  | some a =>
    change thetaD (branchH p hp.out.pos a.val (ModularGroup.T • τ) : ℂ) =
      thetaD (branchH p hp.out.pos (a + 1).val τ : ℂ)
    have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hlt := ZMod.val_lt a
    rw [branchH_coe, coe_T]
    by_cases hh : a.val + 1 < p
    · have he := ZMod.val_add_of_lt (a := a) (b := 1) (by
        rwa [ZMod.val_one'' hp.out.ne_one])
      rw [he, ZMod.val_one'' hp.out.ne_one, branchH_coe, Nat.cast_add, Nat.cast_one]
      congr 2
      ring
    · have hh' : a.val + 1 = p := by omega
      have hz : (a + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one'' hp.out.ne_one, hh', Nat.mod_self]
      rw [hz]
      have he : ((τ : ℂ) + 1 + (a.val : ℂ)) / p = (branchH p hp.out.pos 0 τ : ℂ) + 1 := by
        rw [branchH_coe]
        have he' : (a.val : ℂ) + 1 = p := by exact_mod_cast hh'
        rw [show (τ : ℂ) + 1 + (a.val : ℂ) = (τ : ℂ) + (a.val + 1 : ℂ) by ring, he']
        push_cast
        field_simp
        ring
      rw [he, thetaD_shift]

private theorem matrix_entry (γ : SL(2, ℤ)) (i j : Fin 2) :
    (((γ : GL (Fin 2) ℝ) i j : ℝ) : ℂ) = (γ.val i j : ℂ) := by
  change (((γ.val i j : ℤ) : ℝ) : ℂ) = _
  norm_cast

private theorem branch_S (a : Option (ZMod p)) (τ : ℍ) :
    branch a (ModularGroup.S • τ) = (τ : ℂ) ^ (12 : ℕ) * branch (sIndex a) τ := by
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hz : (τ : ℂ) ≠ 0 := τ.ne_zero
  cases a with
  | none =>
    change (p : ℂ) ^ (12 : ℕ) * thetaD (scaleH p hp.out.pos (ModularGroup.S • τ) : ℂ) =
      (τ : ℂ) ^ (12 : ℕ) * thetaD (branchH p hp.out.pos (0 : ZMod p).val τ : ℂ)
    let w := branchH p hp.out.pos (0 : ZMod p).val τ
    have hw : (w : ℂ) = (τ : ℂ) / p := by simp [w, branchH_coe, ZMod.val_zero]
    change _ = (τ : ℂ) ^ (12 : ℕ) * thetaD (w : ℂ)
    rw [scaleH_coe, coe_S, show (p : ℂ) * (-1 / (τ : ℂ)) =
          ((ModularGroup.S • w : ℍ) : ℂ) by rw [coe_S, hw]; field_simp,
      thetaD_S, hw, div_pow]
    field_simp
  | some a =>
    by_cases ha : a = 0
    · subst a
      have hi : sIndex (some (0 : ZMod p)) = none := by
        change sIndexFun (some (0 : ZMod p)) = none
        simp [sIndexFun]
      rw [hi]
      change thetaD (branchH p hp.out.pos (0 : ZMod p).val (ModularGroup.S • τ) : ℂ) =
        (τ : ℂ) ^ (12 : ℕ) * ((p : ℂ) ^ (12 : ℕ) * thetaD (scaleH p hp.out.pos τ : ℂ))
      let w := scaleH p hp.out.pos τ
      change _ = (τ : ℂ) ^ (12 : ℕ) * ((p : ℂ) ^ (12 : ℕ) * thetaD (w : ℂ))
      rw [branchH_coe, coe_S, ZMod.val_zero, Nat.cast_zero, add_zero,
        show (-1 / (τ : ℂ)) / (p : ℂ) = ((ModularGroup.S • w : ℍ) : ℂ) by
          rw [coe_S, show (w : ℂ) = (p : ℂ) * τ from rfl]; ring,
        thetaD_S, show (w : ℂ) = (p : ℂ) * τ from rfl, mul_pow]
      ring
    · let b : ZMod p := -a⁻¹
      have hi : sIndex (some a) = some b := by
        change sIndexFun (some a) = some b
        simp [sIndexFun, ha, b]
      rw [hi]
      change thetaD (branchH p hp.out.pos a.val (ModularGroup.S • τ) : ℂ) =
        (τ : ℂ) ^ (12 : ℕ) * thetaD (branchH p hp.out.pos b.val τ : ℂ)
      let A : ℤ := a.val
      let B : ℤ := b.val
      have hAB : (p : ℤ) ∣ -1 - A * B := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        simp [A, B, b, mul_inv_cancel₀ ha]
      obtain ⟨c, hc⟩ := hAB
      let γ : SL(2, ℤ) := ⟨!![A, c; (p : ℤ), -B], by
        rw [Matrix.det_fin_two_of]
        linarith⟩
      let w := branchH p hp.out.pos b.val τ
      have hden : denom (γ : GL (Fin 2) ℝ) w = (τ : ℂ) := by
        change (((p : ℤ) : ℝ) : ℂ) * (((τ : ℂ) + ↑b.val) / p) + (((-B : ℤ) : ℝ) : ℂ) = _
        dsimp only [B]
        push_cast
        field_simp
        ring
      have hnum : num (γ : GL (Fin 2) ℝ) w = (a.val : ℂ) * w + c := by
        change (((A : ℤ) : ℝ) : ℂ) * (w : ℂ) + (((c : ℤ) : ℝ) : ℂ) = _
        push_cast
        rfl
      have harg : ((γ • w : ℍ) : ℂ) = (branchH p hp.out.pos a.val (ModularGroup.S • τ) : ℂ) := by
        rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp),
          hden, hnum, branchH_coe p hp.out.pos a.val (ModularGroup.S • τ), coe_S]
        rw [show (w : ℂ) = ((τ : ℂ) + b.val) / p from rfl]
        have hc' : -(1 : ℂ) - (a.val : ℂ) * (b.val : ℂ) = p * (c : ℂ) := by
          exact_mod_cast hc
        field_simp
        linear_combination -hc'
      rw [← harg, thetaD_sl, hden]

end Branches

private abbrev AI := integralClosure ℤ ℂ

private def toC : AI →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom

private theorem toC_inj : Function.Injective toC := Subtype.val_injective

private def overAI (f : PowerSeries ℤ) : PowerSeries AI := f.map (Int.castRingHom AI)

private theorem overAI_C (f : PowerSeries ℤ) :
    (overAI f).map toC = f.map (Int.castRingHom ℂ) := by
  ext n
  simp only [overAI, PowerSeries.coeff_map]
  rw [show toC ((Int.castRingHom AI) (coeff n f)) = (Int.castRingHom ℂ) (coeff n f) by
    change toC ((coeff n f : ℤ) : AI) = ((coeff n f : ℤ) : ℂ)
    exact map_intCast toC _]

private def zetaAI (p : ℕ) (hp : p ≠ 0) : AI :=
  ⟨zeta p, (Complex.isPrimitiveRoot_exp p hp).isIntegral (Nat.pos_of_ne_zero hp)⟩

private def dilatedLift (p : ℕ) (hp : p ≠ 0) : PowerSeries ℤ :=
  PowerSeries.C ((p : ℤ) ^ 12) * thetaLift.expand p hp

private def branchSeries {p : ℕ} [hp : Fact p.Prime] (a : Option (ZMod p)) :
    PowerSeries AI :=
  match a with
  | none => (overAI (dilatedLift p hp.out.ne_zero)).expand p hp.out.ne_zero
  | some a => PowerSeries.rescale (zetaAI p hp.out.ne_zero ^ a.val) (overAI thetaLift)

private theorem branch_holo {p : ℕ} [hp : Fact p.Prime] (a : Option (ZMod p)) :
    MDiff (branch a) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  cases a with
  | none =>
    apply holo_from_complex (fun z => (p : ℂ) ^ (12 : ℕ) * thetaD ((p : ℂ) * z))
    intro z hz
    apply DifferentiableAt.const_mul
    apply (thetaD_diff _ (by simpa [Complex.mul_im] using mul_pos hp' hz)).comp
    exact differentiableAt_id.const_mul _
  | some a =>
    apply holo_from_complex (fun z => thetaD ((z + (a.val : ℂ)) / p))
    intro z hz
    have hz' : 0 < (((z + (a.val : ℂ)) / (p : ℂ))).im := by
      simpa only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero] using
        div_pos hz hp'
    exact (thetaD_diff _ hz').comp z ((differentiableAt_id.add_const (a.val : ℂ)).div_const _)

private theorem branch_at {p : ℕ} [hp : Fact p.Prime] (a : Option (ZMod p)) (τ : ℍ) :
    SeriesAt (qParam (p : ℝ) τ) ((branchSeries a).map toC) (branch a τ) := by
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  cases a with
  | none =>
    have he : qParam 1 (scaleH p hp.out.pos τ) = qParam (p : ℝ) τ ^ p ^ 2 := by
      rw [scaleH_coe, pow_two p, qParam, qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have hs := seriesAt_qExpansion thetaMF one_pos one_mem_strictPeriods_SL (scaleH p hp.out.pos τ)
    rw [← thetaLift_C, he, pow_two, pow_mul] at hs
    have ht := (seriesAt_const ((qParam (p : ℝ) τ) ^ p) ((p : ℂ) ^ (12 : ℕ))).mul
      (hs.expand hp.out.ne_zero)
    have hg := ht.expand hp.out.ne_zero
    change SeriesAt (qParam (p : ℝ) τ)
      (((overAI (dilatedLift p hp.out.ne_zero)).expand p hp.out.ne_zero).map toC)
      ((p : ℂ) ^ (12 : ℕ) * thetaMF (scaleH p hp.out.pos τ))
    rw [PowerSeries.map_expand, overAI_C, dilatedLift]
    simpa only [map_mul, map_pow, PowerSeries.map_C, map_natCast, PowerSeries.map_expand] using hg
  | some a =>
    have he : qParam 1 (branchH p hp.out.pos a.val τ) = zeta p ^ a.val * qParam (p : ℝ) τ := by
      rw [branchH_coe, qParam, qParam, zeta, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hs := seriesAt_qExpansion thetaMF one_pos one_mem_strictPeriods_SL
      (branchH p hp.out.pos a.val τ)
    rw [← thetaLift_C, he] at hs
    have hg := hs.rescale (zeta p ^ a.val)
    change SeriesAt (qParam (p : ℝ) τ)
      ((PowerSeries.rescale (zetaAI p hp.out.ne_zero ^ a.val) (overAI thetaLift)).map toC)
      (thetaMF (branchH p hp.out.pos a.val τ))
    rw [← PowerSeries.rescale_map, overAI_C, map_pow]
    exact hg

open Finset in
private def esym {ι R : Type*} [Fintype ι] [CommSemiring R] (r : ℕ) (b : ι → R) : R :=
  ∑ t ∈ (univ : Finset ι).powersetCard r, ∏ i ∈ t, b i

private theorem esym_comp {ι R : Type*} [Fintype ι] [CommSemiring R]
    (r : ℕ) (b : ι → R) (e : Equiv.Perm ι) : esym r (b ∘ e) = esym r b := by
  classical
  have he : (Finset.univ : Finset ι).map e.toEmbedding = Finset.univ := by
    ext i
    simp
  unfold esym
  conv_rhs => rw [← he, Finset.powersetCard_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro t _
  change (∏ i ∈ t, b (e i)) = ∏ i ∈ t.map e.toEmbedding, b i
  rw [Finset.prod_map]
  rfl

private theorem esym_scale {ι R : Type*} [Fintype ι] [CommSemiring R]
    (r : ℕ) (b : ι → R) (c : R) : esym r (fun i => c * b i) = c ^ r * esym r b := by
  unfold esym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

private theorem esym_map {ι R S : Type*} [Fintype ι] [CommSemiring R] [CommSemiring S]
    (r : ℕ) (b : ι → R) (f : R →+* S) : f (esym r b) = esym r (fun i => f (b i)) := by
  simp [esym, map_sum, map_prod]

private theorem SeriesAt.sum {ι : Type*} {x : ℂ} {f : ι → PowerSeries ℂ} {a : ι → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, SeriesAt x (f i) (a i)) :
      SeriesAt x (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using seriesAt_const x 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem SeriesAt.prod {ι : Type*} {x : ℂ} {f : ι → PowerSeries ℂ} {a : ι → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, SeriesAt x (f i) (a i)) :
      SeriesAt x (∏ i ∈ s, f i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, map_one] using seriesAt_const x 1
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private def esymForm {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (τ : ℍ) :=
  esym r (fun a : Option (ZMod p) => branch a τ)

private theorem esym_at {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (τ : ℍ) :
    SeriesAt (qParam (p : ℝ) τ)
      ((esym r (branchSeries (p := p))).map toC) (esymForm (p := p) r τ) := by
  rw [esym_map _ _ (PowerSeries.map toC), esymForm, esym, esym]
  apply SeriesAt.sum
  intro t _
  exact SeriesAt.prod t fun a _ => branch_at a τ

private def esymMF {p : ℕ} [hp : Fact p.Prime] (r : ℕ) : ModularForm 𝒮ℒ (↑(12 * r) : ℤ) :=
  levelOneFromTransformation (esymForm (p := p) r)
    (fun τ => by
      change esym r (fun a : Option (ZMod p) => branch a (ModularGroup.S • τ)) = _
      simp only [branch_S, esym_scale, ← pow_mul]
      rw [show (fun a : Option (ZMod p) => branch (sIndex a) τ) =
        (fun a => branch a τ) ∘ sIndex from rfl, esym_comp]
      rfl)
    (fun τ => by
      change esym r (fun a : Option (ZMod p) => branch a (ModularGroup.T • τ)) = _
      simp only [branch_T]
      exact esym_comp r (fun a : Option (ZMod p) => branch a τ) (tIndex (p := p)))
    (by
      have he : esymForm (p := p) r = (∑ t ∈
          (Finset.univ : Finset (Option (ZMod p))).powersetCard r, ∏ a ∈ t, branch a) := by
        funext τ
        simp only [esymForm, esym, Finset.sum_apply, Finset.prod_apply]
      rw [he]
      apply MDifferentiable.sum
      intro t _
      exact MDifferentiable.prod fun a _ => branch_holo a)
    (UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion (h := (p : ℝ))
      (by exact_mod_cast hp.out.pos) (fun τ => by simpa only [smul_eq_mul] using (esym_at r τ).2))

private def contract {R : Type*} [Semiring R] (p : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => coeff (p * n) f

private theorem esym_qexp {p : ℕ} [hp : Fact p.Prime] (r : ℕ) :
    (esym r (branchSeries (p := p))).map toC = qExpansion (p : ℝ) (esymMF (p := p) r) := by
  ext n
  apply ModularFormClass.qExpansion_coeff_unique (by exact_mod_cast hp.out.pos) (sp_mem p)
    (f := esymMF (p := p) r) (c := fun n => coeff n (PowerSeries.map toC (esym r (branchSeries (p := p)))))
  intro τ
  change HasSum (fun n => _ • qParam (p : ℝ) τ ^ n) (esymForm (p := p) r τ)
  simpa only [smul_eq_mul] using (esym_at r τ).2

private theorem esym_contract_C {p : ℕ} [hp : Fact p.Prime] (r : ℕ) :
    (contract p (esym r (branchSeries (p := p)))).map toC = qExpansion 1 (esymMF (p := p) r) := by
  ext n
  rw [PowerSeries.coeff_map, contract, PowerSeries.coeff_mk, ← PowerSeries.coeff_map,
    esym_qexp, qExpansion_expand _ p hp.out.ne_zero, PowerSeries.coeff_expand_mul]

private theorem esym_contract_expand {p : ℕ} [hp : Fact p.Prime] (r : ℕ) :
    (contract p (esym r (branchSeries (p := p)))).expand p hp.out.ne_zero = esym r (branchSeries (p := p)) := by
  apply PowerSeries.map_injective toC toC_inj
  rw [PowerSeries.map_expand, esym_contract_C, esym_qexp, qExpansion_expand _ p hp.out.ne_zero]

/- Multiplication by integral scalars survives this additive projection by linearity over ℤ. -/
private theorem exists_projection : ∃ σ : AI →+ ZMod 2, σ 1 = 1 := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  obtain ⟨M, hM, hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := AI) I
  let : M.IsMaximal := hM
  let K := AI ⧸ M
  have h2 : (2 : AI) ∈ M := by
    have he : M.comap (algebraMap ℤ AI) = I := hL.over.symm
    have hz : (2 : ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
    rw [← he] at hz
    simpa only [Ideal.mem_comap, map_ofNat] using hz
  have h2K : (2 : K) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk M)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero (R := K) Nat.prime_two).mpr h2K
  let i : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  let : Algebra (ZMod 2) K := i.toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1 : K) ≠ 0)
  refine ⟨l.toAddMonoidHom.comp (Ideal.Quotient.mk M).toAddMonoidHom, ?_⟩
  change l ((Ideal.Quotient.mk M) 1) = 1
  rwa [map_one]

private def project (σ : AI →+ ZMod 2) : PowerSeries AI →+ PowerSeries (ZMod 2) where
  toFun f := PowerSeries.mk fun n => σ (coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

private theorem project_coeff (σ : AI →+ ZMod 2) (f : PowerSeries AI) (n : ℕ) :
    coeff n (project σ f) = σ (coeff n f) := by
  change coeff n (PowerSeries.mk (fun m : ℕ => σ (coeff m f))) = _
  exact PowerSeries.coeff_mk n _

private theorem project_C (σ : AI →+ ZMod 2) (x : AI) :
    project σ (PowerSeries.C x) = PowerSeries.C (σ x) := by
  ext n
  simp only [project_coeff, PowerSeries.coeff_C]
  split_ifs <;> simp

private theorem project_mul (σ : AI →+ ZMod 2) (f : PowerSeries AI) (g : PowerSeries ℤ) :
    project σ (f * overAI g) = project σ f * g.map (Int.castRingHom (ZMod 2)) := by
  ext n
  simp only [project_coeff, PowerSeries.coeff_mul, map_sum, overAI, PowerSeries.coeff_map]
  apply Finset.sum_congr rfl
  intro ij _
  let a := coeff ij.1 f
  let z := coeff ij.2 g
  change σ (a * (z : AI)) = σ a * (z : ZMod 2)
  rw [mul_comm a, mul_comm (σ a), ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

private def basisSeries (n i : ℕ) : PowerSeries ℤ :=
  thetaLift ^ i * eFourLift ^ (3 * (n - i))

private def basisMF (n i : ℕ) (hi : i ≤ n) : ModularForm 𝒮ℒ (↑(12 * n) : ℤ) :=
  ((thetaMF.pow i).mul (eFour.pow (3 * (n - i)))).mcast (by
    push_cast [Nat.cast_sub hi]
    ring)

private theorem basis_C (n i : ℕ) (hi : i ≤ n) :
    (overAI (basisSeries n i)).map toC = qExpansion 1 (basisMF n i hi) := by
  rw [overAI_C, basisSeries, map_mul, map_pow, map_pow, thetaLift_C, eFourLift_C, basisMF,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private theorem basis_mod_two (n i : ℕ) :
    (basisSeries n i).map (Int.castRingHom (ZMod 2)) = (oddSquares (ZMod 2)) ^ i := by
  simp only [basisSeries, map_mul, map_pow, thetaLift_mod_two, eFourLift_mod_two, one_pow, mul_one]

private theorem basis_coeff (n i j : ℕ) (hj : j ≤ i) :
    coeff j (basisSeries n i) = if j = i then 1 else 0 := by
  obtain ⟨U, hU⟩ : PowerSeries.X ∣ thetaLift :=
    PowerSeries.X_dvd_iff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, thetaLift_0])
  have h0 : PowerSeries.constantCoeff U = 1 := by
    have h := congrArg (coeff 1) hU
    rw [thetaLift_1, ← pow_one (PowerSeries.X (R := ℤ))] at h
    change 1 = coeff (0 + 1) (PowerSeries.X ^ 1 * U) at h
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    exact h.symm
  have hE : PowerSeries.constantCoeff eFourLift = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eFourLift_0]
  rw [basisSeries, hU, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul']
  by_cases hji : j = i
  · subst j
    simp [h0, hE]
  · rw [if_neg (by omega), if_neg hji]

/- Successively cancel the first n + 1 coefficients using forms with leading terms q^i. -/
private theorem integralExpansion (σ : AI →+ ZMod 2) (n : ℕ)
    (f : ModularForm 𝒮ℒ (↑(12 * n) : ℤ)) (F : PowerSeries AI)
    (hF : F.map toC = qExpansion 1 f) :
    ∃ P : Polynomial (ZMod 2), project σ F = Polynomial.aeval (oddSquares (ZMod 2)) P := by
  have go (m : ℕ) : ∀ (i : ℕ), n + 1 ≤ i + m →
      ∀ (g : ModularForm 𝒮ℒ (↑(12 * n) : ℤ)) (G : PowerSeries AI),
        G.map toC = qExpansion 1 g → (∀ j < i, coeff j G = 0) →
        ∃ P : Polynomial (ZMod 2), project σ G = Polynomial.aeval (oddSquares (ZMod 2)) P := by
    induction m with
    | zero =>
      intro i hi g G hG hG0
      have horder : (↑(n + 1) : ℕ∞) ≤ (qExpansion 1 g).order := by
        apply PowerSeries.nat_le_order
        intro j hj
        rw [← hG, PowerSeries.coeff_map, hG0 j (by omega), map_zero]
      have hg : g = 0 := by
        apply ModularForm.sturm_bound_levelOne_nat
        have hd : 12 * n / 12 = n := by omega
        have hn : (n : ℕ∞) < ↑(n + 1) := by exact_mod_cast Nat.lt_succ_self n
        simpa only [hd] using hn.trans_le horder
      have hz : G = 0 := by
        apply PowerSeries.map_injective toC toC_inj
        rw [hG, hg, map_zero]
        exact UpperHalfPlane.qExpansion_zero _
      subst G
      exact ⟨0, by simp⟩
    | succ m ih =>
      intro i hi g G hG hG0
      by_cases hin : i ≤ n
      · let c := coeff i G
        let g' := g - (toC c) • basisMF n i hin
        let G' := G - PowerSeries.C c * overAI (basisSeries n i)
        have hG' : G'.map toC = qExpansion 1 g' := by
          dsimp only [G', g']
          rw [map_sub, map_mul, PowerSeries.map_C, hG, basis_C n i hin]
          rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL
            g ((toC c) • basisMF n i hin)]
          rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL
            (toC c) (basisMF n i hin), PowerSeries.smul_eq_C_mul]
        have hz (j : ℕ) (hj : j < i + 1) : coeff j G' = 0 := by
          dsimp only [G']
          rw [map_sub, PowerSeries.coeff_C_mul, overAI, PowerSeries.coeff_map, basis_coeff n i j (by omega)]
          by_cases hji : j = i
          · subst j
            simp [c]
          · simp [hji, hG0 j (by omega)]
        obtain ⟨P, hP⟩ := ih (i + 1) (by omega) g' G' hG' hz
        refine ⟨P + Polynomial.monomial i (σ c), ?_⟩
        rw [show G = G' + PowerSeries.C c * overAI (basisSeries n i) by
              dsimp [G']; ring, map_add, hP, project_mul, project_C,
          basis_mod_two, map_add, Polynomial.aeval_monomial]
        rfl
      · exact ih i (by omega) g G hG hG0
  exact go (n + 1) 0 (by simp) f F hF (fun j hj => (Nat.not_lt_zero _ hj).elim)

/- Vieta's formula gives a relation before projection, with the integer branch as root. -/
open Polynomial in
private theorem esym_relation {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R]
    (b : ι → R) (a : ι) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1),
      esym (Fintype.card ι - k) b * (-b a) ^ k) = 0 := by
  classical
  let Q : Polynomial R := ∏ i, (X + C (b i))
  have hdeg : Q.natDegree = Fintype.card ι := by
    dsimp only [Q]
    rw [natDegree_prod_of_monic]
    · simp
    · intro i _
      exact monic_X_add_C _
  have heval : Q.eval (-b a) = 0 := by
    change (evalRingHom (-b a)) Q = 0
    dsimp only [Q]
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp
  rw [eval_eq_sum_range, hdeg] at heval
  convert heval using 1
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  exact (Finset.prod_X_add_C_coeff _ _ (by
    simpa only [Finset.card_univ] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm

private theorem esym0 {ι R : Type*} [Fintype ι] [CommSemiring R] (f : ι → R) :
    esym 0 f = 1 := by simp [esym]

private theorem p_series_relation {p : ℕ} [hp : Fact p.Prime] :
    (∑ k ∈ Finset.range (Fintype.card (Option (ZMod p)) + 1),
      contract p (esym (Fintype.card (Option (ZMod p)) - k) (branchSeries (p := p))) *
        (overAI (-dilatedLift p hp.out.ne_zero)) ^ k) = 0 := by
  apply expand_inj hp.out.ne_zero
  rw [map_sum, map_zero]
  simp only [map_mul, map_pow, esym_contract_expand, overAI, map_neg]
  exact esym_relation (branchSeries (p := p)) none

private theorem contract_one {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0) :
    contract p (1 : PowerSeries R) = 1 := by
  ext n
  simp [contract, PowerSeries.coeff_one, hp]

private theorem projection_one (σ : AI →+ ZMod 2) (hσ : σ 1 = 1) :
    project σ 1 = 1 := by
  rw [← map_one (PowerSeries.C (R := AI)), project_C, hσ, map_one]

private theorem dilated_mod_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (-dilatedLift p hp.ne_zero).map (Int.castRingHom (ZMod 2)) =
      (oddSquares (ZMod 2)).expand p hp.ne_zero := by
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have h : (p : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod p 2, ho, Nat.cast_one]
  have hC : (PowerSeries.C ((p : ℤ) ^ 12)).map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [PowerSeries.map_C, map_pow, map_natCast, h, one_pow, map_one]
  rw [dilatedLift, map_neg, map_mul, hC, one_mul, PowerSeries.map_expand, thetaLift_mod_two]
  ext n
  rw [map_neg]
  exact CharTwo.neg_eq _

open Polynomial in
private theorem odd_prime_eq (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (Polynomial.aeval (oddSquares (ZMod 2))).toRingHom
        ((oddSquares (ZMod 2)).expand p hp.ne_zero) = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let d := Fintype.card (Option (ZMod p))
  let J := oddSquares (ZMod 2)
  let Y := J.expand p hp.ne_zero
  let A (r : ℕ) := contract p (esym r (branchSeries (p := p)))
  have hA0 : A 0 = 1 := by simp [A, esym0, contract_one hp.ne_zero]
  obtain ⟨σ, hσ⟩ := exists_projection
  have hP (r : ℕ) : ∃ P : Polynomial (ZMod 2), project σ (A r) = aeval J P :=
    integralExpansion σ r (esymMF (p := p) r) (A r) (esym_contract_C r)
  choose P hP using hP
  have hsum := congrArg (project σ) (p_series_relation (p := p))
  change project σ (∑ k ∈ Finset.range (d + 1), A (d - k) *
    (overAI (-dilatedLift p hp.ne_zero)) ^ k) = project σ 0 at hsum
  rw [map_sum, map_zero] at hsum
  have hs (k : ℕ) : project σ (A (d - k) * (overAI (-dilatedLift p hp.ne_zero)) ^ k) =
      project σ (A (d - k)) * Y ^ k := by
    rw [show (overAI (-dilatedLift p hp.ne_zero)) ^ k = overAI ((-dilatedLift p hp.ne_zero) ^ k) by
          simp only [overAI, map_pow],
        project_mul, map_pow, dilated_mod_two hp hne]
  simp only [hs] at hsum
  rw [Finset.sum_range_succ, Nat.sub_self, hA0, projection_one σ hσ, one_mul] at hsum
  simp only [hP] at hsum
  let Q : Polynomial (Polynomial (ZMod 2)) :=
    X ^ d + ∑ k ∈ Finset.range d, monomial k (P (d - k))
  refine ⟨Q, monic_X_pow_add ?_, ?_⟩
  · rw [← Fin.sum_univ_eq_sum_range]
    simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt (fun (k : Fin d) => P (d - k))
  · change Q.eval₂ (aeval J).toRingHom Y = 0
    dsimp only [Q]
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum]
    simp only [eval₂_monomial]
    change Y ^ d + (∑ k ∈ Finset.range d, aeval J (P (d - k)) * Y ^ k) = 0
    rwa [add_comm]

end OddSquareEquation

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H1 := by
  classical
  intro p hp h2
  exact OddSquareEquation.odd_prime_eq p hp h2
