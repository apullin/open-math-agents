import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1

/-!
The odd-prime modular equation of Nicolas and Serre, Theorem 3.1,
<https://doi.org/10.1016/j.crma.2012.03.013>.

Lift the odd-square series to the level-one discriminant. The determinant-p
orbit gives a monic polynomial by a resultant over integral power series.
Vieta's formula makes its coefficients modular forms, and division by the
discriminant shows that their reductions are polynomials in the odd-square series.
-/

open Finset Filter Function UpperHalfPlane ModularGroup
open scoped ModularForm MatrixGroups Manifold Topology
open Function.Periodic

noncomputable section
namespace OddSquareEquation

private def QHas (h : ℝ) (f : ℍ → ℂ) (A : PowerSeries ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n => A.coeff n * qParam h τ ^ n) (f τ)

private theorem QHas.zero (h : ℝ) : QHas h 0 0 := fun τ => by simp

private theorem QHas.C (h : ℝ) (c : ℂ) :
    QHas h (fun _ => c) (PowerSeries.C c) := by
  intro τ
  simpa +contextual [PowerSeries.coeff_C, ite_mul] using (hasSum_ite_eq (0 : ℕ) c)

private theorem QHas.one (h : ℝ) : QHas h 1 1 := by
  change QHas h (fun _ => 1) 1
  simpa using QHas.C h 1

private theorem QHas.add {h : ℝ} {f g : ℍ → ℂ} {A B : PowerSeries ℂ}
    (hf : QHas h f A) (hg : QHas h g B) : QHas h (f + g) (A + B) := fun τ => by
  simpa only [map_add, add_mul, Pi.add_apply] using (hf τ).add (hg τ)

private theorem QHas.neg {h : ℝ} {f : ℍ → ℂ} {A : PowerSeries ℂ}
    (hf : QHas h f A) : QHas h (-f) (-A) := fun τ => by
  simpa only [map_neg, neg_mul, Pi.neg_apply] using (hf τ).neg

private theorem QHas.mul {h : ℝ} {f g : ℍ → ℂ} {A B : PowerSeries ℂ}
    (hf : QHas h f A) (hg : QHas h g B) : QHas h (f * g) (A * B) := by
  intro τ
  let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  have H := hasSum_sum_range_mul_of_summable_norm (hf τ).summable.norm (hg τ).summable.norm
  rw [(hf τ).tsum_eq, (hg τ).tsum_eq] at H
  refine H.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => A.coeff a * B.coeff b), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by simpa using hk : k ≤ n)]

private theorem QHas.pow {h : ℝ} {f : ℍ → ℂ} {A : PowerSeries ℂ}
    (hf : QHas h f A) (n : ℕ) : QHas h (f ^ n) (A ^ n) := by
  induction n with
  | zero => simpa using QHas.one h
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem QHas.expand {f : ℍ → ℂ} {A : PowerSeries ℂ}
    (hf : QHas 1 f A) (m : ℕ) (hm : m ≠ 0) :
    QHas m f (A.expand m hm) := by
  intro τ
  have he : Injective (fun n : ℕ => m * n) := fun a b h => Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero hm) h
  apply (he.hasSum_iff fun n hn => ?_).mp
  · have hq : qParam 1 τ = qParam m τ ^ m := by
      unfold qParam
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      field_simp
    simpa only [Function.comp_def, PowerSeries.coeff_expand_mul, hq, ← pow_mul] using hf τ
  · rw [PowerSeries.coeff_expand_of_not_dvd, zero_mul]
    simpa [Set.mem_range, dvd_def, eq_comm] using hn

private theorem QHas.mdiff {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {A : PowerSeries ℂ}
    (hf : QHas h f A) : MDiff f := by
  let c : ℕ → ℂ := fun n => A.coeff n
  let g : ℂ → ℂ := fun q => ∑' n, c n * q ^ n
  have hg {q : ℂ} (hq : ‖q‖ < 1) : HasSum (fun n => c n * q ^ n) (g q) := by
    by_cases hq₀ : q = 0
    · subst q
      have H : HasSum (fun n => c n * (0 : ℂ) ^ n) (c 0) := by
        simpa +contextual [zero_pow_eq] using hasSum_ite_eq (0 : ℕ) (c 0)
      exact H.summable.hasSum
    · have hz := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hq hq₀
      let z : ℍ := ⟨_, hz⟩
      have H := hf z
      change HasSum (fun n => c n * qParam h (invQParam h q) ^ n) _ at H
      rw [qParam_right_inv hh.ne' hq₀] at H
      exact H.summable.hasSum
  have hs : HasFPowerSeriesOnBall g (.ofScalars ℂ c) 0 1 := by
    constructor
    · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      rcases eq_or_ne r 0 with rfl | hr₀
      · simp
      lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using
        (hg (q := r) (by simpa using hr)).summable.norm
    · simp
    · intro y hy
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
      simpa [smul_eq_mul, mul_comm] using hg hy
  have hfg : f = g ∘ (fun z : ℍ => qParam h z) := funext fun z => (hf z).tsum_eq.symm
  rw [hfg, UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hq := Function.Periodic.norm_qParam_lt_one hh hz
  have hzg : DifferentiableAt ℂ g (qParam h z) := by
    apply (hs.analyticAt_of_mem ?_).differentiableAt
    simpa [← ENNReal.coe_one, Metric.eball_coe, mem_ball_zero_iff] using hq
  exact ((hzg.comp z (differentiable_qParam (h := h) z)).differentiableWithinAt).congr
    (fun w hw => by simp [ofComplex_apply_of_im_pos hw]) (by simp [ofComplex_apply_of_im_pos hz])

private def levelOne {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {A : PowerSeries ℂ}
    (hf : QHas h f A) {k : ℤ} (hS : f ∣[k] S = f) (hT : f ∣[k] T = f) :
    ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨g, rfl⟩ := hg
    exact SlashInvariantForm.slash_action_generators_SL2Z hS hT g
  holo' := hf.mdiff hh
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    rw [SlashInvariantForm.slash_action_generators_SL2Z hS hT]
    exact isBoundedAtImInfty_of_hasSum_qExpansion hh fun τ => by
      simpa only [smul_eq_mul] using hf τ

private theorem QHas.eq_qExpansion {k : ℤ} (f : ModularForm 𝒮ℒ k)
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ (𝒮ℒ).strictPeriods) {A : PowerSeries ℂ}
    (hf : QHas h f A) : A = qExpansion h f := by
  ext n
  exact ModularFormClass.qExpansion_coeff_unique hh hΓ
    (fun τ => by simpa only [smul_eq_mul] using hf τ) n

private theorem QHas.of_modularForm (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    QHas 1 f (qExpansion 1 f) :=
  ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL

private theorem QHas.eq_expand_qExpansion {k : ℤ} (f : ModularForm 𝒮ℒ k)
    {m : ℕ} (hm : m ≠ 0) {A : PowerSeries ℂ} (hf : QHas m f A) :
    A = (qExpansion 1 f).expand m hm := by
  have hΓ : (m : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    simpa [nsmul_eq_mul] using (𝒮ℒ).strictPeriods.nsmul_mem one_mem_strictPeriods_SL m
  exact (QHas.eq_qExpansion f (by positivity) hΓ hf).trans
    (QHas.eq_qExpansion f (by positivity) hΓ ((QHas.of_modularForm k f).expand m hm)).symm

private theorem QHas.coeff_qExpansion_of_width (k : ℤ) (f : ModularForm 𝒮ℒ k)
    {m : ℕ} (hm : m ≠ 0) {A : PowerSeries ℂ} (hf : QHas m f A) (n : ℕ) :
    A.coeff (m * n) = (qExpansion 1 f).coeff n := by
  rw [hf.eq_expand_qExpansion f hm, PowerSeries.coeff_expand_mul]


open Complex
open scoped Real

/- The derivative of the theta function at its odd characteristic. The shift
   and exponential factor give the signed odd-square expansion at width eight. -/
private def thetaShift (z : ℂ) : ℂ := (1 - z) / 2
private def thetaPref (z : ℂ) : ℂ := exp (π * Complex.I * z / 4)

private def oddLift (z : ℍ) : ℂ :=
  thetaPref z * jacobiTheta₂' (thetaShift z) z / (-(2 * π * Complex.I))

private def sqOdd (n : ℕ) : ℕ := (2 * n + 1) ^ 2

private theorem sqOdd_injective : Injective sqOdd := by
  intro a b h
  dsimp [sqOdd] at h
  have hh : 2 * a + 1 = 2 * b + 1 := (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp h
  omega

private theorem theta_term_completed (z : ℂ) (n : ℤ) :
    thetaPref z * jacobiTheta₂_term n (thetaShift z) z =
      (-1 : ℂ) ^ n * exp (π * Complex.I * ((n : ℂ) - 1/2) ^ 2 * z) := by
  rw [thetaPref, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul,
    ← Complex.exp_add]
  congr 1
  unfold thetaShift
  ring

private theorem theta_term_neg (z : ℂ) (k : ℕ) :
    thetaPref z * jacobiTheta₂_term (-(k : ℤ)) (thetaShift z) z =
      (-1 : ℂ) ^ k * qParam 8 z ^ sqOdd k := by
  rw [theta_term_completed, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one,
    qParam, ← Complex.exp_nat_mul]
  congr 2
  push_cast [sqOdd]
  ring

private theorem theta_term_pos (z : ℂ) (k : ℕ) :
    thetaPref z * jacobiTheta₂_term ((k : ℤ) + 1) (thetaShift z) z =
      -((-1 : ℂ) ^ k * qParam 8 z ^ sqOdd k) := by
  rw [theta_term_completed, zpow_add₀ (by norm_num), zpow_natCast, zpow_one, mul_neg_one, neg_mul,
    neg_inj, qParam, ← Complex.exp_nat_mul]
  congr 2
  push_cast [sqOdd]
  ring

private theorem theta_at_shift_zero (z : ℍ) : jacobiTheta₂ (thetaShift z) z = 0 := by
  let f : ℤ → ℂ := fun n => thetaPref z * jacobiTheta₂_term n (thetaShift z) z
  have H : HasSum f (thetaPref z * jacobiTheta₂ (thetaShift z) z) :=
    (hasSum_jacobiTheta₂_term _ z.im_pos).mul_left _
  have hh := ((Equiv.neg ℤ).hasSum_iff.mpr H).nat_add_neg_add_one
  have hzero : thetaPref z * jacobiTheta₂ (thetaShift z) z = 0 :=
    hh.unique (by
      change HasSum (fun k : ℕ => f (-(k : ℤ)) + f (-(-((k : ℤ) + 1)))) 0
      simpa only [f, neg_neg, theta_term_neg, theta_term_pos, add_neg_cancel] using
        (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0))
  exact (mul_eq_zero.mp hzero).resolve_left (exp_ne_zero _)

private def oddLiftCoeff (k : ℕ) : ℤ := (-1) ^ k * (2 * k + 1)
private def oddLiftSeries : PowerSeries ℤ :=
  PowerSeries.mk (Function.extend sqOdd oddLiftCoeff 0)

private theorem oddLift_hasSum (z : ℍ) :
    HasSum (fun k => (oddLiftCoeff k : ℂ) * qParam 8 z ^ sqOdd k) (oddLift z) := by
  let f : ℤ → ℂ := fun n => thetaPref z * jacobiTheta₂'_term n (thetaShift z) z / (-(2 * π * Complex.I))
  have H : HasSum f (oddLift z) :=
    ((hasSum_jacobiTheta₂'_term _ z.im_pos).mul_left _).div_const _
  refine ((Equiv.neg ℤ).hasSum_iff.mpr H).nat_add_neg_add_one.congr_fun fun k => ?_
  change _ = f (-(k : ℤ)) + f (-(-((k : ℤ) + 1)))
  have hn (n : ℤ) : f n =
      -(n : ℂ) * (thetaPref z * jacobiTheta₂_term n (thetaShift z) z) := by
    dsimp [f, jacobiTheta₂'_term]
    field_simp [Complex.two_pi_I_ne_zero]
  rw [neg_neg, hn, hn, theta_term_neg, theta_term_pos]
  push_cast [oddLiftCoeff]
  ring

private theorem oddLift_qHas :
    QHas 8 oddLift (PowerSeries.map (Int.castRingHom ℂ) oddLiftSeries) := by
  intro z
  apply (sqOdd_injective.hasSum_iff ?_).mp
  · simpa [Function.comp_def, PowerSeries.coeff_map, oddLiftSeries,
      sqOdd_injective.extend_apply] using oddLift_hasSum z
  · intro n hn
    simp [PowerSeries.coeff_map, oddLiftSeries, Function.extend_apply' _ _ _ hn]

private theorem qParam_add (h : ℝ) (z w : ℂ) :
    qParam h (z + w) = qParam h z * qParam h w := by
  simp [qParam, mul_add, add_div, Complex.exp_add]

private theorem qParam_one_pow (m : ℕ) (hm : m ≠ 0) : qParam m 1 ^ m = 1 := by
  unfold qParam
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem sqOdd_mod (k : ℕ) : sqOdd k % 8 = 1 := by
  have he : Even (k * (k + 1)) := by
    rw [Nat.even_mul]
    simp only [Nat.even_iff]
    omega
  obtain ⟨a, ha⟩ := he
  have h : sqOdd k = 8 * a + 1 := by
    unfold sqOdd
    nlinarith
  rw [h]
  omega

private theorem oddLift_T (z : ℍ) : oddLift (T • z) = qParam 8 1 * oddLift z := by
  have hζ : qParam 8 1 ^ (8 : ℕ) = 1 := by
    simpa using qParam_one_pow 8 (by decide)
  have key (k : ℕ) : qParam 8 1 ^ sqOdd k = qParam 8 1 := by
    conv_lhs => rw [← Nat.mod_add_div (sqOdd k) 8, sqOdd_mod, pow_add, pow_mul, hζ, one_pow, pow_one, mul_one]
  refine (oddLift_hasSum (T • z)).unique (((oddLift_hasSum z).mul_left _).congr_fun fun k => ?_)
  rw [modular_T_smul, coe_vadd, ofReal_one, qParam_add, mul_pow, key]
  ring

private theorem oddLift_S (z : ℍ) :
    oddLift (S • z) = (-Complex.I * (-Complex.I * z) ^ (1 / 2 : ℂ) * z) * oddLift z := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  let z' : ℍ := S • z
  have hS : (z' : ℂ) = -1 / z := by
    simpa only [coe_mk, inv_neg, neg_div, one_div] using
      congrArg ((↑) : ℍ → ℂ) (modular_S_smul z)
  have hw : thetaShift z / z = thetaShift z' - 1 := by
    simp only [thetaShift, hS]
    field_simp
    ring
  have ht := jacobiTheta₂_add_left (thetaShift z' - 1) z'
  have ht' := jacobiTheta₂'_add_left (thetaShift z' - 1) z'
  rw [sub_add_cancel, theta_at_shift_zero] at ht
  rw [sub_add_cancel] at ht'
  have h := jacobiTheta₂'_functional_equation (thetaShift z) z
  rw [← hS, hw, ← ht, ← ht', mul_zero, sub_zero] at h
  have he : thetaPref z * exp (-π * Complex.I * thetaShift z ^ 2 / z) = Complex.I * thetaPref z' := by
    calc
      _ = exp (π / 2 * Complex.I + π * Complex.I * z' / 4) := by
        rw [thetaPref, ← Complex.exp_add, hS, thetaShift]
        congr 1
        field_simp
        ring
      _ = _ := by rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I, thetaPref]
  have hs : (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact not_and_of_not_left _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz)
  change oddLift z' = _
  unfold oddLift
  rw [h]
  rw [show thetaPref z *
    (1 / (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * exp (-π * Complex.I * thetaShift z ^ 2 / z) / z *
      jacobiTheta₂' (thetaShift z') z') =
    (thetaPref z * exp (-π * Complex.I * thetaShift z ^ 2 / z)) *
      jacobiTheta₂' (thetaShift z') z' /
      (((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) * z) by ring]
  rw [he]
  field_simp [hz, hs, Complex.two_pi_I_ne_zero]
  ring_nf
  simp [I_sq]

private def eighthLift : ℍ → ℂ := oddLift ^ 8

private theorem eighthLift_T : eighthLift ∣[(12 : ℤ)] T = eighthLift := by
  funext z
  rw [ModularForm.SL_slash_apply]
  have hd : denom (T : GL (Fin 2) ℝ) z = 1 := by
    change (↑((T 1 0 : ℤ) : ℝ) : ℂ) * z + ↑((T 1 1 : ℤ) : ℝ) = 1
    simp [ModularGroup.T]
  rw [hd, one_zpow, mul_one]
  change oddLift (T • z) ^ 8 = oddLift z ^ 8
  rw [oddLift_T, mul_pow, show qParam 8 1 ^ (8 : ℕ) = 1 by
    simpa using qParam_one_pow 8 (by decide), one_mul]

private theorem eighthLift_S : eighthLift ∣[(12 : ℤ)] S = eighthLift := by
  funext z
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
  change oddLift (S • z) ^ 8 * (z : ℂ) ^ (-(12 : ℤ)) = oddLift z ^ 8
  have h : (-Complex.I * (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * z) ^ (8 : ℕ) =
      (z : ℂ) ^ 12 := by
    rw [mul_pow, mul_pow, ← cpow_nat_mul]
    norm_num only [show (↑(8 : ℕ) : ℂ) * (1 / 2) = (4 : ℂ) by norm_num, Complex.cpow_ofNat]
    have h4 : (-Complex.I : ℂ) ^ (4 : ℕ) = 1 := by
      rw [(show Even (4 : ℕ) by decide).neg_pow, I_pow_four]
    rw [mul_pow, h4, show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4, one_pow]
    ring
  rw [oddLift_S, mul_pow, h, zpow_neg, mul_right_comm]
  change (z : ℂ) ^ (12 : ℕ) * ((z : ℂ) ^ (12 : ℕ))⁻¹ * oddLift z ^ 8 = _
  rw [mul_inv_cancel₀ (pow_ne_zero _ z.ne_zero), one_mul]


private def tailSeries {A : Type*} [Semiring A] (F : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => F.coeff (n + 1)

private theorem X_mul_tailSeries {A : Type*} [Semiring A] (F : PowerSeries A)
    (h : F.coeff 0 = 0) : PowerSeries.X * tailSeries F = F := by
  ext n
  cases n with
  | zero => simp [h, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n => simp [PowerSeries.coeff_succ_X_mul, tailSeries]

private def nthSeries {A : Type*} [Semiring A] (m : ℕ) (F : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => F.coeff (m * n)

private def eighthMF : ModularForm 𝒮ℒ 12 :=
  levelOne (h := 8) (by norm_num) (by simpa only [eighthLift, map_pow] using oddLift_qHas.pow 8)
    eighthLift_S eighthLift_T

/- Take the coefficients of the eighth power in the width-one parameter. -/
private def discZ : PowerSeries ℤ := nthSeries 8 (oddLiftSeries ^ 8)

private theorem discZ_eighth : discZ.map (Int.castRingHom ℂ) = qExpansion 1 eighthMF := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [discZ, nthSeries, PowerSeries.coeff_mk]
  rw [← PowerSeries.coeff_map]
  exact QHas.coeff_qExpansion_of_width 12 eighthMF (m := 8) (by decide) (by
    change QHas 8 (oddLift ^ 8) _
    simpa only [map_pow] using oddLift_qHas.pow 8) n

private theorem oddLiftSeries_coeff_zero : oddLiftSeries.coeff 0 = 0 := by
  simp only [oddLiftSeries, PowerSeries.coeff_mk]
  rw [Function.extend_apply' _ _ _ (show (0 : ℕ) ∉ Set.range sqOdd from ?_)]
  · rfl
  · rintro ⟨n, hn⟩
    have hh : 0 < sqOdd n := by unfold sqOdd; positivity
    omega

private theorem oddLiftSeries_coeff_one : oddLiftSeries.coeff 1 = 1 := by
  simp only [oddLiftSeries, PowerSeries.coeff_mk]
  change extend sqOdd oddLiftCoeff 0 (sqOdd 0) = 1
  rw [sqOdd_injective.extend_apply]
  rfl

private theorem discZ_coeff_zero : discZ.coeff 0 = 0 := by
  simp only [discZ, nthSeries, PowerSeries.coeff_mk, mul_zero]
  have h := oddLiftSeries_coeff_zero
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h ⊢
  rw [map_pow, h, zero_pow (by decide)]

private theorem discZ_coeff_one : discZ.coeff 1 = 1 := by
  simp only [discZ, nthSeries, PowerSeries.coeff_mk, mul_one]
  rw [← X_mul_tailSeries oddLiftSeries oddLiftSeries_coeff_zero, mul_pow]
  change PowerSeries.coeff (0 + 8) _ = _
  rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [tailSeries, oddLiftSeries_coeff_one]

private theorem eighthMF_eq_discriminant :
    (eighthMF : ℍ → ℂ) = ModularForm.discriminant := by
  have h0 : (qExpansion 1 eighthMF).coeff 0 = 0 := by
    rw [← discZ_eighth, PowerSeries.coeff_map, discZ_coeff_zero, map_zero]
  let f := eighthMF.toCuspForm h0
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve f
  have hfun : (eighthMF : ℍ → ℂ) = c • CuspForm.discriminant := by
    funext z
    have h := DFunLike.congr_fun hc.symm z
    simpa only [f, ModularForm.toCuspForm_apply, smul_apply, Pi.smul_apply] using h
  have h1 : (qExpansion 1 eighthMF).coeff 1 = 1 := by
    rw [← discZ_eighth, PowerSeries.coeff_map, discZ_coeff_one, map_one]
  rw [hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    CuspForm.coe_discriminant, ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul, mul_one] at h1
  simpa [h1] using hfun

private theorem discZ_qExpansion :
    discZ.map (Int.castRingHom ℂ) = qExpansion 1 ModularForm.discriminant :=
  discZ_eighth.trans (congrArg (qExpansion 1) eighthMF_eq_discriminant)

private noncomputable def oddSquareSeries : PowerSeries (ZMod 2) := by
  classical
  exact PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0

private theorem mem_range_sqOdd (n : ℕ) : n ∈ Set.range sqOdd ↔ Odd n ∧ IsSquare n := by
  constructor
  · rintro ⟨k, rfl⟩
    have h : Odd (2 * k + 1) := ⟨k, by omega⟩
    exact ⟨by simp [sqOdd, pow_two, h], ⟨2 * k + 1, by simp [sqOdd, pow_two]⟩⟩
  · rintro ⟨hn, a, rfl⟩
    obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hn).1
    exact ⟨k, by rw [sqOdd, pow_two, hk]⟩

private theorem oddLiftSeries_mod_two :
    oddLiftSeries.map (Int.castRingHom (ZMod 2)) = oddSquareSeries := by
  classical
  ext n
  rw [PowerSeries.coeff_map]
  simp only [oddLiftSeries, oddSquareSeries, PowerSeries.coeff_mk]
  change ((extend sqOdd oddLiftCoeff 0 n : ℤ) : ZMod 2) =
    if Odd n ∧ IsSquare n then 1 else 0
  by_cases hn : n ∈ Set.range sqOdd
  · obtain ⟨k, rfl⟩ := hn
    rw [if_pos ((mem_range_sqOdd _).mp (Set.mem_range_self k)), sqOdd_injective.extend_apply]
    have h : Odd (2 * k + 1) := ⟨k, by omega⟩
    simp only [oddLiftCoeff, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Int.cast_ofNat, Int.cast_natCast]
    exact_mod_cast h.natCast_zmod_two
  · rw [if_neg (fun h => hn ((mem_range_sqOdd _).mpr h)), Function.extend_apply' _ _ _ hn, Pi.zero_apply, Int.cast_zero]

private theorem expand_eight_mod_two (F : PowerSeries (ZMod 2)) :
    F.expand 8 (by decide) = F ^ 8 := by
  have h (A : PowerSeries (ZMod 2)) : A.expand 2 (by decide) = A ^ 2 := by
    have h' := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := A)
    rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h'
    exact h' 
  change F.expand (2 * (2 * 2)) (by decide) = _
  rw [PowerSeries.expand_mul 2 (by decide) (2 * 2) (by decide),
    PowerSeries.expand_mul 2 (by decide) 2 (by decide), h, h, h, ← pow_mul, ← pow_mul]

private theorem discZ_mod_two : discZ.map (Int.castRingHom (ZMod 2)) = oddSquareSeries := by
  have h : (oddLiftSeries ^ 8).map (Int.castRingHom (ZMod 2)) =
      oddSquareSeries.expand 8 (by decide) := by
    rw [map_pow, oddLiftSeries_mod_two, expand_eight_mod_two]
  ext n
  have he := congrArg (PowerSeries.coeff (8 * n)) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul] at he
  simpa only [PowerSeries.coeff_map, discZ, nthSeries, PowerSeries.coeff_mk] using he


open scoped Matrix

/- The determinant-p matrices, with the diagonal branch indexed by none. -/
private def isogMatrix (p : ℕ) : Option (ZMod p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(p : ℤ), 0; 0, 1]
  | some b => !![1, (b.val : ℤ); 0, (p : ℤ)]

private theorem isogMatrix_det (p : ℕ) (b : Option (ZMod p)) :
    (isogMatrix p b).det = p := by
  cases b <;> simp [isogMatrix, Matrix.det_fin_two]

private def isogGL (p : ℕ) (hp : p ≠ 0) (b : Option (ZMod p)) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((isogMatrix p b).map (Int.castRingHom ℝ)) (by
    change ((Int.castRingHom ℝ).mapMatrix (isogMatrix p b)).det ≠ 0
    rw [← RingHom.map_det, isogMatrix_det]
    change ((p : ℤ) : ℝ) ≠ 0
    exact_mod_cast hp)

private theorem isogGL_det (p : ℕ) (hp : p ≠ 0) (b : Option (ZMod p)) :
    (isogGL p hp b).det.val = (p : ℝ) := by
  change ((Int.castRingHom ℝ).mapMatrix (isogMatrix p b)).det = _
  rw [← RingHom.map_det, isogMatrix_det]
  simp

private def tIndex (p : ℕ) : Equiv.Perm (Option (ZMod p)) :=
  Equiv.optionCongr (Equiv.addRight (1 : ZMod p))

private def sIndexFun (p : ℕ) [Fact p.Prime] : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some b => if b = 0 then none else some (-b⁻¹)

private def sIndex (p : ℕ) [Fact p.Prime] : Equiv.Perm (Option (ZMod p)) :=
  Function.Involutive.toPerm (sIndexFun p) (by
    rintro (_ | b)
    · simp [sIndexFun]
    · by_cases h : b = 0 <;> simp [sIndexFun, h])

private theorem isog_factor_T (p : ℕ) [NeZero p] (b : Option (ZMod p)) :
    ∃ γ : SL(2, ℤ), isogMatrix p b * (T : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * isogMatrix p (tIndex p b) := by
  cases b with
  | none =>
    refine ⟨⟨!![1, (p : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
      [tIndex, isogMatrix, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.T]
  | some b =>
    let c := b + 1
    have hcast : (((b.val : ℤ) + 1 - (c.val : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      simp [c]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
    have he : tIndex p (some b) = some c := rfl
    rw [he]
    refine ⟨⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
      [isogMatrix, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.T, -ZMod.natCast_val]
    linear_combination hk

private theorem isog_factor_S (p : ℕ) [Fact p.Prime] (b : Option (ZMod p)) :
    ∃ γ : SL(2, ℤ), isogMatrix p b * (S : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * isogMatrix p (sIndex p b) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  cases b with
  | none =>
    refine ⟨S, ?_⟩
    change _ = _ * isogMatrix p (some 0)
    ext i j
    fin_cases i <;> fin_cases j <;> simp
      [isogMatrix, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S]
  | some b =>
    by_cases h : b = 0
    · subst b
      refine ⟨S, ?_⟩
      have he : sIndex p (some 0) = none := by change sIndexFun p (some 0) = _; simp [sIndexFun]
      rw [he]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
        [isogMatrix, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S]
    · let c := -b⁻¹
      have hcast : (((-1 : ℤ) - (b.val : ℤ) * (c.val : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast
        simp [c, h]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
      have he : sIndex p (some b) = some c := by change sIndexFun p (some b) = _; simp [sIndexFun, h, c]
      rw [he]
      refine ⟨⟨!![(b.val : ℤ), k; (p : ℤ), -(c.val : ℤ)], ?_⟩, ?_⟩
      · rw [Matrix.det_fin_two]
        change (b.val : ℤ) * -(c.val : ℤ) - k * (p : ℤ) = 1
        linear_combination hk
      · ext i j
        fin_cases i <;> fin_cases j <;> simp
          [isogMatrix, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S,
            mul_comm (p : ℤ) (c.val : ℤ), -ZMod.natCast_val]
        linear_combination hk

private theorem isogGL_mul_eq {p : ℕ} {hp : p ≠ 0} {a b : Option (ZMod p)} {g γ : SL(2, ℤ)}
    (h : isogMatrix p a * (g : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * isogMatrix p b) :
    isogGL p hp a * (g : GL (Fin 2) ℝ) = (γ : GL (Fin 2) ℝ) * isogGL p hp b := by
  apply Units.ext
  let f := Int.castRingHom ℝ
  change (isogMatrix p a).map f * (g : Matrix (Fin 2) (Fin 2) ℤ).map f =
    (γ : Matrix (Fin 2) (Fin 2) ℤ).map f * (isogMatrix p b).map f
  simpa only [Matrix.map_mul (f := f)] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M.map f) h

private def isogRoot (p : ℕ) (hp : p ≠ 0) (b : Option (ZMod p)) : ℍ → ℂ :=
  (p : ℂ) • (ModularForm.discriminant ∣[(12 : ℤ)] isogGL p hp b)

private theorem isogRoot_slash {p : ℕ} {hp : p ≠ 0} {a b : Option (ZMod p)} {g γ : SL(2, ℤ)}
    (h : isogMatrix p a * (g : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * isogMatrix p b) :
    (isogRoot p hp a) ∣[(12 : ℤ)] g = isogRoot p hp b := by
  unfold isogRoot
  rw [ModularForm.SL_smul_slash, ModularForm.SL_slash, ← SlashAction.slash_mul,
    isogGL_mul_eq (hp := hp) h, SlashAction.slash_mul, ← ModularForm.SL_slash]
  rw [show ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant from
    CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩]

private theorem isogRoot_none (p : ℕ) (hp : p ≠ 0) (z : ℍ) :
    isogRoot p hp none z = (p : ℂ) ^ (12 : ℕ) * ModularForm.discriminant (isogGL p hp none • z) := by
  have hden : denom (isogGL p hp none) z = 1 := by
    change (↑((0 : ℤ) : ℝ) : ℂ) * z + ↑((1 : ℤ) : ℝ) = 1
    simp
  unfold isogRoot
  rw [Pi.smul_apply, ModularForm.slash_apply, isogGL_det, hden, one_zpow, mul_one]
  have hpos : (0 : ℝ) < p := by positivity
  simp only [UpperHalfPlane.σ, isogGL_det, hpos, if_pos, ContinuousAlgEquiv.refl_apply, abs_of_pos hpos,
    smul_eq_mul, Complex.ofReal_natCast]
  norm_num
  ring

private theorem isogRoot_some (p : ℕ) (hp : p ≠ 0) (b : ZMod p) (z : ℍ) :
    isogRoot p hp (some b) z = ModularForm.discriminant (isogGL p hp (some b) • z) := by
  have hden : denom (isogGL p hp (some b)) z = p := by
    change (↑((0 : ℤ) : ℝ) : ℂ) * z + ↑((p : ℤ) : ℝ) = p
    simp
  unfold isogRoot
  rw [Pi.smul_apply, ModularForm.slash_apply, isogGL_det, hden]
  have hpos : (0 : ℝ) < p := by positivity
  simp only [UpperHalfPlane.σ, isogGL_det, hpos, if_pos, ContinuousAlgEquiv.refl_apply, abs_of_pos hpos,
    smul_eq_mul, Complex.ofReal_natCast]
  norm_num
  field_simp

private theorem coe_isogGL_none (p : ℕ) (hp : p ≠ 0) (z : ℍ) :
    (↑(isogGL p hp none • z : ℍ) : ℂ) = p * z := by
  rw [coe_smul_of_det_pos (by rw [isogGL_det]; positivity)]
  change ((↑((p : ℤ) : ℝ) : ℂ) * z + ↑((0 : ℤ) : ℝ)) /
    ((↑((0 : ℤ) : ℝ) : ℂ) * z + ↑((1 : ℤ) : ℝ)) = _
  simp

private theorem coe_isogGL_some (p : ℕ) (hp : p ≠ 0) (b : ZMod p) (z : ℍ) :
    (↑(isogGL p hp (some b) • z : ℍ) : ℂ) = (z + (b.val : ℂ)) / p := by
  rw [coe_smul_of_det_pos (by rw [isogGL_det]; positivity)]
  change ((↑((1 : ℤ) : ℝ) : ℂ) * z + ↑((b.val : ℤ) : ℝ)) /
    ((↑((0 : ℤ) : ℝ) : ℂ) * z + ↑((p : ℤ) : ℝ)) = _
  simp


open Polynomial

private abbrev complexSeries : PowerSeries ℤ →+* PowerSeries ℂ :=
  PowerSeries.map (Int.castRingHom ℂ)

private abbrev binarySeries : PowerSeries ℤ →+* PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2))

private theorem complexSeries_injective : Injective complexSeries :=
  PowerSeries.map_injective _ Int.cast_injective


private def resClass (p j : ℕ) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n % p = j then F.coeff n else 0

private def isogRootZ (p : ℕ) (hp : p ≠ 0) : PowerSeries ℤ :=
  PowerSeries.C ((p : ℤ) ^ (12 : ℕ)) * discZ.expand (p * p) (mul_ne_zero hp hp)

private def isogRootSeries (p : ℕ) (hp : p ≠ 0) : Option (ZMod p) → PowerSeries ℂ
  | none => complexSeries (isogRootZ p hp)
  | some b => PowerSeries.rescale (qParam p 1 ^ b.val) (complexSeries discZ)

private theorem isogRoot_qHas (p : ℕ) (hp : p ≠ 0) (b : Option (ZMod p)) :
    QHas p (isogRoot p hp b) (isogRootSeries p hp b) := by
  have hD (z : ℍ) :
      HasSum (fun n => (complexSeries discZ).coeff n * qParam 1 z ^ n)
        (ModularForm.discriminant z) := by
    rw [discZ_qExpansion]
    exact ModularForm.hasSum_qExpansion (f := CuspForm.discriminant)
      one_pos one_mem_strictPeriods_SL z
  cases b with
  | none =>
    have hq : QHas p (fun z => ModularForm.discriminant (isogGL p hp none • z))
        ((complexSeries discZ).expand (p * p) (mul_ne_zero hp hp)) := by
      intro z
      have hq : qParam 1 (↑(isogGL p hp none • z : ℍ)) = qParam p z ^ (p * p) := by
        rw [coe_isogGL_none]
        unfold qParam
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        field_simp
      have hi : Injective (fun n : ℕ => (p * p) * n) := fun a b h =>
        Nat.eq_of_mul_eq_mul_left (by positivity) h
      apply (hi.hasSum_iff fun n hn => ?_).mp
      · simpa only [Function.comp_def, PowerSeries.coeff_expand_mul, hq, ← pow_mul] using
          hD (isogGL p hp none • z)
      · rw [PowerSeries.coeff_expand_of_not_dvd, zero_mul]
        simpa [Set.mem_range, dvd_def, eq_comm] using hn
    have he := (QHas.C (p : ℝ) ((p : ℂ) ^ (12 : ℕ))).mul hq
    have hf : (isogRoot p hp none) =
        (fun _ : ℍ => (p : ℂ) ^ (12 : ℕ)) * (fun z => ModularForm.discriminant (isogGL p hp none • z)) :=
      funext fun z => isogRoot_none p hp z
    simpa only [hf, isogRootSeries, isogRootZ, map_mul, PowerSeries.map_C, map_pow, map_natCast,
      PowerSeries.map_expand] using he
  | some b =>
    intro z
    rw [isogRoot_some]
    have hq : qParam 1 (↑(isogGL p hp (some b) • z : ℍ)) =
        qParam p z * qParam p 1 ^ b.val := by
      rw [coe_isogGL_some]
      unfold qParam
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
    refine (hD (isogGL p hp (some b) • z)).congr_fun fun n => ?_
    rw [isogRootSeries, PowerSeries.coeff_rescale, hq, mul_pow]
    ring

/- The inner polynomial variable records a branch value; the outer one records
   the phase. At a p-th root of unity the phase depends only on the residue class. -/
private def resPoly (p : ℕ) : Polynomial (Polynomial (PowerSeries ℤ)) :=
  C X - ∑ j ∈ range p, monomial j (C (resClass p j discZ))

private def isogPolyZ (p : ℕ) (hp : p ≠ 0) : Polynomial (PowerSeries ℤ) :=
  (X - C (isogRootZ p hp)) *
    (X ^ p - 1 : Polynomial (Polynomial (PowerSeries ℤ))).resultant (resPoly p) p p

private theorem qParam_primitive (p : ℕ) (hp : p ≠ 0) :
    IsPrimitiveRoot (qParam p 1) p := by
  simpa [qParam] using Complex.isPrimitiveRoot_exp p hp

private theorem pow_mod_qParam (p : ℕ) (hp : p ≠ 0) (b n : ℕ) :
    (qParam p 1 ^ b) ^ (n % p) = (qParam p 1 ^ b) ^ n := by
  have h : (qParam p 1 ^ b) ^ p = 1 := by
    rw [← pow_mul, mul_comm b, pow_mul, (qParam_primitive p hp).pow_eq_one, one_pow]
  conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, h, one_pow, mul_one]

private theorem resClass_sum (p : ℕ) (hp : p ≠ 0) (i : ℕ) :
    (∑ j ∈ range p, complexSeries (resClass p j discZ) *
      (PowerSeries.C (qParam p 1 ^ i)) ^ j) =
      PowerSeries.rescale (qParam p 1 ^ i) (complexSeries discZ) := by
  ext n
  simp only [map_sum, PowerSeries.coeff_rescale, ← map_pow (PowerSeries.C (R := ℂ)),
    mul_comm (complexSeries _), PowerSeries.coeff_C_mul, PowerSeries.coeff_map, resClass, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single_of_mem (n % p) (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)))]
  · rw [pow_mod_qParam p hp]
    simp
  · intro j hj hne
    simp [if_neg (Ne.symm hne)]

private def complexConstPoly : ℂ →+* Polynomial (PowerSeries ℂ) :=
  (C (R := PowerSeries ℂ)).comp PowerSeries.C

private theorem resPoly_eval (p : ℕ) (hp : p ≠ 0) (i : ℕ) :
    ((resPoly p).map (Polynomial.mapRingHom complexSeries)).eval
      (complexConstPoly (qParam p 1 ^ i)) =
    X - C (PowerSeries.rescale (qParam p 1 ^ i) (complexSeries discZ)) := by
  unfold resPoly
  rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C]
  rw [show (Polynomial.mapRingHom complexSeries) (X : Polynomial (PowerSeries ℤ)) = X from
    Polynomial.map_X _]
  change X - ((Polynomial.mapRingHom (Polynomial.mapRingHom complexSeries))
      (∑ j ∈ range p, monomial j (C (resClass p j discZ)))).eval _ = _
  rw [map_sum, Polynomial.eval_finsetSum]
  congr 1
  rw [← resClass_sum p hp i, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change ((monomial j (C (resClass p j discZ))).map (Polynomial.mapRingHom complexSeries)).eval _ = _
  rw [Polynomial.map_monomial, Polynomial.eval_monomial]
  change (C (resClass p j discZ)).map complexSeries * (C (PowerSeries.C (qParam p 1 ^ i))) ^ j = _
  simp only [Polynomial.map_C, map_mul, map_pow]

private theorem resPoly_degree (p : ℕ) :
    ((resPoly p).map (Polynomial.mapRingHom complexSeries)).natDegree ≤ p := by
  apply Polynomial.natDegree_map_le.trans
  apply (Polynomial.natDegree_sub_le _ _).trans
  simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt (Finset.mem_range.mp hi))

private theorem root_of_unity_poly (p : ℕ) (hp : p ≠ 0) :
    (X ^ p - 1 : ℂ[X]) = ∏ i ∈ range p, (X - C (qParam p 1 ^ i)) := by
  classical
  rw [Polynomial.X_pow_sub_one_eq_prod (Nat.pos_of_ne_zero hp) (qParam_primitive p hp)]
  unfold Polynomial.nthRootsFinset
  rw [← Multiset.toFinset_eq ((qParam_primitive p hp).nthRoots_one_nodup)]
  simp only [Finset.prod_mk]
  rw [(qParam_primitive p hp).nthRoots_eq (α := 1) (one_pow p)]
  simp only [mul_one, Multiset.map_map, Function.comp_def]
  rfl

private theorem isogPolyZ_map (p : ℕ) [NeZero p] (hp : p ≠ 0) :
    (isogPolyZ p hp).map complexSeries =
      ∏ b : Option (ZMod p), (X - C (isogRootSeries p hp b)) := by
  let g := (resPoly p).map (Polynomial.mapRingHom complexSeries)
  have hdeg : g.natDegree ≤ p := resPoly_degree p
  have hsplit : (X ^ p - 1 : Polynomial (Polynomial (PowerSeries ℂ))) =
      ∏ i ∈ range p, (X - C (complexConstPoly (qParam p 1 ^ i))) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_prod, Polynomial.map_C] using
      congrArg (Polynomial.map complexConstPoly) (root_of_unity_poly p hp)
  have hnd : (X ^ p - 1 : Polynomial (Polynomial (PowerSeries ℂ))).natDegree = p := by
    simpa using (Polynomial.natDegree_X_pow_sub_C (R := Polynomial (PowerSeries ℂ)) (n := p) (r := 1))
  have hprod :
      (X ^ p - 1 : Polynomial (Polynomial (PowerSeries ℂ))).resultant g p p =
      ∏ i ∈ range p, (X - C (PowerSeries.rescale (qParam p 1 ^ i) (complexSeries discZ))) := by
    have hnd' : (∏ i ∈ range p, (X - C (complexConstPoly (qParam p 1 ^ i)))).natDegree = p :=
      (congrArg Polynomial.natDegree hsplit).symm.trans hnd
    have he := Polynomial.resultant_prod_left (range p)
      (fun i => X - C (complexConstPoly (qParam p 1 ^ i))) g p (by
        simp only [(Polynomial.monic_X_sub_C _).leadingCoeff, Finset.prod_const_one]
        exact one_ne_zero) hdeg
    rw [hnd'] at he
    rw [hsplit, he]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hdeg,
      resPoly_eval p hp]
  unfold isogPolyZ
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  change _ * (Polynomial.mapRingHom complexSeries)
    ((X ^ p - 1 : Polynomial (Polynomial (PowerSeries ℤ))).resultant (resPoly p) p p) = _
  rw [← Polynomial.resultant_map_map _ _ _ _ (Polynomial.mapRingHom complexSeries)]
  have hmap : (X ^ p - 1 : Polynomial (Polynomial (PowerSeries ℤ))).map
      (Polynomial.mapRingHom complexSeries) = X ^ p - 1 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rw [hmap, hprod, Fintype.prod_option]
  congr 1
  rw [← (ZMod.finEquiv p).toEquiv.prod_comp]
  have hval (i : Fin p) : ((ZMod.finEquiv p).toEquiv i).val = (i : ℕ) := by
    cases p with
    | zero => exact (hp rfl).elim
    | succ p => rfl
  simp_rw [isogRootSeries, hval]
  exact (Fin.prod_univ_eq_prod_range
    (fun i : ℕ => X - C (PowerSeries.rescale (qParam p 1 ^ i) (complexSeries discZ))) p).symm

private theorem isogPolyZ_monic (p : ℕ) [NeZero p] (hp : p ≠ 0) :
    (isogPolyZ p hp).Monic := by
  apply Polynomial.monic_of_injective complexSeries_injective
  rw [isogPolyZ_map]
  exact Polynomial.monic_prod_X_sub_C _ _

private theorem isogPolyZ_natDegree (p : ℕ) [NeZero p] (hp : p ≠ 0) :
    (isogPolyZ p hp).natDegree = Fintype.card (Option (ZMod p)) := by
  rw [← Polynomial.natDegree_map_eq_of_injective complexSeries_injective, isogPolyZ_map,
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
  simp

private theorem isogPolyZ_root (p : ℕ) (hp : p ≠ 0) :
    (isogPolyZ p hp).eval (isogRootZ p hp) = 0 := by
  simp [isogPolyZ]


private theorem QHas.sum {ι : Type*} {h : ℝ} {f : ι → ℍ → ℂ} {A : ι → PowerSeries ℂ}
    (s : Finset ι) (H : ∀ b ∈ s, QHas h (f b) (A b)) :
    QHas h (∑ b ∈ s, f b) (∑ b ∈ s, A b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QHas.zero h
  | insert b s hb ih =>
    simpa only [Finset.sum_insert hb] using
      (H b (Finset.mem_insert_self _ _)).add (ih (fun a ha => H a (Finset.mem_insert_of_mem ha)))

private theorem QHas.prod {ι : Type*} {h : ℝ} {f : ι → ℍ → ℂ} {A : ι → PowerSeries ℂ}
    (s : Finset ι) (H : ∀ b ∈ s, QHas h (f b) (A b)) :
    QHas h (∏ b ∈ s, f b) (∏ b ∈ s, A b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QHas.one h
  | insert b s hb ih =>
    simpa only [Finset.prod_insert hb] using
      (H b (Finset.mem_insert_self _ _)).mul (ih (fun a ha => H a (Finset.mem_insert_of_mem ha)))

private theorem prod_X_sub_C_coeff_univ {R ι : Type*} [CommRing R] [Fintype ι]
    (a : ι → R) {i : ℕ} (hi : i ≤ Fintype.card ι) :
    (∏ b, (X - C (a b))).coeff i =
      ∑ s ∈ (univ : Finset ι).powersetCard (Fintype.card ι - i), ∏ b ∈ s, -a b := by
  simpa only [sub_eq_add_neg, map_neg, Finset.card_univ] using
    Finset.prod_X_add_C_coeff (univ : Finset ι) (fun b => -a b) (k := i) (by simpa using hi)

private def isogCoeffFun (p : ℕ) [NeZero p] (hp : p ≠ 0) (r : ℕ) : ℍ → ℂ :=
  ∑ s ∈ (univ : Finset (Option (ZMod p))).powersetCard r, ∏ b ∈ s, -isogRoot p hp b

private theorem isogCoeff_qHas (p : ℕ) [NeZero p] (hp : p ≠ 0) {i : ℕ}
    (hi : i ≤ Fintype.card (Option (ZMod p))) :
    QHas p (isogCoeffFun p hp (Fintype.card (Option (ZMod p)) - i))
      (complexSeries ((isogPolyZ p hp).coeff i)) := by
  rw [← Polynomial.coeff_map, isogPolyZ_map, prod_X_sub_C_coeff_univ _ hi]
  exact QHas.sum _ fun s _ => QHas.prod s fun b _ => (isogRoot_qHas p hp b).neg

private theorem SL_prod_slash {ι : Type*} (s : Finset ι) (k : ℤ) (g : SL(2, ℤ))
    (f : ι → ℍ → ℂ) :
    (∏ b ∈ s, f b) ∣[(s.card : ℤ) * k] g = ∏ b ∈ s, (f b ∣[k] g) := by
  rw [ModularForm.SL_slash, mul_comm, ModularForm.prod_slash]
  simp [ModularForm.SL_slash]

private theorem isogCoeffFun_slash (p : ℕ) [NeZero p] (hp : p ≠ 0) (r : ℕ)
    (g : SL(2, ℤ)) (σ : Equiv.Perm (Option (ZMod p)))
    (hg : ∀ b, isogRoot p hp b ∣[(12 : ℤ)] g = isogRoot p hp (σ b)) :
    isogCoeffFun p hp r ∣[(r : ℤ) * 12] g = isogCoeffFun p hp r := by
  classical
  let U := (univ : Finset (Option (ZMod p)))
  unfold isogCoeffFun
  rw [SlashAction.sum_slash]
  calc
    _ = ∑ s ∈ U.powersetCard r, ∏ b ∈ s, - isogRoot p hp (σ b) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hr : s.card = r := (Finset.mem_powersetCard.mp hs).2
      rw [← hr, SL_prod_slash]
      simp only [SlashAction.neg_slash, hg]
    _ = ∑ s ∈ (U.powersetCard r).map (Finset.mapEmbedding σ.toEmbedding).toEmbedding,
        ∏ b ∈ s, -isogRoot p hp b := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro s _
      change _ = ∏ b ∈ s.map σ.toEmbedding, -isogRoot p hp b
      rw [Finset.prod_map]
      rfl
    _ = _ := by rw [← Finset.powersetCard_map, Finset.map_univ_equiv]

/- A product of r branches has weight 12r. Permuting the r-element subsets
   of branches makes their sum invariant under both generators. -/
private def isogCoeffMF (p : ℕ) [NeZero p] [Fact p.Prime] (hp : p ≠ 0) {i : ℕ}
    (hi : i ≤ Fintype.card (Option (ZMod p))) :
    ModularForm 𝒮ℒ ((↑(Fintype.card (Option (ZMod p)) - i) : ℤ) * 12) :=
  levelOne (by positivity) (isogCoeff_qHas p hp hi)
    (isogCoeffFun_slash p hp _ S (sIndex p) fun b => by
      obtain ⟨γ, hγ⟩ := isog_factor_S p b
      exact isogRoot_slash (γ := γ) hγ)
    (isogCoeffFun_slash p hp _ T (tIndex p) fun b => by
      obtain ⟨γ, hγ⟩ := isog_factor_T p b
      exact isogRoot_slash (γ := γ) hγ)


private def eFourZ : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

private theorem eFourZ_coeff_zero : eFourZ.coeff 0 = 1 := by simp [eFourZ]

private theorem eFourZ_qExpansion : complexSeries eFourZ = qExpansion 1 ModularForm.E₄ := by
  ext n
  rw [PowerSeries.coeff_map, EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩]
  simp only [eFourZ, PowerSeries.coeff_mk, show _root_.bernoulli 4 = -1 / 30 by decide +kernel]
  split_ifs <;> push_cast <;> norm_num

private theorem eFourZ_mod_two : binarySeries eFourZ = 1 := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_one]
  simp only [eFourZ, PowerSeries.coeff_mk]
  split_ifs <;> simp [show (240 : ZMod 2) = 0 by decide]

private theorem division_by_discriminant (F : PowerSeries ℤ) (g : PowerSeries ℂ)
    (h0 : F.coeff 0 = 0) (h : complexSeries F = complexSeries discZ * g) :
    ∃ G : PowerSeries ℤ, complexSeries G = g := by
  have ht : IsUnit (tailSeries discZ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [tailSeries, discZ_coeff_one]
  obtain ⟨u, hu⟩ := ht
  have hfX : PowerSeries.X * complexSeries (tailSeries F) = complexSeries F := by
    simpa only [map_mul, PowerSeries.map_X] using congrArg complexSeries (X_mul_tailSeries F h0)
  have hdX : PowerSeries.X * complexSeries (tailSeries discZ) = complexSeries discZ := by
    simpa only [map_mul, PowerSeries.map_X] using
      congrArg complexSeries (X_mul_tailSeries discZ discZ_coeff_zero)
  have hx : complexSeries (tailSeries F) = complexSeries (tailSeries discZ) * g := by
    apply mul_left_cancel₀ PowerSeries.X_ne_zero
    rwa [← mul_assoc, hfX, hdX]
  refine ⟨(↑u⁻¹ : PowerSeries ℤ) * tailSeries F, ?_⟩
  rw [map_mul, hx, ← hu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/- Remove the constant term with a power of E₄, then divide by Δ. The quotient
   has integral coefficients because Δ/q has constant coefficient one. -/
private theorem levelOne_mod_two (k : ℕ) (f : ModularForm 𝒮ℒ ((k : ℤ) * 12))
    (F : PowerSeries ℤ) (hF : complexSeries F = qExpansion 1 f) :
    ∃ P : Polynomial (ZMod 2), binarySeries F = aeval oddSquareSeries P := by
  induction k generalizing F with
  | zero =>
    let g := f.mcast (by simp : (↑(0 : ℕ) : ℤ) * 12 = 0)
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const g
    have he : complexSeries F = PowerSeries.C c := by
      have hq := QHas.eq_qExpansion g one_pos one_mem_strictPeriods_SL (by
        rw [hc]
        exact QHas.C 1 c)
      exact hF.trans hq.symm
    have h0 := congrArg (PowerSeries.coeff 0) he
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C, if_pos rfl] at h0
    have hF0 : F = PowerSeries.C (F.coeff 0) := by
      apply complexSeries_injective
      rw [he, PowerSeries.map_C, h0]
    refine ⟨C (Int.castRingHom (ZMod 2) (F.coeff 0)), ?_⟩
    nth_rw 1 [hF0]
    rw [PowerSeries.map_C, Polynomial.aeval_C]
    rfl
  | succ k ih =>
    let j := 3 * (k + 1)
    let E' : ModularForm 𝒮ℒ ((↑(k + 1) : ℤ) * 12) :=
      (ModularForm.E₄.pow j).mcast (by dsimp [j]; ring)
    have hE' : qExpansion 1 E' = complexSeries (eFourZ ^ j) := by
      rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        ← eFourZ_qExpansion, map_pow]
    let f' := f - (F.coeff 0 : ℂ) • E'
    let F' := F - PowerSeries.C (F.coeff 0) * eFourZ ^ j
    have hF' : complexSeries F' = qExpansion 1 f' := by
      unfold F' f'
      rw [map_sub, hF, map_mul, PowerSeries.map_C, ← hE',
        FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        PowerSeries.smul_eq_C_mul]
      rfl
    have h0 : F'.coeff 0 = 0 := by
      have he : eFourZ.constantCoeff = 1 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using eFourZ_coeff_zero
      simp [F', PowerSeries.coeff_zero_eq_constantCoeff, he]
    have hq0 : (qExpansion 1 f').coeff 0 = 0 := by
      rw [← hF', PowerSeries.coeff_map, h0, map_zero]
    let g := (CuspForm.discriminantEquiv (f'.toCuspForm hq0)).mcast
      (by push_cast; ring : (↑(k + 1) : ℤ) * 12 - 12 = (k : ℤ) * 12)
    have hD : complexSeries F' = complexSeries discZ * qExpansion 1 g := by
      rw [hF', discZ_qExpansion, ModularForm.qExpansion_eq_qExpansion_discriminant_mul f' hq0]
      rfl
    obtain ⟨G, hG⟩ := division_by_discriminant F' (qExpansion 1 g) h0 hD
    obtain ⟨P, hP⟩ := ih g G hG
    have hprod : F' = discZ * G := by
      apply complexSeries_injective
      rw [map_mul, hG, hD]
    have hdecomp : F = PowerSeries.C (F.coeff 0) * eFourZ ^ j + discZ * G := by
      unfold F' at hprod
      linear_combination hprod
    refine ⟨C (Int.castRingHom (ZMod 2) (F.coeff 0)) + X * P, ?_⟩
    nth_rw 1 [hdecomp]
    rw [map_add, map_mul, map_mul, PowerSeries.map_C, map_pow, eFourZ_mod_two, one_pow,
      mul_one, discZ_mod_two, hP, map_add, map_mul, aeval_X, aeval_C]
    rfl

private theorem levelOne_width_mod_two (k p : ℕ) (hp : p ≠ 0)
    (f : ModularForm 𝒮ℒ ((k : ℤ) * 12)) (F : PowerSeries ℤ)
    (hf : QHas p f (complexSeries F)) :
    ∃ P : Polynomial (ZMod 2), binarySeries F = (aeval oddSquareSeries P).expand p hp := by
  let G := nthSeries p F
  have hG : complexSeries G = qExpansion 1 f := by
    ext n
    have hn := hf.coeff_qExpansion_of_width _ f hp n
    simpa only [G, nthSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk] using hn
  have hF : F = G.expand p hp := by
    apply complexSeries_injective
    rw [hf.eq_expand_qExpansion f hp, PowerSeries.map_expand, hG]
  obtain ⟨P, hP⟩ := levelOne_mod_two k f G hG
  exact ⟨P, by rw [hF, PowerSeries.map_expand, hP]⟩

private theorem isogRootZ_mod_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    binarySeries (isogRootZ p hp.ne_zero) =
      (oddSquareSeries.expand p hp.ne_zero).expand p hp.ne_zero := by
  have hodd : ((p : ℕ) : ZMod 2) = 1 := (hp.eq_two_or_odd'.resolve_left hp2).natCast_zmod_two
  have hp' : (Int.castRingHom (ZMod 2)) (p : ℤ) = 1 := by rw [map_natCast, hodd]
  unfold isogRootZ
  simp only [map_mul, PowerSeries.map_C, map_pow, hp', one_pow, map_one, one_mul,
    PowerSeries.map_expand, discZ_mod_two]
  exact PowerSeries.expand_mul p hp.ne_zero p hp.ne_zero oddSquareSeries

private theorem oddSquare_moniceq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (aeval oddSquareSeries).toRingHom (oddSquareSeries.expand p hp.ne_zero) = 0 := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let F := isogPolyZ p hp.ne_zero
  let d := F.natDegree
  have hm : F.Monic := isogPolyZ_monic p hp.ne_zero
  have hd : d = Fintype.card (Option (ZMod p)) := isogPolyZ_natDegree p hp.ne_zero
  let e := (PowerSeries.expand p hp.ne_zero (R := ZMod 2)).toRingHom
  let f : Polynomial (ZMod 2) →+* PowerSeries (ZMod 2) := e.comp (aeval oddSquareSeries).toRingHom
  have hc (i : Fin (d + 1)) : ∃ C : Polynomial (ZMod 2), binarySeries (F.coeff i) = f C := by
    have hi : (i : ℕ) ≤ Fintype.card (Option (ZMod p)) := hd ▸ Nat.le_of_lt_succ i.isLt
    exact levelOne_width_mod_two _ p hp.ne_zero (isogCoeffMF p hp.ne_zero hi) _
      (isogCoeff_qHas p hp.ne_zero hi)
  choose c hc using hc
  let v (i : Fin (d + 1)) : Polynomial (ZMod 2) := if (i : ℕ) = d then 1 else c i
  let P := Polynomial.ofFn (d + 1) v
  have hM : P.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
    · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) v)
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt v (Nat.lt_succ_self d)]
      simp [v]
  have hmap : P.map f = F.map binarySeries := by
    apply Polynomial.ext
    intro i
    simp only [Polynomial.coeff_map]
    by_cases hi : i < d + 1
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt v hi]
      by_cases hit : i = d
      · have htop : F.coeff d = 1 := hm
        simp [v, hit, htop]
      · simpa [v, hit] using (hc ⟨i, hi⟩).symm
    · have hdi : F.natDegree < i := Nat.lt_of_succ_le (Nat.le_of_not_gt hi)
      rw [Polynomial.ofFn_coeff_eq_zero_of_ge v (Nat.le_of_not_gt hi),
        Polynomial.coeff_eq_zero_of_natDegree_lt hdi, map_zero, map_zero]
  have hroot : (F.map binarySeries).eval (e (oddSquareSeries.expand p hp.ne_zero)) = 0 := by
    change (F.map binarySeries).eval ((oddSquareSeries.expand p hp.ne_zero).expand p hp.ne_zero) = 0
    rw [← isogRootZ_mod_two p hp hp2, ← Polynomial.eval₂_eq_eval_map,
      Polynomial.eval₂_at_apply, isogPolyZ_root, map_zero]
  have he : Injective e := by
    intro A B h
    ext n
    change A.expand p hp.ne_zero = B.expand p hp.ne_zero at h
    have hn := congrArg (PowerSeries.coeff (p * n)) h
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
    exact hn
  refine ⟨P, hM, he ?_⟩
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_eq_eval_map, hmap, hroot, map_zero]

end OddSquareEquation

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H1 := by
  classical
  intro p hp hp2
  exact OddSquareEquation.oddSquare_moniceq p hp hp2
