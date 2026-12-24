import OMAStatements.S_mo_394468

-- Problem: mo-394468
-- Credit: @apullin

open OMA.S_mo_394468 Matrix
open scoped Matrix

namespace GreenKernel

variable {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)

lemma weightedForm (s : Fin m → ℂ) (w : Fin m → ℝ) :
    star s ⬝ᵥ ((U * diagonal (fun k => (w k : ℂ)) * Uᴴ) *ᵥ s) =
      ((∑ k, w k * Complex.normSq ((Uᴴ *ᵥ s) k) : ℝ) : ℂ) := by
  have h : star s ᵥ* U = star (Uᴴ *ᵥ s) := by simp [star_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.ofReal_mul,
    ← Complex.mul_conj]
  ring

lemma greenDiag (lam : Fin m → ℝ) :
    specGreen U lam = U * diagonal (fun k => ((-(lam k)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
  unfold specGreen
  congr 3
  funext k
  split <;> simp_all

lemma herm (lam : Fin m → ℝ) :
    (specGreen U lam)ᴴ = specGreen U lam := by
  rw [greenDiag]
  simp [Matrix.mul_assoc, Pi.star_def, Function.comp_def]

lemma periodicIdentity (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (hp : u 0 = u 1) :
    u 0 = (∫ t in (0 : ℝ)..1, u t) + ∫ t in (0 : ℝ)..1, green1D t * (-deriv (deriv u) t) := by
  have hd : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hg (x : ℝ) : HasDerivAt green1D (x - 1 / 2) x := by
    unfold green1D
    convert! (((hasDerivAt_id' x).pow 2).fun_sub (hasDerivAt_id' x)).div_const 2 using 1
    all_goals norm_num <;> ring
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 1) (u' := fun x => x - 1 / 2) (v' := deriv (deriv u))
    (fun x _ => hg x) (fun x _ => (hd.differentiable one_ne_zero x).hasDerivAt)
    ((continuous_id.sub continuous_const).intervalIntegrable _ _) ((hd.continuous_deriv le_rfl).intervalIntegrable _ _)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 1) (u' := fun _ => 1) (v' := deriv u)
    (fun x _ => (hasDerivAt_id' x).sub_const (1 / 2))
    (fun x _ => (hu.differentiable (by norm_num) x).hasDerivAt)
    (continuous_const.intervalIntegrable _ _) (hd.continuous.intervalIntegrable _ _)
  simp only [mul_neg, intervalIntegral.integral_neg, h₁, h₂, one_mul, hp]
  norm_num [green1D]
  <;> ring

lemma normForm (h : U * Uᴴ = 1) (s : Fin m → ℂ) :
    (star s ⬝ᵥ s).re = ∑ k, Complex.normSq ((Uᴴ *ᵥ s) k) := by
  simpa [h] using congrArg Complex.re (weightedForm U s (fun _ => 1))

lemma zeroMode (lam : Fin m → ℝ) (h : Uᴴ * U = 1) (s : Fin m → ℂ)
    (hs : specProj0 U lam *ᵥ s = 0) (k : Fin m) (hk : lam k = 0) :
    (Uᴴ *ᵥ s) k = 0 := by
  unfold specProj0 at hs
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hs
  have hz := congrArg (fun x => Uᴴ *ᵥ x) hs
  rw [mulVec_mulVec, h, one_mulVec, mulVec_zero] at hz
  simpa [mulVec_diagonal, hk] using congrFun hz k

lemma reconstruct (lam : Fin m → ℝ) (h : Uᴴ * U = 1) (h' : U * Uᴴ = 1)
    (u : Fin m → ℂ) :
    u = specProj0 U lam *ᵥ u - specGreen U lam *ᵥ (specLap U lam *ᵥ u) := by
  have hu : U *ᵥ (Uᴴ *ᵥ u) = u := by rw [mulVec_mulVec, h', one_mulVec]
  unfold specProj0 specGreen specLap
  simp only [← mulVec_mulVec]
  rw [mulVec_mulVec _ Uᴴ U, h, one_mulVec, ← mulVec_sub]
  refine hu.symm.trans (congrArg (fun v => U *ᵥ v) ?_)
  funext k
  simp only [Pi.sub_apply, mulVec_diagonal]
  by_cases hk : lam k = 0
  · simp [hk]
  · simp [hk, ← mul_assoc]

lemma greenSign (lam : Fin m → ℝ) (hl : ∀ k, 0 ≤ lam k) (s : Fin m → ℂ) :
    (star s ⬝ᵥ (specGreen U lam *ᵥ s)).re ≤ 0 ∧
    (star s ⬝ᵥ (specGreen U lam *ᵥ s)).im = 0 := by
  rw [greenDiag, weightedForm, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨Finset.sum_nonpos fun k _ => ?_, rfl⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (hl k)))
    (Complex.normSq_nonneg _)

lemma spectralBounds (lam : Fin m → ℝ) (h : Uᴴ * U = 1) (h' : U * Uᴴ = 1)
    (hl : ∀ k, 0 ≤ lam k) (s : Fin m → ℂ) (a b : ℝ)
    (hs : specProj0 U lam *ᵥ s = 0) (ha : 0 < a)
    (hb : ∀ k, 0 < lam k → a ≤ lam k ∧ lam k ≤ b) :
    -a⁻¹ * (star s ⬝ᵥ s).re ≤ (star s ⬝ᵥ (specGreen U lam *ᵥ s)).re ∧
    (star s ⬝ᵥ (specGreen U lam *ᵥ s)).re ≤ -b⁻¹ * (star s ⬝ᵥ s).re := by
  rw [greenDiag, weightedForm, Complex.ofReal_re, normForm U h', Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro k _
    rcases (hl k).eq_or_lt with hk | hk
    · simp [zeroMode U lam h s hs k hk.symm]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (inv_anti₀ ha (hb k hk).1))
      (Complex.normSq_nonneg _)
  · apply Finset.sum_le_sum
    intro k _
    rcases (hl k).eq_or_lt with hk | hk
    · simp [zeroMode U lam h s hs k hk.symm]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (inv_anti₀ hk (hb k hk).2))
      (Complex.normSq_nonneg _)

end GreenKernel

open GreenKernel

theorem OMA.solution : type_of% @OMA.S_mo_394468.main := by
  refine ⟨?_, ?_, periodicIdentity, ?_⟩
  · intro m U lam h h' hl
    exact ⟨herm U lam, greenSign U lam hl, reconstruct U lam h h',
      spectralBounds U lam h h' hl⟩
  · intro t ht ht'
    unfold green1D
    refine ⟨?_, ?_, by norm_num, by norm_num, by ring⟩
    · nlinarith [sq_nonneg (t - 1 / 2)]
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  · intro d C hd hd' hC
    have hlog := Real.log_nonpos (sq_nonneg d) (pow_le_one₀ hd.le hd')
    exact ⟨by simpa using mul_le_mul_of_nonpos_right hC hlog, hlog⟩
