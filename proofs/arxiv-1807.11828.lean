import OMAStatements.S_arxiv_1807_11828

-- Problem: arxiv-1807.11828
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- For the variational identities of Cakoni, Haddar and Nguyen, arXiv:1807.11828,
-- add the real part of the first identity to l times the second inequality.
-- With w = l v and z = f + w the density becomes
-- ‖w‖² + Re(q) ‖z‖² + Re(p conj(z)), as the imaginary cross terms cancel.

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Transmission

lemma compactUpgrade {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A B : X →L[ℂ] X) (hB : Function.Bijective B)
    (hc : IsCompactOperator (A - B)) (ha : ∀ x, A x = 0 → x = 0) :
    ∃ e : X ≃L[ℂ] X, ∀ x, e x = A x := by
  let U := (ContinuousLinearMap.isUnit_iff_bijective.mpr hB).unit
  let V := (↑U⁻¹ : X →L[ℂ] X)
  have hv : V * B = 1 := U.inv_val
  let T := -(A - B) * V
  have ht : IsCompactOperator T := hc.neg.comp_clm V
  have factor : (1 - T) * B = A := by
    rw [sub_mul, one_mul, show T * B = -(A - B) from by
      unfold T
      rw [mul_assoc, hv, mul_one]]
    abel
  rcases ht.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with he | hr
  · obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have heq : T x = x := by simpa using hx.apply_eq_smul
    obtain ⟨y, hy⟩ := hB.2 x
    have hz : A y = 0 := by rw [← factor, ContinuousLinearMap.mul_apply, hy,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, heq, sub_self]
    exact (hx.2 (by rw [← hy, ha _ hz, map_zero])).elim
  · rw [spectrum.mem_resolventSet_iff, map_one] at hr
    have hab := ContinuousLinearMap.isUnit_iff_bijective.mp
      (show IsUnit A from factor ▸ hr.mul (ContinuousLinearMap.isUnit_iff_bijective.mpr hB))
    exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hab.1)
      (LinearMap.range_eq_top.mpr hab.2), fun _ => rfl⟩

variable {D : Type*} [MeasurableSpace D] {μ : Measure D}

lemma sqInt (f : Lp ℂ 2 μ) : Integrable (fun t => ‖f t‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)

lemma sqVal (f : Lp ℂ 2 μ) : ∫ t, ‖f t‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) f f).symm

-- Coercivity in each real coordinate, with an exterior error.
lemma coordinate {b a : ℝ} (hb : 0 < b) (hb1 : 8*b ≤ 1)
    (f w p r : ℝ) (h : (8*b ≤ a ∧ r = 0) ∨ (8*b ≤ 1+a ∧ r = f^2)) :
    b^2 * (f^2 + w^2) ≤ b * (w^2 + a*(f+w)^2 + p*(f+w)) + p^2 + 4*r := by
  rcases h with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · linarith only [sq_nonneg (p + b*(f+w)/2), sq_nonneg (b*(f+2*w)),
      mul_nonneg (mul_nonneg hb.le (show 0 ≤ 1-3*b by linarith)) (sq_nonneg w),
      mul_nonneg (mul_nonneg hb.le (show 0 ≤ a-9*b/4 by linarith)) (sq_nonneg (f+w))]
  · linarith only [sq_nonneg (p + b*(f+w)/2), sq_nonneg (b*(2*f+w)),
      sq_nonneg (b*(f+w)-f),
      mul_nonneg (show 0 ≤ 3+b-3*b^2 by nlinarith) (sq_nonneg f),
      mul_nonneg (mul_nonneg hb.le (show 0 ≤ 1+a-13*b/4 by linarith)) (sq_nonneg (f+w))]

lemma pointwise {b : ℝ} (hb : 0 < b) (hb1 : 8*b ≤ 1)
    (q f v p : ℂ) (l r : ℝ)
    (h : (8*b ≤ q.re ∧ r = 0) ∨ (8*b ≤ 1+q.re ∧ r = ‖f‖^2)) :
    b^2 * (‖f‖^2 + l^2 * ‖v‖^2) ≤
      b * ((q * (↑(‖f‖^2 : ℝ) : ℂ)).re + (p * conj f).re +
        l * (q*v*conj f).re + l * (l * ((1+q.re) * ‖v‖^2) +
        (q*f*conj v).re + (p*conj v).re)) + ‖p‖^2 + 4*r := by
  obtain ⟨s,t,hr,hst⟩ : ∃ s t : ℝ, r = s+t ∧
      ((8*b ≤ q.re ∧ s = 0) ∨ (8*b ≤ 1+q.re ∧ s = f.re^2)) ∧
      ((8*b ≤ q.re ∧ t = 0) ∨ (8*b ≤ 1+q.re ∧ t = f.im^2)) := by
    rcases h with ⟨ha,rfl⟩ | ⟨ha,rfl⟩
    · exact ⟨0,0,by ring, Or.inl ⟨ha,rfl⟩, Or.inl ⟨ha,rfl⟩⟩
    · exact ⟨f.re^2,f.im^2, by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq],
        Or.inr ⟨ha,rfl⟩, Or.inr ⟨ha,rfl⟩⟩
  rw [hr]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  linarith only [coordinate hb hb1 f.re (l*v.re) p.re s hst.1,
    coordinate hb hb1 f.im (l*v.im) p.im t hst.2]

lemma prodInt (f g : Lp ℂ 2 μ) : Integrable (fun t => f t * conj (g t)) μ :=
  (Lp.memLp f).integrable_mul (Lp.memLp g).star

lemma qProdInt {q : D → ℂ} {M : ℝ} (hq : Measurable q) (hM : ∀ t, ‖q t‖ ≤ M)
    (f g : Lp ℂ 2 μ) : Integrable (fun t => q t * f t * conj (g t)) μ := by
  simp only [mul_assoc]
  exact (prodInt f g).bdd_mul hq.aestronglyMeasurable (Eventually.of_forall hM)

lemma reInt {u : D → ℂ} (hu : Integrable u μ) :
    Integrable (fun t => (u t).re) μ := hu.re

lemma intRe {u : D → ℂ} (hu : Integrable u μ) :
    (∫ t, (u t).re ∂μ) = (∫ t, u t ∂μ).re := integral_re hu

lemma diagInt {q : D → ℂ} {M : ℝ} (hq : Measurable q) (hM : ∀ t, ‖q t‖ ≤ M)
    (f : Lp ℂ 2 μ) : Integrable (fun t => q t * (↑(‖f t‖^2 : ℝ) : ℂ)) μ :=
  ((sqInt f).ofReal (𝕜 := ℂ)).bdd_mul hq.aestronglyMeasurable (Eventually.of_forall hM)

lemma potInt {q : D → ℂ} {M : ℝ} (hq : Measurable q) (hM : ∀ t, ‖q t‖ ≤ M)
    (v : Lp ℂ 2 μ) : Integrable (fun t => (1+(q t).re)*‖v t‖^2) μ := by
  have hh := reInt (diagInt hq hM v)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hh
  simp only [add_mul, one_mul]
  exact (sqInt v).add hh

lemma integrated {q : D → ℂ} {M : ℝ} (hq : Measurable q) (hM : ∀ t, ‖q t‖ ≤ M)
    {R : Set D} (hR : MeasurableSet R) {b : ℝ} (hb : 0 < b) (hb1 : 8*b ≤ 1)
    (hi : ∀ t ∈ R, 8*b ≤ (q t).re) (ho : ∀ t, 8*b ≤ 1+(q t).re)
    (f v p : Lp ℂ 2 μ) {l : ℝ} (hl : 0 < l)
    (he : ∫ t, q t * (↑(‖f t‖^2 : ℝ) : ℂ) ∂μ =
        -(∫ t, p t * conj (f t) ∂μ) - (l : ℂ) * ∫ t, q t * v t * conj (f t) ∂μ)
    (hle : l * ∫ t, (1 + (q t).re) * ‖v t‖^2 ∂μ ≤
        (-(∫ t, q t * f t * conj (v t) ∂μ) - ∫ t, p t * conj (v t) ∂μ).re) :
    b^2 * (‖f‖^2 + l^2 * ‖v‖^2) ≤ ‖p‖^2 + 4 * ∫ t in Rᶜ, ‖f t‖^2 ∂μ := by
  have i1 := diagInt hq hM f
  have i2 := prodInt p f
  have i3 := qProdInt hq hM v f
  have i4 := potInt hq hM v
  have i5 := qProdInt hq hM f v
  have i6 := prodInt p v
  have i7 := (sqInt f).indicator hR.compl
  have H := integral_mono
    (((sqInt f).fun_add ((sqInt v).const_mul (l^2))).const_mul (b^2))
    (((((((reInt i1).fun_add (reInt i2)).fun_add ((reInt i3).const_mul l)).add
      ((((i4.const_mul l).fun_add (reInt i5)).fun_add (reInt i6)).const_mul l)).const_mul b).add
      (sqInt p)).fun_add (i7.const_mul 4))
    (fun t => pointwise hb hb1 (q t) (f t) (v t) (p t) l
      ((Rᶜ).indicator (fun s => ‖f s‖^2) t) (by
        by_cases ht : t ∈ R
        · exact Or.inl ⟨hi t ht, Set.indicator_of_notMem (by simpa using ht) _⟩
        · exact Or.inr ⟨ho t, Set.indicator_of_mem ht _⟩))
  simp only [Pi.add_apply] at H
  have j1 := reInt i1
  have j2 := reInt i2
  have j3 := reInt i3
  have j5 := reInt i5
  have j6 := reInt i6
  have jf := sqInt f
  have jv := sqInt v
  have jp := sqInt p
  simp (disch := repeat' first | assumption | apply Integrable.fun_add | apply Integrable.const_mul)
    only [integral_add, integral_const_mul] at H
  simp only [intRe i1, intRe i2, intRe i3, intRe i5, intRe i6,
    integral_indicator hR.compl, sqVal, he] at H
  simp only [Complex.sub_re, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at H
  simp only [Complex.sub_re, Complex.neg_re] at hle
  linarith only [H, mul_le_mul_of_nonneg_left hle (mul_pos hb hl).le]

lemma weighted {q : D → ℂ} {M : ℝ} (hM : ∀ t, ‖q t‖ ≤ M)
    (R : Set D) (f : Lp ℂ 2 μ) :
    (∫ t in R, |(q t).re| * ‖f t‖^2 ∂μ) ≤ |M| * ‖f‖^2 := by
  calc
    _ ≤ ∫ t in R, |M| * ‖f t‖^2 ∂μ := by
      refine integral_mono_of_nonneg ?_ (((sqInt f).const_mul |M|).integrableOn) ?_
      · exact Eventually.of_forall fun t => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      · exact Eventually.of_forall fun t => mul_le_mul_of_nonneg_right
          ((Complex.abs_re_le_norm _).trans ((hM t).trans (le_abs_self _))) (sq_nonneg _)
    _ ≤ ∫ t, |M| * ‖f t‖^2 ∂μ :=
      setIntegral_le_integral ((sqInt f).const_mul _)
        (Eventually.of_forall fun t => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = _ := by rw [integral_const_mul, sqVal]

lemma small {θ d b : ℝ} (hθ : 0 < θ) (hd : 0 < d) (hb : 0 < b) (C c M : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      (C * Real.exp (-θ * Real.sqrt l))^2 + 4 * (c * Real.exp (-2*d * Real.sqrt l)) * |M| <
        b^2 := by
  have decay (a : ℝ) (ha : a < 0) :
      Tendsto (fun l => Real.exp (a * Real.sqrt l)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Real.tendsto_sqrt_atTop.const_mul_atTop_of_neg ha)
  have h := (((decay (-θ) (by linarith)).const_mul C).pow 2).add
    ((((decay (-2*d) (by linarith)).const_mul c).const_mul 4).mul_const |M|)
  simpa using h.eventually (gt_mem_nhds
    (show (C * 0)^2 + 4 * (c * 0) * |M| < b^2 by simpa using pow_pos hb 2))

lemma absorb {b l F V P I J u w m : ℝ} (hb : 0 < b) (hl : 0 < l)
    (hp : 0 ≤ P) (hw : 0 ≤ w)
    (he : b^2 * (F^2 + l^2 * V^2) ≤ P^2 + 4 * I)
    (hP : P ≤ u * F) (hI : I ≤ w * J) (hJ : J ≤ m * F^2)
    (hs : u^2 + 4 * w * m < b^2) : V = 0 ∧ F = 0 := by
  have h : b^2 * (F^2 + l^2 * V^2) ≤ (u^2 + 4*w*m) * F^2 := by
    apply he.trans
    have h1 := pow_le_pow_left₀ hp hP 2
    have h2 := hI.trans (mul_le_mul_of_nonneg_left hJ hw)
    linarith only [h1, h2]
  have hF : F = 0 := by
    by_contra hf
    linarith only [h, mul_lt_mul_of_pos_right hs (sq_pos_of_ne_zero hf),
      sq_nonneg (b*l*V)]
  refine ⟨?_, hF⟩
  by_contra hv
  rw [hF] at h
  linarith only [h, sq_pos_of_ne_zero (mul_ne_zero (mul_pos hb hl).ne' hv)]

end Transmission

open Transmission

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11828.main := by
  intro D _ μ R q M a s i X _ _ _ toL2 A B pS hR hq hM ha hmin hi his hstar _ hinj
  rintro ⟨L, hL, hB⟩ hc ⟨C, _, θ, hθ, hp⟩ ⟨c, hcpos, d, hd, hout⟩ he hle
  let b := min 1 (min s (1+a)) / 8
  have hs : 0 < s := hi.trans_lt his
  have hapos : 0 < 1+a := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hb' : 8*b ≤ min 1 (min s (1+a)) := by unfold b; linarith
  obtain ⟨hb1, hbs, hba⟩ := (le_min_iff.mp hb').imp_right le_min_iff.mp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (small hθ hd hb C c M)
  refine ⟨max L N, hL.trans_le (le_max_left _ _), ?_⟩
  intro l hl
  obtain ⟨hlL, hlN⟩ := max_le_iff.mp hl
  have hl0 := hL.trans_le hlL
  apply compactUpgrade _ _ (hB l hlL) (hc l hl0)
  intro x hx
  have h := integrated hq hM hR hb hb1
    (fun t ht => hbs.trans (hstar t ht)) (fun t => hba.trans (by linarith [hmin t]))
    (toL2 x).2 (toL2 x).1 (pS l (toL2 x).2) hl0 (he l hl0 x hx) (hle l hl0 x hx)
  obtain ⟨hv, hf⟩ := absorb hb hl0 (norm_nonneg _) (mul_nonneg hcpos.le (Real.exp_pos _).le)
    h (hp l hl0 _) (hout l hl0 x hx) (weighted hM R _) (hN l hlN)
  apply hinj
  rw [map_zero]
  exact Prod.ext (norm_eq_zero.mp hv) (norm_eq_zero.mp hf)

