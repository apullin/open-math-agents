import OMAStatements.S_mo_498281

-- Problem: mo-498281
-- Credit: @apullin

open OMA.S_mo_498281 Complex Filter Topology Metric Set
noncomputable section
namespace Cert

-- Use the same tangent-line remainder for the zeta tail and the Euler steps.
def line (r : ℂ) (c x : ℝ) := (x : ℂ)^r * (x + (r+1)*((c:ℂ)-x))

lemma lineDeriv (r : ℂ) (c t : ℝ) (ht : 0 < t) :
    HasDerivAt (line r c) (r*(r+1)*((c:ℂ)-t)*(t:ℂ)^(r-1)) t := by
  have h : HasDerivAt (fun y : ℝ => (y:ℂ)^r) (r * (t:ℂ)^(r-1)) t := by
    by_cases hr : r = 0
    · simp [hr, hasDerivAt_const]
    exact hasDerivAt_ofReal_cpow_const ht.ne' hr
  have e : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 t := ofRealCLM.hasDerivAt
  unfold line
  convert! h.mul (e.add (((hasDerivAt_const t (c:ℂ)).sub e).const_mul (r+1))) using 1
  rw [cpow_sub _ _ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0), cpow_one]
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

lemma lineErr {r : ℂ} {c x y : ℝ} (hr : r.re ≤ -(1/2)) (hx : 1 ≤ x)
    (hc : x ≤ c) (hy : c ≤ y) :
    ‖line r c y - line r c x‖ ≤
      ‖r‖ * ‖r+1‖ * (y-x) * (√x*x)⁻¹ * (y-x) := by
  have xy := hc.trans hy
  rw [← Real.norm_of_nonneg (sub_nonneg.mpr xy)]
  have xp : 0 < x := by linarith
  refine (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (lineDeriv r c t (xp.trans_le ht.1)).hasDerivWithinAt)
    (fun t ht => ?_) (left_mem_Icc.mpr xy) (right_mem_Icc.mpr xy)
  rw [norm_mul, norm_mul, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    norm_cpow_eq_rpow_re_of_pos (xp.trans_le ht.1)]
  have a : |c-t| ≤ ‖y-x‖ := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr xy)]
    exact abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have b : t ^ (r-1).re ≤ (√x*x)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one xp.ne', ← Real.rpow_neg xp.le]
    exact (Real.rpow_le_rpow_of_exponent_le (hx.trans ht.1)
      (by simp only [sub_re, one_re]; linarith)).trans
      (Real.rpow_le_rpow_of_nonpos xp ht.1 (by norm_num))
  have := xp.trans_le ht.1
  gcongr

-- Correct the partial sum so its limit F extends (s-1)ζ(s) across the pole.
def A (n : ℕ) (s : ℂ) : ℂ :=
  (s-1) * (∑ j ∈ Finset.range (n+1), ((j:ℂ)+1)^(-s)) +
    ((n:ℂ)+1) * ((n:ℂ)+1)^(-s)

def B (n : ℕ) : ℝ := (√((n:ℝ)+1))⁻¹

lemma Bdiff (n : ℕ) :
    (√((n:ℝ)+1)*((n:ℝ)+1))⁻¹ ≤ 6 * (B n - B (n+1)) := by
  unfold B
  push_cast
  have hx : 1 ≤ (n:ℝ)+1 := by simp
  generalize (n:ℝ)+1 = x at *
  have xp : 0 < x := by linarith
  have a := Real.sq_sqrt xp.le
  have b := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  have p : 0 < √x := by positivity
  have q : 0 < √(x+1) := by positivity
  have r : √(x+1) ≤ 2*√x := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have l : √(x+1) * (√(x+1) + √x) ≤ 6*x := by
    calc
      _ ≤ (2*√x)*(2*√x + √x) := by gcongr
      _ = _ := by nlinarith
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < √(x+1)+√x by positivity)
  nlinarith [congrArg (fun t => x*t) b, congrArg (fun t => x*t) a]

lemma stepA (n : ℕ) (s : ℂ) (hs : 1/2 ≤ s.re) :
    ‖A (n+1) s - A n s‖ ≤ ‖s‖ * ‖1-s‖ * 6 * (B n - B (n+1)) := by
  have h := lineErr (r := -s) (by simp; linarith) (x := (n:ℝ)+1)
    (by simp) le_rfl (le_add_of_nonneg_right zero_le_one)
  rw [show -(s)+1 = 1-s by ring, norm_neg, add_sub_cancel_left, mul_one, mul_one] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · congr 1
    unfold A line
    rw [Finset.sum_range_succ _ (n+1)]
    push_cast
    ring
  rw [mul_assoc (‖s‖ * _)]
  exact mul_le_mul_of_nonneg_left (Bdiff n) (by positivity)

def F (s : ℂ) := limUnder atTop (fun n => A n s)

lemma Bzero : Tendsto B atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

lemma tailA (s : ℂ) (hs : 1/2 ≤ s.re) (n m : ℕ) (hm : n ≤ m) :
    dist (A n s) (A m s) ≤ ‖s‖ * ‖1-s‖ * 6 * B n := by
  let C := ‖s‖ * ‖1-s‖ * 6
  have e : dist (A n s) (A m s) ≤ C * (B n - B m) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have v := stepA m s hs
      rw [← dist_eq_norm, dist_comm] at v
      exact (dist_triangle _ (A m s) _).trans ((add_le_add ih v).trans (by unfold C; exact le_of_eq (by ring)))
  exact e.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold B; positivity)) (by unfold C; positivity))

lemma convA (s : ℂ) (hs : 1/2 ≤ s.re) : Tendsto (fun n => A n s) atTop (𝓝 (F s)) :=
  (cauchySeq_of_le_tendsto_0' _ (tailA s hs) (by simpa using Bzero.const_mul (‖s‖ * ‖1-s‖ * 6))).tendsto_limUnder

lemma errA (s : ℂ) (hs : 1/2 ≤ s.re) (n : ℕ) :
    dist (F s) (A n s) ≤ ‖s‖ * ‖1-s‖ * 6 * B n := by
  rw [dist_comm]
  exact le_of_tendsto (tendsto_const_nhds.dist (convA s hs))
    ((eventually_ge_atTop n).mono (tailA s hs n))

def U := {s : ℂ | 1/2 < s.re}
lemma op : IsOpen U := isOpen_lt continuous_const continuous_re

lemma analyticF : AnalyticOnNhd ℂ F U := by
  have l : TendstoLocallyUniformlyOn A F atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact op]
    intro K hK hk
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := fun s => s) continuousOn_id
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have t : Tendsto (fun n => C*(1+C)*6*B n) atTop (𝓝 0) := by
      simpa using Bzero.const_mul (C*(1+C)*6)
    filter_upwards [t.eventually (gt_mem_nhds he)] with n hn s hs
    have h := hC s hs
    have hc := (norm_nonneg _).trans h
    have h' : ‖1-s‖ ≤ 1+C := by simpa using (norm_sub_le 1 s).trans (add_le_add le_rfl h)
    refine (errA s (le_of_lt (hK hs)) n).trans_lt (lt_of_le_of_lt ?_ hn)
    have hb : 0 ≤ B n := by unfold B; positivity
    gcongr
  refine (l.differentiableOn (Eventually.of_forall fun n => ?_) op).analyticOnNhd op
  unfold A
  have nz (i : ℕ) : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  fun_prop (disch := exact Or.inl (nz _))

lemma seriesZ (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun j : ℕ => ((j:ℂ)+1)^(-s)) (riemannZeta s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simp only [cpow_neg, one_div]
  have h := (summable_nat_add_iff 1).mpr (summable_one_div_nat_cpow.mpr hs)
  push_cast at h
  simpa only [one_div] using h.hasSum

lemma high (s : ℂ) (hs : 1 < s.re) : F s = (s-1)*riemannZeta s := by
  have h : Tendsto (fun n : ℕ => ((n:ℂ)+1)*((n:ℂ)+1)^(-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e (n : ℕ) : ‖((n:ℂ)+1)*((n:ℂ)+1)^(-s)‖ = ((n:ℝ)+1)^ (-(s.re-1)) := by
      have nz : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [show ((n:ℂ)+1)*((n:ℂ)+1)^(-s) = ((n:ℂ)+1)^((1:ℂ)+ -s) by
            rw [cpow_add _ _ nz, cpow_one]]
      simpa [neg_sub, sub_eq_add_neg] using
        norm_cpow_eq_rpow_re_of_pos (show 0 < (n:ℝ)+1 by positivity) (1 + -s)
    simp_rw [e]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have a := ((seriesZ s hs).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (s-1)
  exact tendsto_nhds_unique (convA s (by linarith)) (by simpa only [A, Function.comp_apply, add_zero] using a.add h)

lemma idF : EqOn F (Function.update (fun s => (s-1)*riemannZeta s) 1 1) U := by
  have ha : AnalyticOnNhd ℂ (Function.update (fun s => (s-1)*riemannZeta s) 1 1) U := by
    apply DifferentiableOn.analyticOnNhd _ op
    rw [← differentiableOn_compl_singleton_and_continuousAt_iff
      (op.mem_nhds (show (1:ℂ) ∈ U by norm_num [U]))]
    refine ⟨?_, continuousAt_update_same.mpr riemannZeta_residue_one⟩
    refine DifferentiableOn.congr (f := fun s => (s-1)*riemannZeta s) ?_ ?_
    · exact fun z hz => ((differentiableAt_id.sub_const _).mul
        (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
    · exact fun z hz => Function.update_of_ne hz.2 _ _
  apply analyticF.eqOn_of_preconnected_of_eventuallyEq ha
    (convex_halfSpace_gt reLm.isLinear (1/2)).isPreconnected
    (show (2:ℂ) ∈ U by norm_num [U])
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with z hz
  change 1 < z.re at hz
  rw [Function.update_of_ne (show z ≠ 1 by rintro rfl; simp at hz), high z hz]

lemma formula (s : ℂ) (hs : 1/2 < s.re) (h : s ≠ 1) :
    F s = (s-1)*riemannZeta s := (idF hs).trans (Function.update_of_ne h _ _)

open InnerProductSpace

-- Compare Poisson weights with the uniform measure on the circle.
lemma harnack {f : ℂ → ℝ} {w c : ℂ} {R C : ℝ}
    (hf : HarmonicOnNhd f (closedBall c R)) (hp : ∀ z ∈ closedBall c R, 0 ≤ f z)
    (hw : ‖w-c‖ < R) (hc : 0 ≤ C) (hb : R + ‖w-c‖ ≤ C*(R-‖w-c‖)) :
    f w ≤ C * f c := by
  have hr := (norm_nonneg _).trans hw.le
  have low (z : ℂ) (hz : z ∈ sphere c R) : R - ‖w-c‖ ≤ ‖z-c-(w-c)‖ := by
    rw [mem_sphere, dist_eq_norm] at hz
    exact hz ▸ norm_sub_norm_le (z-c) (w-c)
  have cf := hf.continuousOn.mono sphere_subset_closedBall
  have ck : ContinuousOn (poissonKernel c w) (sphere c R) := by
    unfold poissonKernel
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun z hz => (pow_pos ((sub_pos.mpr hw).trans_le (low z hz)) 2).ne')
  have hh : HarmonicOnNhd f (closedBall c |R|) := by rwa [abs_of_nonneg hr]
  have h := Real.circleAverage_mono ((ck.smul cf).circleIntegrable hr)
    (((continuousOn_const (c := C)).smul cf).circleIntegrable hr)
  rw [← hf.circleAverage_poissonKernel_smul (show w ∈ ball c R by rwa [mem_ball, dist_eq_norm]),
      ← hh.circleAverage_eq, ← smul_eq_mul, ← Real.circleAverage_smul]
  apply h
  rw [abs_of_nonneg hr]
  intro z hz
  simp only [smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hp z (sphere_subset_closedBall hz))
  unfold poissonKernel
  have eq : ‖z-c‖ = R := by rwa [mem_sphere, dist_eq_norm] at hz
  rw [eq, div_le_iff₀ (pow_pos ((sub_pos.mpr hw).trans_le (low z hz)) 2)]
  calc
    _ = (R + ‖w-c‖)*(R-‖w-c‖) := by ring
    _ ≤ C*(R-‖w-c‖)*(R-‖w-c‖) := by gcongr
    _ = C*(R-‖w-c‖)^2 := by ring
    _ ≤ _ := by have := low z hz; gcongr

lemma center (s : ℂ) (hs : s.re = 2) : 1/4 ≤ ‖riemannZeta s‖ := by
  have tail (z : ℂ) (h : 1 < z.re) :
      HasSum (fun n : ℕ => (((n:ℝ)+1+1:ℝ) : ℂ)^(-z)) (riemannZeta z - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (seriesZ z h)
  have h := (tail s (by linarith)).norm_le_of_bounded
    (hasSum_re (tail 2 (by norm_num))) (by
      intro n
      rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, hs]
      have e := ofReal_cpow (show 0 ≤ (n:ℝ)+1+1 by positivity) (-2)
      rw [ofReal_neg, ofReal_ofNat] at e
      rw [← e, ofReal_re])
  rw [riemannZeta_two, ← ofReal_ofNat 6, ← ofReal_pow, ← ofReal_div,
      sub_re, ofReal_re, one_re] at h
  have e := norm_sub_norm_le (1:ℂ) (riemannZeta s)
  rw [norm_one, norm_sub_rev] at e
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma boundF {s : ℂ} {T : ℝ} (hT : 256 ≤ T) (hs : 1/2 ≤ s.re)
    (h : ‖s‖ ≤ T) : ‖F s‖ ≤ T^3 := by
  have a := errA s hs 0
  have eq : A 0 s = s := by simp [A]
  rw [eq, dist_eq_norm] at a
  norm_num [B] at a
  have e : ‖1-s‖ ≤ 1+T := by simpa using (norm_sub_le 1 s).trans (add_le_add le_rfl h)
  have tp : 0 < T := by linarith
  calc
    _ ≤ ‖F s - s‖ + ‖s‖ := norm_le_norm_sub_add _ _
    _ ≤ T*(1+T)*6+T := by gcongr; exact a.trans (by gcongr)
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg T) (show 0 ≤ T-256 by linarith)]

lemma nzF (rh : RiemannHypothesis) {z : ℂ} (hz : 1/2 < z.re) : F z ≠ 0 := by
  by_cases h : z = 1
  · subst z
    rw [idF hz, Function.update_self]
    exact one_ne_zero
  rw [formula z hz h]
  refine mul_ne_zero (sub_ne_zero.mpr h) (fun he => hz.ne' (rh z he ?_ h))
  rintro ⟨n,rfl⟩
  simp at hz
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

-- Under RH, log(T³) - log ‖F‖ is nonnegative and harmonic on the disk.
lemma logLower {T d : ℝ} {c w : ℂ} {R : ℝ} (rh : RiemannHypothesis)
    (hT : 256 ≤ T) (hd : 1 ≤ d)
    (disk : ∀ z ∈ closedBall c R, 1/2 < z.re ∧ ‖z‖ ≤ T)
    (hc : 1/4 ≤ ‖F c‖) (hw : ‖w-c‖ < R)
    (hb : R + ‖w-c‖ ≤ 12*d*(R-‖w-c‖)) :
    -(48*d) * Real.log T ≤ Real.log ‖F w‖ := by
  let f := fun z => Real.log (T^3) - Real.log ‖F z‖
  have tp : 0 < T := by linarith
  have hf : HarmonicOnNhd f (closedBall c R) := fun z hz =>
    (harmonicAt_const _).sub ((analyticF z (disk z hz).1).harmonicAt_log_norm
      (nzF rh (disk z hz).1))
  have hp : ∀ z ∈ closedBall c R, 0 ≤ f z := fun z hz =>
    sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (nzF rh (disk z hz).1))
      (boundF hT (disk z hz).1.le (disk z hz).2))
  have hh := harnack hf hp hw (by linarith : 0 ≤ 12*d) hb
  have he := Real.log_le_log (by positivity : 0 < T⁻¹)
    (show T⁻¹ ≤ ‖F c‖ from le_trans (by rw [inv_eq_one_div]; gcongr; linarith) hc)
  rw [Real.log_inv] at he
  unfold f at hh
  rw [Real.log_pow] at hh
  push_cast at hh
  nlinarith [Real.log_nonneg (show 1 ≤ T by linarith)]

lemma lower {T : ℝ} {d : ℕ} {w : ℂ} (rh : RiemannHypothesis)
    (hT : 256 ≤ T) (hd : 1 ≤ (d:ℝ)) (hw : 1/2 + 1/(2*(d:ℝ)) ≤ w.re)
    (hw' : w.re < 1) (hi : |w.im| ≤ T/2) :
    2 / T^(100*(d+1)) < ‖F w‖ := by
  let c : ℂ := 2 + (w.im:ℂ)*I
  let R : ℝ := 3/2 - 1/(4*(d:ℝ))
  have dp : 0 < (d:ℝ) := by linarith
  have ep : 0 < 1/(4*(d:ℝ)) := by positivity
  have cr : c.re = 2 := by simp [c]
  have ci : c.im = w.im := by simp [c]
  have e : ‖w-c‖ = 2-w.re := by
    rw [show w-c = ((w.re-2:ℝ):ℂ) by apply Complex.ext <;> simp [cr,ci], norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  have hwc : ‖w-c‖ < R := by
    rw [e]
    unfold R
    linarith [show 1/(2*(d:ℝ)) = 2*(1/(4*(d:ℝ))) by ring]
  have hbc : R+‖w-c‖ ≤ 12*(d:ℝ)*(R-‖w-c‖) := by
    have hx : 1/(4*(d:ℝ)) ≤ R-‖w-c‖ := by
      rw [e]; unfold R
      linarith [show 1/(2*(d:ℝ)) = 2*(1/(4*(d:ℝ))) by ring]
    calc
      _ ≤ 3 := by unfold R at *; linarith
      _ = 12*(d:ℝ)*(1/(4*(d:ℝ))) := by field_simp; ring
      _ ≤ _ := by gcongr
  have disk (z : ℂ) (hz : z ∈ closedBall c R) : 1/2 < z.re ∧ ‖z‖ ≤ T := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h := (abs_re_le_norm (z-c)).trans hz
    rw [sub_re, cr, abs_le] at h
    have k := norm_le_abs_re_add_abs_im c
    rw [cr, ci, abs_of_pos (by norm_num : (0:ℝ)<2)] at k
    unfold R at *
    constructor
    · linarith
    · linarith [norm_le_norm_sub_add z c]
  have hc : 1/4 ≤ ‖F c‖ := by
    rw [formula c (by linarith) (by intro h; rw [h, one_re] at cr; norm_num at cr), norm_mul]
    have h := re_le_norm (c-1)
    rw [sub_re, cr, one_re] at h
    nlinarith [center c cr, norm_nonneg (riemannZeta c)]
  have b := logLower rh hT hd disk hc hwc hbc
  have tp : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hwz := nzF rh (z := w) (by linarith [show 0 < 1/(2*(d:ℝ)) by positivity])
  rw [← Real.log_lt_log_iff (by positivity) (norm_pos_iff.mpr hwz),
    Real.log_div (by norm_num) (by positivity), Real.log_pow]
  push_cast
  nlinarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ T by linarith)]

-- Euler factors are contractions, so the local errors add without amplification.
lemma contract {s : ℂ} {u : ℝ} (hs : 1/2 ≤ s.re) (hu : 0 < u) (he : ‖s‖^2 ≤ u) :
    ‖1-s/(u:ℂ)‖ ≤ 1 := by
  have nz : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [show 1-s/(u:ℂ) = ((u:ℂ)-s)/u by rw [sub_div, div_self nz]]
  rw [norm_div, norm_real, Real.norm_of_nonneg hu.le, div_le_iff₀ hu, one_mul]
  apply le_of_sq_le_sq _ hu.le
  rw [Complex.sq_norm, normSq_sub, normSq_ofReal, re_ofReal_mul, conj_re, normSq_eq_norm_sq]
  nlinarith

lemma localEuler {s : ℂ} {x v : ℝ} (hs : 1/2 ≤ s.re) (hx : 1 ≤ x) (hv : 0 < v) :
    ‖((x:ℂ)^(-s)) * (1-s*(v:ℂ)/x) - ((x+v:ℝ):ℂ)^(-s)‖ ≤
      ‖s+1‖ * ‖s‖ * v^2 := by
  have xp : 0 < x := by linarith
  have xn : (x:ℂ) ≠ 0 := by exact_mod_cast xp.ne'
  have yn : ((x+v:ℝ):ℂ) ≠ 0 := by exact_mod_cast (add_pos xp hv).ne'
  have e := lineErr (r := -s-1) (by simp; linarith) hx
    (le_add_of_nonneg_right hv.le) le_rfl
  rw [add_sub_cancel_left, sub_add_cancel, norm_neg, show -s-1 = -(s+1) by ring, norm_neg] at e
  rw [norm_sub_rev]
  refine le_trans (le_of_eq ?_) (e.trans ?_)
  · congr 1
    unfold line
    rw [show -(s+1) = -s-1 by ring, cpow_sub _ _ yn, cpow_sub _ _ xn, cpow_one, cpow_one,
      sub_self, ofReal_add]
    rw [ofReal_add] at yn
    field_simp
    ring
  have h : (√x*x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr hx) hx)
  calc
    _ ≤ ‖s+1‖*‖s‖*v*1*v := by gcongr
    _ = _ := by ring

lemma mesh {s : ℂ} {D : ℕ} (hs : 1/2 ≤ s.re) (hd : 0 < (D:ℝ))
    (he : ‖s‖^2 ≤ (D:ℝ)) (k : ℕ) :
    ‖(∏ j ∈ Finset.range k, (1 - s / ((D:ℂ) + j))) -
      ((1+(k:ℝ)*(D:ℝ)⁻¹:ℝ):ℂ)^(-s)‖ ≤ (k:ℝ) * (‖s+1‖ * ‖s‖ * ((D:ℝ)⁻¹)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x : ℝ := 1 + (k:ℝ)*(D:ℝ)⁻¹
    let v : ℝ := (D:ℝ)⁻¹
    have hx : 1 ≤ x := by unfold x; simp; positivity
    have hv : 0 < v := by positivity
    have hd' : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hp : 0 < (D:ℝ)+k := by positivity
    have hn : (D:ℂ)+k ≠ 0 := by exact_mod_cast hp.ne'
    have eq : s*(v:ℂ)/(x:ℂ) = s/((D:ℂ)+k) := by
      unfold x v
      push_cast
      rw [← div_eq_mul_inv (k:ℂ), one_add_div hd']
      field_simp
    have h := localEuler hs hx hv
    rw [eq] at h
    have b := contract hs hp (he.trans (le_add_of_nonneg_right (Nat.cast_nonneg k)))
    push_cast at b
    rw [Finset.prod_range_succ, Nat.cast_succ, add_mul, one_mul,
      ← add_assoc, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((x:ℂ)^(-s)*(1-s/((D:ℂ)+k))) _).trans
      (add_le_add ?_ h)
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) b).trans ih

lemma approxErr {s : ℂ} {D : ℕ} (hs : 1/2 ≤ s.re) (hd : 0 < (D:ℝ))
    (he : ‖s‖^2 ≤ (D:ℝ)) (j : ℕ) :
    ‖approx D (j+1) s - ((j:ℂ)+1)^(-s)‖ ≤ (j:ℝ) * (‖s+1‖ * ‖s‖) / D := by
  have a := mesh hs hd he (j*D)
  rw [Nat.cast_mul, mul_assoc (j:ℝ) (D:ℝ) (D:ℝ)⁻¹, mul_inv_cancel₀ hd.ne', mul_one,
    add_comm (1:ℝ), ofReal_add, ofReal_natCast, ofReal_one] at a
  unfold approx
  rw [Nat.add_sub_cancel]
  exact a.trans (le_of_eq (by field_simp))

lemma finiteErr {s : ℂ} {D K : ℕ} (hs : 1/2 ≤ s.re) (hd : 0 < (D:ℝ))
    (he : ‖s‖^2 ≤ (D:ℝ)) :
    ‖((s-1) * (∑ j ∈ Finset.range (K+1), approx D (j+1) s) +
        ((K:ℂ)+1) * approx D (K+1) s) - A K s‖ ≤
      (‖s-1‖+1) * ((K:ℝ)+1) * ((K:ℝ) * (‖s+1‖*‖s‖) / D) := by
  let E := (K:ℝ) * (‖s+1‖*‖s‖) / D
  have h : ‖∑ j ∈ Finset.range (K+1), (approx D (j+1) s - ((j:ℂ)+1)^(-s))‖ ≤
      ((K:ℝ)+1)*E := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Nat.cast_add_one, ← Finset.card_range (K+1), ← nsmul_eq_mul,
      ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_le_sum fun j hj => (approxErr hs hd he j).trans ?_
    have a : j ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold E
    gcongr
  unfold A
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖(K:ℂ)+1‖ = (K:ℝ)+1 by
    simpa using Complex.norm_natCast (K+1)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (approxErr hs hd he K) (by positivity))).trans ?_
  unfold E
  exact le_of_eq (by ring)

lemma large {T p : ℝ} (ht : 256 ≤ T) (hp : T^4 ≤ p) :
    256 ≤ p ∧ (T+1)+1 ≤ p ∧ 24*T*(1+T) ≤ p ∧ T^2 ≤ p := by
  have tp : 1 ≤ T := by linarith
  have a : T ≤ T^2 := by nlinarith
  have b : 256*T^2 ≤ T^4 := by nlinarith [mul_le_mul_of_nonneg_right (show 256 ≤ T^2 by linarith) (sq_nonneg T)]
  constructor <;> [linarith; refine ⟨by linarith, by nlinarith, by linarith⟩]

lemma finiteSmall {T : ℝ} {P : ℕ} {s : ℂ} (ht : 256 ≤ T) (hp : T^4 ≤ (P:ℝ))
    (hs : 1/2 ≤ s.re) (h : ‖s‖ ≤ T) :
    ‖checkValue P s - A (P^4) s‖ ≤ 1/(4*(P:ℝ)) := by
  obtain ⟨pp,b,_,a⟩ := large ht hp
  have po : 0 < (P:ℝ) := by linarith
  have p1 : 1 ≤ (P:ℝ) := by linarith
  have e : ‖s‖^2 ≤ ((P^20 : ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (a.trans (le_self_pow₀ p1 (by decide)))
  have f := finiteErr (K := P^4) hs (by rw [Nat.cast_pow]; positivity) e
  have h1 : ‖s-1‖+1 ≤ (P:ℝ) := by linarith [norm_sub_le s 1, norm_one (α := ℂ)]
  have h2 : ‖s+1‖ ≤ (P:ℝ) := by linarith [norm_add_le s 1, norm_one (α := ℂ)]
  have h3 : ‖s‖ ≤ (P:ℝ) := by linarith
  have h4 : (P:ℝ)^4+1 ≤ 2*(P:ℝ)^4 := by linarith [one_le_pow₀ p1 (n := 4)]
  apply f.trans
  push_cast
  calc
    _ ≤ (P:ℝ) * (2*(P:ℝ)^4) * ((P:ℝ)^4 * ((P:ℝ)*P) / (P:ℝ)^20) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith [le_self_pow₀ p1 (show (8:ℕ) ≠ 0 by decide)]

-- The Euler error and the truncation tail each cost at most 1/(4P).
lemma totalErr {T : ℝ} {P : ℕ} {s : ℂ} (ht : 256 ≤ T) (hp : T^4 ≤ (P:ℝ))
    (hs : 1/2 ≤ s.re) (h : ‖s‖ ≤ T) :
    ‖checkValue P s - F s‖ ≤ 1/(2*(P:ℝ)) := by
  obtain ⟨pp,_,a,_⟩ := large ht hp
  have po : 0 < (P:ℝ) := by linarith
  have tp : 0 < T := by linarith
  have h1 := errA s hs (P^4)
  rw [dist_eq_norm, norm_sub_rev] at h1
  have eb : B (P^4) ≤ ((P:ℝ)^2)⁻¹ := by
    unfold B
    rw [Nat.cast_pow]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have he : ‖1-s‖ ≤ 1+T := by simpa using (norm_sub_le 1 s).trans (add_le_add le_rfl h)
  have ha : ‖A (P^4) s - F s‖ ≤ 1/(4*(P:ℝ)) := by
    refine h1.trans ?_
    calc
      _ ≤ T*(1+T)*6*((P:ℝ)^2)⁻¹ := by
        have : 0 ≤ B (P^4) := by unfold B; positivity
        gcongr
      _ ≤ _ := by field_simp; nlinarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A (P^4) s) _).trans
    ((add_le_add (finiteSmall ht hp hs h) ha).trans ?_)
  exact le_of_eq (by ring)

lemma sizes (h d : ℕ) :
    256 ≤ (cap h:ℝ) ∧ (cap h:ℝ)^4 ≤ (scale h d:ℝ) ∧
      4*(d:ℝ) < (scale h d:ℝ) := by
  have a : 256 ≤ cap h := by
    unfold cap
    exact (show 256 = 2^8 by norm_num).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have b : (cap h)^4 ≤ scale h d := Nat.pow_le_pow_right (by omega) (by omega)
  have c : 4*d < scale h d := by
    exact (show 4*d ≤ 100*(d+1) by omega).trans_lt ((Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_left (by omega) _))
  exact_mod_cast And.intro a (And.intro b c)

lemma normTest {z : ℂ} {p : ℝ} (hp : 0 < p) :
    normSq z * p^2 ≤ 1 ↔ ‖z‖ ≤ 1/p := by
  rw [normSq_eq_norm_sq, ← mul_pow, le_div_iff₀ hp]
  constructor
  · intro h
    exact le_of_sq_le_sq (by simpa using h) zero_le_one
  · intro h
    simpa using pow_le_pow_left₀ (by positivity) h 2

lemma sound (h d : ℕ) (a b : ℤ) (ha : accepts h d a b) : ¬ RiemannHypothesis := by
  intro rh
  let z := sample (scale h d) a b
  obtain ⟨ht,hp,hpd⟩ := sizes h d
  rcases ha with ⟨hd,_,_,hz,h1,hi,hc⟩
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have pp : 0 < (scale h d:ℝ) := by linarith
  have hr : 1/2 ≤ z.re := le_trans (le_add_of_nonneg_right (by positivity)) hz
  have hn : ‖z‖ ≤ cap h := by
    have v := norm_le_abs_re_add_abs_im z
    rw [abs_of_pos (by linarith : 0 < z.re)] at v
    change z.re < 1 at h1
    change |z.im| ≤ _ at hi
    linarith
  have lo := lower (w := z) rh ht dd hz h1 hi
  rw [← Nat.cast_pow, ← show scale h d = cap h ^ (100*(d+1)) from rfl] at lo
  have hc' : ‖checkValue (scale h d) z‖ ≤ 1/(scale h d:ℝ) := (normTest pp).mp hc
  have e := totalErr ht hp hr hn
  rw [norm_sub_rev] at e
  apply lo.not_ge
  refine (norm_le_norm_sub_add _ (checkValue (scale h d) z)).trans ((add_le_add e hc').trans ?_)
  field_simp
  norm_num

lemma reflectZero {ρ : ℂ} {D H : ℝ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hi : |ρ.im| ≤ H) (hg : D ≤ |ρ.re - 1/2|) :
    ∃ w : ℂ, riemannZeta w = 0 ∧ 1/2 + D ≤ w.re ∧ w.re < 1 ∧ |w.im| ≤ H := by
  rcases le_abs.mp hg with h | h
  · exact ⟨ρ, hz, by linarith, h1, hi⟩
  refine ⟨1-ρ, ?_, by simp; linarith, by simp; linarith, by simpa⟩
  rw [riemannZeta_one_sub _ (by intro e; simp [e] at h1), hz, mul_zero]
  intro n e
  simp [e] at h0
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma roundCoord {P T : ℕ} {x : ℝ} (hp : 1 ≤ (P:ℝ)) (hx : |x|+1 ≤ (T:ℝ)) :
    ∃ a : ℤ, a.natAbs ≤ T*P^4 ∧ (a:ℝ)/P^4 ≤ x ∧ x - (a:ℝ)/P^4 ≤ 1/(P:ℝ)^4 := by
  let a := ⌊x*(P:ℝ)^4⌋
  have pp : 0 < (P:ℝ) := by linarith
  have lo : x*(P:ℝ)^4 < (a:ℝ)+1 := Int.lt_floor_add_one _
  have hi : (a:ℝ) ≤ x*(P:ℝ)^4 := Int.floor_le _
  refine ⟨a, ?_, (div_le_iff₀ (by positivity)).mpr hi, ?_⟩
  · have h : |(a:ℝ)| ≤ (T:ℝ)*P^4 := by
      rw [abs_le]
      have h1 := mul_le_mul_of_nonneg_right ((le_abs_self x).trans (show |x| ≤ (T:ℝ) by linarith)) (pow_nonneg pp.le 4)
      have h2 := mul_le_mul_of_nonneg_right (show -x+1 ≤ (T:ℝ) by linarith [neg_le_abs x]) (pow_nonneg pp.le 4)
      constructor <;> linarith [one_le_pow₀ hp (n := 4)]
    apply (Nat.cast_le (α := ℤ)).mp
    rw [Int.natCast_natAbs]
    exact_mod_cast h
  · field_simp
    linarith

-- Floor both coordinates to keep the strict upper bound on the real part.
lemma grid {P T : ℕ} {w : ℂ} (hp : 1 ≤ (P:ℝ))
    (hr : |w.re|+1 ≤ (T:ℝ)) (hi : |w.im|+1 ≤ (T:ℝ)) :
    ∃ a b : ℤ, a.natAbs ≤ T*P^4 ∧ b.natAbs ≤ T*P^4 ∧
      (sample P a b).re ≤ w.re ∧ dist (sample P a b) w ≤ 2/(P:ℝ)^4 := by
  obtain ⟨a,ha,ua,la⟩ := roundCoord hp hr
  obtain ⟨b,hb,ub,lb⟩ := roundCoord hp hi
  have e : sample P a b = (((a:ℝ)/P^4:ℝ):ℂ) + (((b:ℝ)/P^4:ℝ):ℂ)*I := by
    unfold sample
    push_cast
    rfl
  refine ⟨a,b,ha,hb,by simpa only [e, add_re, mul_I_re, ofReal_re, ofReal_im, neg_zero, add_zero] using ua,?_⟩
  rw [dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, e, add_re, add_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im,
    neg_zero, add_zero, zero_add, abs_of_nonpos (sub_nonpos.mpr ua), abs_of_nonpos (sub_nonpos.mpr ub)]
  simp only [neg_sub]
  exact (add_le_add la lb).trans_eq (by ring)

lemma budget {T p d : ℝ} (ht : 256 ≤ T) (hp : T^4 ≤ p) (hd : 1 ≤ d)
    (hpd : 4*d < p) :
    2/p^4 < 1/p ∧ 1/p ≤ 1/(2*d) ∧ 1/p ≤ 1 ∧ T^3 / (1/p) * (2/p^4) ≤ 1/(2*p) := by
  have dp : 0 < d := by linarith
  have pp : 0 < p := by linarith
  have p1 : 1 ≤ p := by linarith
  have t3 : T^3 ≤ p := (pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 3 ≤ 4)).trans hp
  refine ⟨?_, by gcongr; linarith, (div_le_self zero_le_one p1), ?_⟩
  · field_simp
    linarith [le_self_pow₀ p1 (show (3:ℕ) ≠ 0 by decide)]
  · field_simp
    nlinarith

lemma inDisk {T d p : ℝ} {w z : ℂ} (ht : 256 ≤ T)
    (hw : 1/2 + 1/d ≤ w.re) (hw' : w.re < 1) (hi : |w.im| ≤ T/4)
    (hgap : 1/p ≤ 1/(2*d)) (hsmall : 1/p ≤ 1) (hz : z ∈ ball w (1/p)) :
    1/2 + 1/(2*d) < z.re ∧ |z.im| ≤ T/2 ∧ ‖z‖ ≤ T := by
  rw [mem_ball, dist_eq_norm] at hz
  have a := (abs_re_le_norm (z-w)).trans_lt hz
  have b := (abs_im_le_norm (z-w)).trans_lt hz
  rw [sub_re, abs_lt] at a
  rw [sub_im, abs_lt] at b
  have n := norm_le_abs_re_add_abs_im w
  have ep := (norm_nonneg _).trans_lt hz
  rw [abs_of_pos (show 0 < w.re by linarith [show 1/d = 2*(1/(2*d)) by ring])] at n
  rw [abs_le] at hi
  refine ⟨by linarith [show 1/d = 2*(1/(2*d)) by ring], abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  linarith [norm_le_norm_sub_add z w, abs_le.mpr hi]

-- Schwarz on the disk of radius 1/P about the zero bounds F at the mesh point.
-- This uses no information on the multiplicity or location of other zeros.
lemma complete (h d : ℕ) (hd : 1 ≤ d) (ρ : ℂ) (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hi : |ρ.im| ≤ (2:ℝ)^h)
    (hg : 1/(d:ℝ) ≤ |ρ.re - 1/2|) : ∃ a b : ℤ, accepts h d a b := by
  obtain ⟨w, e, hw, hw', hwi⟩ := reflectZero hz h0 h1 hi hg
  let T := cap h
  let P := scale h d
  obtain ⟨ht,hp,hpd⟩ := sizes h d
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have pp : 0 < (P:ℝ) := by unfold P; linarith
  have p1 : 1 ≤ (P:ℝ) := by unfold P; linarith
  have ht' : 256 ≤ (T:ℝ) := ht
  have hwi' : |w.im| ≤ (T:ℝ)/4 := by
    have eq : (T:ℝ) = (2:ℝ)^h * 256 := by simp [T, cap, pow_add]
    rw [eq]
    linarith [abs_nonneg w.im]
  have hw0 : 1/2 < w.re := by linarith [show 0 < 1/(d:ℝ) by positivity]
  obtain ⟨a,b,ha,hb,za,zb⟩ := grid (T := T) (w := w) p1
    (by rw [abs_of_pos (by linarith : 0 < w.re)]; linarith) (by linarith)
  let z := sample P a b
  obtain ⟨small,gap,rad,cost⟩ := budget ht hp dd hpd
  have mem : z ∈ ball w (1/(P:ℝ)) := mem_ball.mpr (zb.trans_lt small)
  have disk := fun u (hu : u ∈ ball w (1/(P:ℝ))) => inDisk ht' hw hw' hwi' gap rad hu
  obtain ⟨zr,zi,zn⟩ := disk z mem
  have pos : 0 < 1/(2*(d:ℝ)) := by positivity
  refine ⟨a,b,hd,ha,hb,zr.le,za.trans_lt hw',zi,(normTest pp).mpr ?_⟩
  have fw : F w = 0 := by
    rw [formula w hw0 (by intro q; simp [q] at hw'), e, mul_zero]
  have diff : DifferentiableOn ℂ F (ball w (1/(P:ℝ))) :=
    analyticF.differentiableOn.mono fun u hu => show 1/2 < u.re by linarith [(disk u hu).1]
  have maps : MapsTo F (ball w (1/(P:ℝ))) (closedBall (F w) ((T:ℝ)^3)) := by
    intro u hu
    rw [mem_closedBall,fw,dist_zero_right]
    exact boundF ht' (by linarith [(disk u hu).1]) (disk u hu).2.2
  have sz := dist_le_div_mul_dist_of_mapsTo_ball diff maps mem
  rw [fw, dist_zero_right] at sz
  have fz : ‖F z‖ ≤ 1/(2*(P:ℝ)) :=
    sz.trans ((mul_le_mul_of_nonneg_left zb (by positivity)).trans cost)
  have err := totalErr (P := P) ht hp (by linarith : 1/2 ≤ z.re) zn
  exact (norm_le_norm_sub_add _ (F z)).trans ((add_le_add err fz).trans_eq (by ring))

end Cert
end

theorem OMA.solution : type_of% @OMA.S_mo_498281.main := by
  exact ⟨Cert.sound, Cert.complete⟩
