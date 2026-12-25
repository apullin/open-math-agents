import OMAStatements.S_mo_83274

-- Problem: mo-83274
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_83274 Topology OnePoint Filter Metric
noncomputable section
namespace Siegel
open Finset
def dio (u : ℂ) (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ (C * ‖u ^ n - 1‖) * n

variable {u v : ℂ} {C : ℝ}

lemma spaced (hu : ‖u‖ = 1) (hc : 0 < C) (hd : dio u C)
    {m n : ℕ} (hmn : m < n) {r : ℝ}
    (hm : C * ‖u ^ m - 1‖ < r) (hn : C * ‖u ^ n - 1‖ < r) :
    1 ≤ 2*r*((n : ℝ)-m) := by
  have h := hd (n-m) (by omega)
  rw [Nat.cast_sub hmn.le] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast hmn.le)))
  have e : ‖u ^ (n-m) - 1‖ = ‖u ^ n - u ^ m‖ := by
    rw [← show u ^ (n-m) * u ^ m - 1 * u ^ m = u ^ n - u ^ m by
      rw [← pow_add, Nat.sub_add_cancel hmn.le, one_mul], ← sub_mul, norm_mul, norm_pow, hu,
      one_pow, mul_one]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (norm_sub_le (u^n-1) (u^m-1)) hc.le,
    show ‖u^n-1-(u^m-1)‖ = ‖u^n-u^m‖ by congr 1; ring]

def fee (u : ℂ) (C r : ℝ) (n : ℕ) : ℝ :=
  if C * ‖u^n - 1‖ < r then 1 else 0

def cost (u : ℂ) (C r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (cost u C r n) (4*r*(n+1 : ℕ) - 2 + fee u C r (n+1))

variable {r : ℝ}

lemma cost_mono : Monotone (cost u C r) :=
  monotone_nat_of_le_succ fun n => by rw [cost]; exact le_max_left _ _

lemma cost_bound (hr : 0 < r) (n : ℕ) (hp : 0 < cost u C r n) :
    cost u C r n ≤ 4*r*n-2 ∨
    ∃ m : ℕ, m ≤ n ∧ C * ‖u^m-1‖ < r ∧ cost u C r n ≤ 4*r*m-1 := by
  induction n with
  | zero => simp [cost] at hp
  | succ n ih =>
    rw [cost] at hp ⊢
    rcases le_total (cost u C r n) (4*r*↑(n+1 : ℕ)-2+fee u C r (n+1)) with h|h
    · rw [max_eq_right h]
      unfold fee
      split
      · exact .inr ⟨_, le_rfl, by assumption, by linarith⟩
      · left; linarith
    · rw [max_eq_left h] at hp ⊢
      rcases ih hp with h'|⟨m,hm,hm',hm''⟩
      · left; push_cast; linarith
      · exact .inr ⟨m, by omega, hm', hm''⟩

lemma cost_upper (hr : 0 < r) (n : ℕ) (hp : 0 < cost u C r n) :
    cost u C r n ≤ 4*r*n-1 := by
  rcases cost_bound hr n hp with h|⟨m,hm,_,h⟩
  · linarith
  · exact h.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hm : (m : ℝ) ≤ n) (by positivity)) _)

lemma cost_step (hu : ‖u‖ = 1) (hc : 0 < C) (hd : dio u C)
    (hr : 0 < r) (i j : ℕ) :
    cost u C r i + cost u C r j + fee u C r (i+j+1) ≤ cost u C r (i+j+1) := by
  have h : 4*r*↑(i+j+1 : ℕ)-2+fee u C r (i+j+1) ≤ cost u C r (i+j+1) := by
    rw [cost]; exact le_max_right _ _
  have aux (k : ℕ) (hk : k < i+j+1) :
      cost u C r k + fee u C r (i+j+1) ≤ cost u C r (i+j+1) := by
    by_cases hb : C * ‖u^(i+j+1)-1‖ < r
    · have b : cost u C r k ≤ 4*r*↑(i+j+1 : ℕ)-2 := by
        by_cases hp : 0 < cost u C r k
        · rcases cost_bound hr k hp with h'|⟨m,hm,hm',h'⟩
          · exact h'.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
              (by exact_mod_cast hk.le : (k : ℝ) ≤ ↑(i+j+1 : ℕ)) (by positivity)) _)
          · linarith [spaced hu hc hd (hm.trans_lt hk) hm' hb]
        · have a := (hd (i+j+1) (by omega)).trans
            (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _))
          linarith
      linarith
    · simpa [fee, hb] using (cost_mono (u := u) (C := C) (r := r) hk.le)
  rcases le_or_gt (cost u C r i) 0 with hi|hi
  · linarith [aux j (by omega)]
  rcases le_or_gt (cost u C r j) 0 with hj|hj
  · linarith [aux i (by omega)]
  push_cast at h
  linarith [cost_upper hr i hi, cost_upper hr j hj]

def budget (u : ℂ) (C : ℝ) (N n : ℕ) :=
  ∑ k ∈ range N, cost u C ((1/2)^k) n

lemma budget_bound (N n : ℕ) : budget u C N n ≤ n*8 := by
  calc
    _ ≤ ∑ k ∈ range N, (n*4)*((1/2 : ℝ)^k) := by
      apply sum_le_sum
      intro k _
      by_cases hp : 0 < cost u C ((1/2)^k) n
      · linarith [cost_upper (by positivity) n hp]
      · exact (le_of_not_gt hp).trans (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, ← Nat.Ico_zero_eq_range]
      have e := geom_sum_Ico_le_of_lt_one (m := 0) (n := N)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)]

lemma fee_bound (n N : ℕ) (h : (1/2 : ℝ)^N ≤ C * ‖u^n-1‖) :
    1 ≤ C * ‖u^n-1‖ * Real.exp (∑ k ∈ range N, fee u C ((1/2)^k) n) := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    rw [sum_range_succ, fee]
    split
    next hb =>
      have e : (∑ k ∈ range N, fee u C ((1/2)^k) n) = (N : ℝ) := by
        rw [sum_congr (s₂ := range N) (g := fun _ => (1:ℝ)) rfl (fun k hk => ?_)]
        · simp
        · exact if_pos (hb.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (mem_range.mp hk).le))
      rw [e, ← Nat.cast_succ, ← mul_one (↑(N+1 : ℕ) : ℝ), Real.exp_nat_mul]
      have b : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      refine le_trans ?_ (mul_le_mul h (pow_le_pow_left₀ (by norm_num) b (N+1))
        (by positivity) ((by positivity : (0:ℝ) ≤ (1/2)^(N+1)).trans h))
      rw [← mul_pow]; norm_num
    next hb => simpa using ih (le_of_not_gt hb)

lemma budget_step (hu : ‖u‖ = 1) (hc : 0 < C) (hd : dio u C)
    (i j N : ℕ) (hN : i+j+1 ≤ N) :
    Real.exp (budget u C N i) * Real.exp (budget u C N j) ≤
    C * ‖u^(i+j+1)-1‖ * Real.exp (budget u C N (i+j+1)) := by
  let n := i+j+1
  have h : (1/2 : ℝ)^N ≤ C * ‖u^n-1‖ := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    have b : (n : ℝ) ≤ 2^N := by exact_mod_cast hN.trans (Nat.lt_two_pow_self.le)
    exact (hd n (by unfold n; omega)).trans (mul_le_mul_of_nonneg_left b (by positivity))
  have a := sum_le_sum (s := range N) (fun k _ =>
    cost_step hu hc hd (show 0 < (1/2 : ℝ)^k by positivity) i j)
  rw [sum_add_distrib, sum_add_distrib] at a
  rw [← Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (by positivity))
  nth_rw 2 [Real.exp_add]
  unfold budget
  have b := mul_le_mul_of_nonneg_left (fee_bound n N h)
    (Real.exp_pos (budget u C N i + budget u C N j)).le
  unfold budget at b
  unfold n at b
  linarith

def a (u v : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (∑ p ∈ (antidiagonal n).attach,
      (1 - v * u^(p.val.2+1)) * a u v p.val.1 * a u v p.val.2) /
      (u * (u^(n+1)-1))
termination_by n => n
decreasing_by
  all_goals have h := mem_antidiagonal.mp p.property; omega

lemma rec_a (n : ℕ) :
    a u v (n+1) = (∑ p ∈ antidiagonal n,
      (1 - v * u^(p.2+1)) * a u v p.1 * a u v p.2) / (u * (u^(n+1)-1)) := by
  rw [a]
  nth_rw 2 [← sum_attach]

lemma div_pos' (hd : dio u C) {n : ℕ} (hn : 0 < n) : 0 < ‖u^n-1‖ := by
  by_contra! h
  have h' := hd n hn
  rw [le_antisymm h (norm_nonneg _)] at h'
  norm_num at h'

lemma a_bound (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (hc : 0 < C) (hd : dio u C)
    (N n : ℕ) (hn : n ≤ N) :
    ‖a u v n‖ ≤ catalan n * (2*C)^n * Real.exp (budget u C N n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a, budget, cost]
    | succ n =>
      rw [rec_a, norm_div, norm_mul, hu, one_mul, div_le_iff₀ (div_pos' hd (by omega)),
        catalan_succ', Nat.cast_sum, sum_mul, sum_mul, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      rintro ⟨i,j⟩ hij
      obtain rfl : i+j = n := mem_antidiagonal.mp hij
      dsimp only
      rw [norm_mul, norm_mul, Nat.cast_mul]
      have b : ‖1 - v*u^(j+1)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_pow, hu, one_pow, norm_one, mul_one]
        linarith
      refine (mul_le_mul (mul_le_mul b (ih i (by omega) (by omega))
        (norm_nonneg _) (by norm_num)) (ih j (by omega) (by omega))
        (norm_nonneg _) (by positivity)).trans ?_
      have e := mul_le_mul_of_nonneg_left (budget_step hu hc hd i j N hn)
        (show 0 ≤ 2 * (catalan i : ℝ) * catalan j * (2*C)^i * (2*C)^j by positivity)
      rw [pow_succ, pow_add]
      linarith only [e]

lemma growth (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (hc : 0 < C) (hd : dio u C) (n : ℕ) :
    ‖a u v n‖ ≤ (4 * (2*C) * Real.exp 8)^n := by
  have h : catalan n ≤ 4^n := by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  exact (a_bound hu hv hc hd n n le_rfl).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))
    (Real.exp_le_exp.mpr (budget_bound _ _)) (by positivity) (by positivity))

open FormalMultilinearSeries

def A (u v z : ℂ) := ∑' n : ℕ, a u v n * z^n
def H (u v z : ℂ) := z * A u v z

lemma converge (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (hc : 0 < C) (hd : dio u C) :
    AnalyticAt ℂ (A u v) 0 ∧
    ∀ᶠ z : ℂ in 𝓝 0, Summable (fun n : ℕ => ‖a u v n * z^n‖) := by
  let B := 4 * (2*C) * Real.exp 8
  have hb : 0 < B := by unfold B; positivity
  have h := growth hu hv hc hd
  constructor
  · have he : A u v = (ofScalars ℂ (a u v)).sum := by
      funext z
      simp [A, FormalMultilinearSeries.sum, ofScalars_apply_eq, mul_comm]
    rw [he]
    refine ((ofScalars ℂ (a u v)).hasFPowerSeriesOnBall ?_).analyticAt
    let R : NNReal := ⟨B⁻¹, by positivity⟩
    have hr : 0 < R := show 0 < B⁻¹ by positivity
    refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hr) (le_radius_of_bound _ 1 ?_)
    intro n
    rw [ofScalars_norm]
    change ‖a u v n‖ * (B⁻¹)^n ≤ 1
    refine (mul_le_mul_of_nonneg_right (h n) (by positivity)).trans ?_
    change B^n * (B⁻¹)^n ≤ 1
    rw [← mul_pow, mul_inv_cancel₀ hb.ne', one_pow]
  · filter_upwards [(show Continuous (fun z : ℂ => B * ‖z‖) by fun_prop).continuousAt
      (x := 0) |>.eventually (gt_mem_nhds (show B * ‖(0:ℂ)‖ < 1 by simp))] with z hz
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (show 0 ≤ B*‖z‖ by positivity) hz)
    intro n
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (h n) (by positivity)

lemma identity_series (hu : ‖u‖ = 1) (hd : dio u C) (z : ℂ)
    (hz : Summable (fun n : ℕ => ‖a u v n * z^n‖))
    (hw : Summable (fun n : ℕ => ‖a u v n * (u*z)^n‖)) :
    H u v (u*z) * (1 + v*H u v z) = u*H u v z + (H u v z)^2 := by
  let f (n : ℕ) := a u v n * z^n
  let g (n : ℕ) := a u v n * (u*z)^n
  have hf : Summable f := hz.of_norm
  have hg : Summable g := hw.of_norm
  have b : u * (A u v (u*z) - A u v z) =
      z * (A u v z * (A u v z - (v*u) * A u v (u*z))) := by
    change u * ((∑' n, g n) - ∑' n, f n) =
      z * ((∑' n, f n) * ((∑' n, f n) - (v*u) * ∑' n, g n))
    rw [← tsum_mul_left (a := v*u), ← hf.tsum_sub (hg.mul_left _),
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.norm
        (hf.sub (hg.mul_left _)).norm,
      ← hg.tsum_sub hf, (hg.sub hf).tsum_eq_zero_add]
    have e : g 0 - f 0 = 0 := by simp [g,f]
    rw [e, zero_add, ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have h0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    have h1 := norm_pos_iff.mp (div_pos' hd (Nat.succ_pos n))
    dsimp only [f,g]
    rw [rec_a]
    field_simp
    simp only [mul_sum, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    obtain rfl : i+j = n := mem_antidiagonal.mp hij
    simp only [pow_add, mul_pow, pow_one]
    ring
  unfold H
  linear_combination z * b

set_option maxHeartbeats 600000 in
lemma local_rotation (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (hc : 0 < C) (hd : dio u C) :
    ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt (H u v) z ∧
      map (H u v) (𝓝 z) = 𝓝 (H u v z) ∧
      toMap (fam u v) ↑(H u v z) = ↑(H u v (u*z)) := by
  obtain ⟨ha,hs⟩ := converge hu hv hc hd
  have hh : AnalyticAt ℂ (H u v) 0 := analyticAt_id.mul ha
  have ha0 : A u v 0 = 1 := by
    have he := (hs.self_of_nhds.of_norm).tsum_eq_zero_add
    simpa [A, a] using he
  have hh0 : deriv (H u v) 0 ≠ 0 := by
    have e := ((hasDerivAt_id' (0:ℂ)).mul ha.differentiableAt.hasDerivAt).deriv
    change deriv ((fun x : ℂ => x) * A u v) 0 ≠ 0
    rw [e]; simp [ha0]
  have ht : Tendsto (fun z => u*z) (𝓝 0) (𝓝 0) := by
    have t : Continuous (fun z : ℂ => u*z) := by fun_prop
    simpa using t.tendsto 0
  have hn : ContinuousAt (fun z => 1 + v * H u v z) 0 :=
    continuousAt_const.add (continuousAt_const.mul hh.continuousAt)
  filter_upwards [hh.eventually_analyticAt, hh.deriv.continuousAt.eventually_ne hh0,
    hs, ht.eventually hs, hn.eventually_ne (by simp [H] : 1 + v * H u v 0 ≠ 0)]
    with z hz hd' hs' ht' hn'
  refine ⟨hz.continuousAt, hz.hasStrictDerivAt.map_nhds_eq hd', ?_⟩
  change 1 + v * H u v z ≠ 0 at hn'
  simp [toMap, fam, num, den, hn', div_eq_iff hn', ← identity_series hu hd z hs' ht']

lemma chord_le (x y : ℂ) : chord ↑x ↑y ≤ dist x y := by
  simp only [chord, dist_eq_norm]
  apply div_le_self (norm_nonneg _)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by simp))
    (Real.one_le_sqrt.mpr (by simp))

lemma fatou (F : OnePoint ℂ → OnePoint ℂ) (L : ℂ → ℂ) (hL : L 0 = 0)
    (hu : ‖u‖ = 1) (h : ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt L z ∧
      map L (𝓝 z) = 𝓝 (L z) ∧ F ↑(L z) = ↑(L (u*z))) :
    ∃ U : Set (OnePoint ℂ), IsOpen U ∧ (↑(0:ℂ) : OnePoint ℂ) ∈ U ∧ ∀ y ∈ U, Equi F y := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  have st (z : ℂ) (hz : z ∈ ball 0 r) (n : ℕ) : u^n*z ∈ closedBall 0 r := by
    simpa [mem_closedBall, dist_zero_right, norm_mul, norm_pow, hu] using
      (show ‖z‖ < r by simpa using hz).le
  have it (z : ℂ) (hz : z ∈ ball 0 r) (n : ℕ) :
      F^[n] ↑(L z) = ↑(L (u^n*z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, (hs (st z hz n)).2.2, pow_succ', mul_assoc]
  have im (z : ℂ) (hz : z ∈ ball 0 r) (s : Set ℂ) (hs' : s ∈ 𝓝 z) :
      OnePoint.some '' (L '' s) ∈ 𝓝 (↑(L z) : OnePoint ℂ) := by
    apply isOpenMap_coe.image_mem_nhds
    rw [← (hs (ball_subset_closedBall hz)).2.1]
    exact image_mem_map hs'
  have hm := im 0 (mem_ball_self hr) _ (ball_mem_nhds 0 hr)
  rw [hL] at hm
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp hm
  refine ⟨U,ho,h0,?_⟩
  intro y hy ε hε
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hU hy
  have hc : ContinuousOn L (closedBall 0 r) := fun x hx => (hs hx).1.continuousWithinAt
  obtain ⟨δ,hδ,hd⟩ := uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨_, im z hz _ (inter_mem (isOpen_ball.mem_nhds hz) (ball_mem_nhds z hδ)), ?_⟩
  rintro _ ⟨_,⟨w,⟨hw,hw'⟩,rfl⟩,rfl⟩ n
  rw [it z hz, it w hw]
  refine (chord_le _ _).trans_lt (hd _ (st z hz n) _ (st w hw n) ?_)
  rw [dist_comm, dist_eq_norm, ← mul_sub, norm_mul, norm_pow, hu, one_pow, one_mul, ← dist_eq_norm]
  exact hw'

lemma chord_small (hr : 0 < r) (y : OnePoint ℂ)
    (hy : chord y ↑(0:ℂ) < r/(1+r)) :
    ∃ z : ℂ, y = ↑z ∧ ‖z‖ < r := by
  cases y with
  | infty =>
    simp [chord] at hy
    linarith [(lt_div_iff₀ (by positivity : 0 < 1+r)).mp hy]
  | coe z =>
    refine ⟨z,rfl,?_⟩
    simp [chord] at hy
    have he : Real.sqrt (1+‖z‖^2) ≤ 1+‖z‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg z]⟩
    have a := (div_lt_div_iff₀ (by positivity : 0 < Real.sqrt (1+‖z‖^2))
      (by positivity : 0 < 1+r)).mp hy
    nlinarith

lemma repelling (hu : 1 < ‖u‖) (v : ℂ) : (↑(0:ℂ) : OnePoint ℂ) ∈ julia (fam u v) := by
  obtain ⟨K,hK,hK'⟩ := exists_between hu
  let F := toMap (fam u v)
  have h0 : Function.IsFixedPt F ↑(0:ℂ) := by simp [Function.IsFixedPt,F,toMap,num,den,fam]
  have h : ∀ᶠ z : ℂ in 𝓝 0, K < ‖(u+z)/(1+v*z)‖ ∧ 1+v*z ≠ 0 := by
    have h1 : ContinuousAt (fun z : ℂ => ‖(u+z)/(1+v*z)‖) 0 := by fun_prop (disch := simp)
    exact (h1.eventually (lt_mem_nhds (by simpa : K < ‖(u+0)/(1+v*0)‖))).and
      ((show ContinuousAt (fun z : ℂ => 1+v*z) 0 by fun_prop).eventually_ne (by simp))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  rintro ⟨U,_,hU,he⟩
  obtain ⟨V,hV,hv⟩ := he _ hU (r/(1+r)) (by positivity)
  have ha : ∀ᶠ z : ℂ in 𝓝[≠] 0, (↑z : OnePoint ℂ) ∈ V :=
    (continuous_coe.continuousAt.eventually hV).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hx'⟩ := (ha.and (show ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin)).exists
  have hb (n : ℕ) : ∃ z : ℂ, F^[n] ↑x = ↑z ∧ ‖z‖ < r := by
    have e : chord (F^[n] ↑(0:ℂ)) (F^[n] ↑x) < r/(1+r) := hv _ hx n
    rw [h0.iterate n] at e
    apply chord_small hr
    cases h' : F^[n] ↑x <;> rw [h'] at e <;> simpa [chord] using e
  have hg (n : ℕ) : ∀ z : ℂ, F^[n] ↑x = ↑z → K^n*‖x‖ ≤ ‖z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      obtain ⟨w,hw,hw'⟩ := hb n
      obtain ⟨hwK,hw0⟩ := hs (show w ∈ ball 0 r by simpa)
      rw [Function.iterate_succ_apply', hw] at hz
      simp [F,toMap,num,den,fam,hw0] at hz
      rw [← hz, show (u*w+w^2)/(1+v*w) = (u+w)/(1+v*w)*w by ring, norm_mul,
        pow_succ', mul_assoc]
      exact mul_le_mul hwK.le (ih _ hw) (by have : 0 < K := lt_trans zero_lt_one hK; positivity) (norm_nonneg _)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/‖x‖) hK
  obtain ⟨z,hz,hz'⟩ := hb n
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hx')).mp hn).not_ge ((hg n z hz).trans hz'.le)

lemma rat (h : u*v ≠ 1) : fam u v ∈ Rat₂ := by
  simp [Rat₂, fam, sub_ne_zero.mpr (Ne.symm h), mul_comm v u]

lemma cf (v : ℂ) : Continuous (fun z => fam z v) := by
  apply Continuous.prodMk _ continuous_const
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [fam, continuous_id', continuous_const]

lemma discontinuous (hu : ‖u‖ = 1) (hne : u*v ≠ 1)
    (hf : ∃ U : Set (OnePoint ℂ), IsOpen U ∧ (↑(0:ℂ) : OnePoint ℂ) ∈ U ∧
      ∀ y ∈ U, Equi (toMap (fam u v)) y) : ¬ JCont (fam u v) := by
  rintro hj
  obtain ⟨U,ho,h0,he⟩ := hf
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (continuous_coe.continuousAt.preimage_mem_nhds (ho.mem_nhds h0))
  obtain ⟨V,hV,h⟩ := hj (r/(1+r)) (by positivity)
  have ht : Tendsto (fun t : ℝ => (t:ℂ)*u) (𝓝[>] 1) (𝓝 u) := by
    have hc : Continuous (fun t : ℝ => (t:ℂ)*u) := by fun_prop
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have h1 := ((cf v).continuousAt.tendsto.comp ht).eventually hV
  have h2 := ht.eventually ((show ContinuousAt (fun z : ℂ => z*v) u by fun_prop).eventually_ne hne)
  obtain ⟨t,ht',ht1,ht2⟩ := ((show ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t from self_mem_nhdsWithin).and
    (h1.and h2)).exists
  have hn : 1 < ‖(t:ℂ)*u‖ := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact ht'.trans_le (le_abs_self _)
  obtain ⟨y,hy,hy'⟩ := (h _ ht1 (rat ht2)).2 _ (repelling hn v)
  obtain ⟨z,rfl,hz⟩ := chord_small hr y hy'
  exact hy ⟨U,ho,hs (by simpa using hz : z ∈ ball 0 r),he⟩

lemma quadratic_gap (N : ℕ) (hN : N ≠ 0) (p : ℤ) :
    1 ≤ |(N:ℝ)*√2 - p| * |N*√2 + p| := by
  have hi := irrational_sqrt_two.natCast_mul hN
  have h : (N:ℝ)*√2 + p ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr (hi.ne_int (-p))
  have e : ((N:ℝ)*√2 - p)*(N*√2 + p) = ↑(2*(N:ℤ)^2 - p^2 : ℤ) := by
    push_cast
    rw [mul_comm, ← sq_sub_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [← abs_mul, e]
  have b : 2*(N:ℤ)^2 - p^2 ≠ 0 := by
    intro hb
    rw [hb, Int.cast_zero] at e
    exact mul_ne_zero (sub_ne_zero.mpr (hi.ne_int p)) h e
  exact_mod_cast Int.one_le_abs b

lemma gap (q : ℚ) (n : ℕ) (hn : 0 < n) :
    let x := (n:ℝ)*(√2 + q)
    1 ≤ (5 * (q.den:ℝ)^2 * |x - round x|)*n := by
  intro x
  let p := round x * (q.den:ℤ) - n * q.num
  have hd := q.den_pos
  have e : (↑(n*q.den : ℕ):ℝ)*√2 - p = q.den * (x - round x) := by
    unfold p
    push_cast
    generalize round x = k
    unfold x
    rw [Rat.cast_def]
    field_simp
    ring
  have h1 : |(↑(n*q.den : ℕ):ℝ)*√2 - p| ≤ ↑(n*q.den : ℕ) := by
    rw [e, abs_mul, Nat.abs_cast, Nat.cast_mul, mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left ((abs_sub_round x).trans
      (by have : (1:ℝ) ≤ n := by exact_mod_cast hn
          linarith)) (Nat.cast_nonneg _)
  have h2 : |(↑(n*q.den : ℕ):ℝ)*√2 + p| ≤ 5*↑(n*q.den : ℕ) := by
    have a := mul_le_mul_of_nonneg_left (show √2 ≤ (2:ℝ) by
      rw [Real.sqrt_le_iff]; norm_num) (Nat.cast_nonneg (α := ℝ) (n*q.den))
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n*q.den)) (Real.sqrt_nonneg 2)]
  have b := (quadratic_gap _ (Nat.mul_pos hn hd).ne' p).trans
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  rw [e, abs_mul, Nat.abs_cast, Nat.cast_mul] at b
  linarith only [b]

open Real in
def rot (t : ℝ) := Complex.exp (Complex.I * ↑(2*π*t))

lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := by
  unfold rot
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

open Real in
lemma rot_bound (t : ℝ) : |t-round t| ≤ ‖rot t-1‖ := by
  have e : rot t = rot (t-round t) := by
    unfold rot
    rw [show Complex.I * (↑(2*π*(t-round t)) : ℂ) =
        Complex.I * ↑(2*π*t) - (round t:ℂ) * (2*↑π*Complex.I) by push_cast; ring,
      Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  rw [e, rot, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*π*(t-round t)/2 = π/2*(2*(t-round t)) by ring]
  have b := Real.le_sin_mul (show 0 ≤ 2*|t-round t| by positivity)
    (by linarith [abs_sub_round t])
  rcases le_total 0 (t-(round t:ℝ)) with h|h
  · rw [abs_of_nonneg h] at b ⊢
    exact le_trans (by linarith) (le_abs_self _)
  · rw [abs_of_nonpos h] at b ⊢
    rw [mul_neg, mul_neg, Real.sin_neg] at b
    exact le_trans (by linarith) (neg_le_abs _)

lemma rot_dio (q : ℚ) : dio (rot (√2 + q)) (5*(q.den:ℝ)^2) := by
  intro n hn
  have e : rot (√2 + q)^n = rot (n*(√2 + q)) := by
    unfold rot
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [e]
  exact (gap q n hn).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rot_bound _) (by positivity)) (Nat.cast_nonneg _))

lemma family_X (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (hne : u*v ≠ 1) :
    fam u v ∈ X₂ := by
  refine ⟨mem_closure_iff_nhds.mpr ?_, rat hne⟩
  intro V hV
  let t := u.arg / (2*Real.pi) - √2
  let f (x : ℝ) := rot (√2 + x)
  have ht : f t = u := by
    have e := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at e
    unfold f t rot
    rw [show 2*Real.pi*(√2 + (u.arg / (2*Real.pi) - √2)) = u.arg by
      field_simp; ring, mul_comm, e]
  have hc : Continuous f := by unfold f rot; fun_prop
  have ha : ∀ᶠ x in 𝓝 t, fam (f x) v ∈ V ∧ f x * v ≠ 1 := by
    have b := hc.tendsto t
    rw [ht] at b
    exact (((cf v).continuousAt.tendsto.comp b).eventually hV).and
      (b.eventually ((show ContinuousAt (fun z : ℂ => z*v) u by fun_prop).eventually_ne hne))
  obtain ⟨_,⟨ha1,ha2⟩,q,rfl⟩ :=
    mem_closure_iff_nhds.mp (Rat.denseRange_cast t) _ ha
  have hq := rot_norm (√2 + q)
  have hd := q.den_pos
  exact ⟨_,ha1,rat ha2,discontinuous hq ha2
    (fatou _ (H (f q) v) (by simp [H]) hq
      (local_rotation hq hv (by positivity) (rot_dio q)))⟩

lemma quad_mult (c x : ℂ) : mult (quad c) ↑x = 2*x := by
  simp [mult, num, den, quad]

lemma quad_pair (c a b k : ℂ)
    (h : ∀ x : ℂ, c + x^2 - x = k*((x-a)*(x-b))) :
    2*a+2*b = 2 ∧ 2*a*(2*b) = 4*c := by
  have hk : k = 1 := by linear_combination h 0 - h 1 / 2 - h (-1) / 2
  subst k
  constructor
  · linear_combination h 1 - h (-1)
  · linear_combination -4 * h 0

set_option maxHeartbeats 800000 in
lemma quad_unique (c : ℂ) (p : ℂ × ℂ) (hp : HasCoord (quad c) p) : p = (2,4*c) := by
  obtain ⟨z,⟨k,hk,h⟩,rfl⟩ := hp
  generalize z 0 = x, z 1 = y, z 2 = w at *
  have hi : mult (quad c) ∞ = 0 := by simp [mult,quad]
  simp [num,den,quad] at h
  cases x <;> cases y <;> cases w <;>
    simp only [lin,one_mul,mul_one] at h
  all_goals first
    | simpa [hi,quad_mult] using quad_pair _ _ _ _ h
    | exact False.elim ((one_ne_zero : (1:ℂ) ≠ 0) (by linear_combination -h 0 + h 1 / 2 + h (-1) / 2))
    | exact False.elim (hk (by linear_combination -h 0 / 2 + h 1 / 2 + h (-1) / 6 - h 2 / 6))

lemma quad_exist (c : ℂ) : HasCoord (quad c) (2,4*c) := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (1-4*c) (show 0 < 2 by decide)
  refine ⟨![↑((1+d)/2), ↑((1-d)/2), ∞], ⟨1,one_ne_zero,?_⟩, ?_⟩
  · intro x
    simp [num,den,quad,lin]
    linear_combination hd / 4
  · have hi : mult (quad c) ∞ = 0 := by simp [mult,quad]
    simp [hi,quad_mult]
    constructor
    · ring
    · linear_combination hd

lemma mult_fam (u v z : ℂ) (hz : 1+v*z ≠ 0) :
    mult (fam u v) ↑z = ((u+2*z)*(1+v*z) - (u*z+z^2)*v)/(1+v*z)^2 := by
  simp [mult,num,den,fam]
  have h := hasDerivAt_id' z
  simpa using (((h.const_mul u).fun_add (h.pow 2)).fun_div
    ((h.const_mul v).const_add 1) hz).deriv

lemma coord (t : ℂ) (hne : u*v ≠ 1) (ht : t*(1-u*v) = 2-u-v) :
    HasCoord (fam u v) (u+v+t,u*v+(u+v)*t) := by
  have h0 : mult (fam u v) ↑(0:ℂ) = u := by rw [mult_fam _ _ _ (by simp)]; ring
  have hi : mult (fam u v) ∞ = v := by simp [mult,fam]
  have hn : 1-u*v ≠ 0 := sub_ne_zero.mpr hne.symm
  by_cases hv : v = 1
  · subst v
    have et : t = 1 := mul_right_cancel₀ hn (by linear_combination ht)
    subst t
    refine ⟨![↑(0:ℂ), ∞, ∞],⟨u-1,sub_ne_zero.mpr (by simpa using hne),?_⟩,?_⟩
    · intro x; simp [fam,num,den,lin]; ring
    · simp [h0,hi]; ring
  · have hv' : 1-v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    let z := (1-u)/(1-v)
    have hz : 1+v*z = (1-u*v)/(1-v) := by unfold z; field_simp; ring
    have hz' : 1+v*z ≠ 0 := by rw [hz]; exact div_ne_zero hn hv'
    have hm : mult (fam u v) ↑z = t := by
      rw [mult_fam _ _ _ hz', hz, (eq_div_iff hn).mpr ht]
      unfold z
      field_simp
      ring
    refine ⟨![↑(0:ℂ), ∞, ↑z],⟨1-v,hv',?_⟩,?_⟩
    · intro x; simp [fam,num,den,lin,z]; field_simp; ring
    · simp [h0,hi,hm]; ring

end Siegel
end

open Siegel

theorem OMA.solution : type_of% @OMA.S_mo_83274.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    refine ⟨by simp [Rat₂,quad], fun p => ⟨quad_unique c p, ?_⟩⟩
    rintro rfl
    exact quad_exist c
  · intro u v t hu hv hne ht
    have hx := family_X hu hv hne
    have hp := coord t hne ht
    exact ⟨hx,hp,_,hx,hp⟩
  · intro u hu
    have hne : u * 0 ≠ 1 := by simp
    refine ⟨fam u 0, family_X hu (by simp) hne, ?_⟩
    simpa only [add_zero, mul_zero, zero_add, add_sub_cancel] using
      coord (2-u) hne (by ring)

