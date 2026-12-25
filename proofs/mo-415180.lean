import OMAStatements.S_mo_415180

-- Problem: mo-415180
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_415180 MeasureTheory
open scoped ContDiff
noncomputable section
namespace Scaling
variable {d : ℕ} {ι : Type} [Fintype ι]
def monoVal (m : ι →₀ ℕ) (a : ι → ℝ) : ℝ := ∏ i, a i ^ m i

-- Doubling a single component separates any two different exponent vectors.
-- Subtract a multiple of the original sum to eliminate one competitor at a time.
lemma separate {V : Type} [AddCommGroup V] [Module ℝ V] (K : Submodule ℝ V)
    (s : Finset (ι →₀ ℕ)) (v : (ι →₀ ℕ) → V) (m : ι →₀ ℕ) (hm : m ∈ s)
    (h : ∀ a, (∑ n ∈ s, monoVal n a • v n) ∈ K) : v m ∈ K := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases hs : ∀ n ∈ s, n = m
    · have he : s = {m} := Finset.ext fun n => by simp; exact ⟨hs n, by rintro rfl; exact hm⟩
      simpa [he, monoVal] using h (fun _ => 1)
    push Not at hs
    obtain ⟨n, hn, hne⟩ := hs
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ n i := by
      by_contra! he
      exact hne (Finsupp.ext he).symm
    let c (k : ι →₀ ℕ) := (2 : ℝ) ^ k i - 2 ^ n i
    have hc : c m ≠ 0 := sub_ne_zero.mpr ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne hi)
    apply (K.smul_mem_iff hc).mp
    apply ih (s.erase n) (Finset.erase_ssubset hn) (fun k => c k • v k) (Finset.mem_erase.mpr ⟨hne.symm, hm⟩)
    intro a
    let b (j : ι) := if j = i then (2:ℝ) else 1
    have hb (k : ι →₀ ℕ) : monoVal k (b * a) = 2 ^ k i * monoVal k a := by
      simp only [monoVal, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single i (f := fun j => b j ^ k j)]
      · simp [b]
      · intro j _ hj; simp [b, hj]
      · simp
    have hh := K.sub_mem (h (b * a)) (K.smul_mem ((2:ℝ)^n i) (h a))
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ hn] at hh
    simp only [hb, smul_smul, sub_self, add_zero] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul, ← sub_smul]
    congr 1
    unfold c
    ring

def integrand (m : ι →₀ ℕ) (φ : ι → Sp d → ℝ) (x : Sp d) :=
  monoVal m (fun i => φ i x)

lemma mono_cont (m : ι →₀ ℕ) {φ : ι → Sp d → ℝ} (h : IsTest φ) :
    Continuous (integrand m φ) := by
  exact continuous_finsetProd _ fun i _ => (h i).1.continuous.pow _

lemma mono_compact {m : ι →₀ ℕ} (hm : m ≠ 0) {φ : ι → Sp d → ℝ} (h : IsTest φ) :
    HasCompactSupport (integrand m φ) := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
  apply (h i).2.mono
  intro x hx he
  apply hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [he, show m i ≠ 0 from hi])

def bump (d : ℕ) : ContDiffBump (0 : Sp d) := ⟨1, 2, by norm_num, by norm_num⟩

lemma bump_one : bump d 0 = 1 := (bump d).one_of_mem_closedBall (by simp [bump])

def fields (d : ℕ) (a : ι → ℝ) (i : ι) (x : Sp d) := a i * bump d x

lemma fields_test (a : ι → ℝ) : IsTest (fields d a) := by
  intro i
  exact ⟨contDiff_const.mul (bump d).contDiff,
    (bump d).hasCompactSupport.comp_left (g := fun t => a i * t) (mul_zero _)⟩

def moment (d : ℕ) (m : ι →₀ ℕ) := ∫ x, integrand m (fun _ => ⇑(bump d)) x

lemma moment_pos {m : ι →₀ ℕ} (hm : m ≠ 0) : 0 < moment d m := by
  have ht : IsTest (fun _ : ι => ⇑(bump d)) := fun _ =>
    ⟨(bump d).contDiff, (bump d).hasCompactSupport⟩
  apply (mono_cont m ht).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (mono_compact hm ht) _ (x := 0)
  · simp [integrand, monoVal, bump_one]
  · exact fun x => Finset.prod_nonneg fun i _ => pow_nonneg (bump d).nonneg _

lemma change_var (f : Sp d → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, f (r • x)) = (r ^ (d : ℝ))⁻¹ * ∫ x, f x := by
  simpa [Sp] using Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le)

lemma rfactor (w : ι → ℝ) (m : ι →₀ ℕ) (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    monoVal m (fun i => r ^ w i * a i) = r ^ wt w m * monoVal m a := by
  simp only [monoVal, wt, mul_pow, Finset.prod_mul_distrib, Real.rpow_sum_of_pos hr]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm, Real.rpow_mul_natCast hr.le]

lemma eval_formula (P : MvPolynomial ι ℝ) (a : ι → ℝ) :
    MvPolynomial.eval a P = ∑ m ∈ P.support, P.coeff m * monoVal m a := by
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro m _
  exact congrArg (P.coeff m * ·) (Finsupp.prod_fintype m (fun i n => a i ^ n) (by simp))

-- The constant term is excluded so every term of the expansion is integrable.
lemma nonconstant {P : MvPolynomial ι ℝ} (h0 : P.coeff 0 = 0)
    {m : ι →₀ ℕ} (hm : m ∈ P.support) : m ≠ 0 := by
  rintro rfl
  exact MvPolynomial.mem_support_iff.mp hm h0

lemma pot_scale (P : MvPolynomial ι ℝ) (h0 : P.coeff 0 = 0)
    (w : ι → ℝ) {φ : ι → Sp d → ℝ} (ht : IsTest φ) {r : ℝ} (hr : 0 < r) :
    pot P (dil w r φ) =
      ∑ m ∈ P.support, (P.coeff m * ∫ x, integrand m φ x) * r ^ (wt w m - (d:ℝ)) := by
  let F (m : ι →₀ ℕ) (x : Sp d) := (P.coeff m * r ^ wt w m) * integrand m φ x
  have hi (m) (hm : m ∈ P.support) : Integrable (F m) :=
    ((mono_cont m ht).integrable_of_hasCompactSupport (mono_compact (nonconstant h0 hm) ht)).const_mul _
  have he (x : Sp d) : MvPolynomial.eval (fun i => dil w r φ i x) P =
      ∑ m ∈ P.support, F m (r • x) := by
    rw [eval_formula]
    apply Finset.sum_congr rfl
    intro m _
    unfold dil F integrand
    rw [rfactor w m (fun i => φ i (r • x)) hr, mul_assoc]
  unfold pot
  simp_rw [he]
  rw [change_var (fun x => ∑ m ∈ P.support, F m x) hr, integral_finsetSum _ hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold F
  rw [integral_const_mul, Real.rpow_sub hr]
  ring

lemma int_fields (a : ι → ℝ) (m : ι →₀ ℕ) :
    (∫ x, integrand m (fields d a) x) = monoVal m a * moment d m := by
  simp only [integrand, monoVal, fields, mul_pow, Finset.prod_mul_distrib, moment, integral_const_mul]

abbrev Radius := {r : ℝ // 0 < r}

def power (e : ℝ) (r : Radius) : ℝ := r.val ^ e

def bounded : Submodule ℝ (Radius → ℝ) where
  carrier := {f | ∃ B : ℝ, ∀ r : Radius, 1 ≤ r.val → |f r| ≤ B}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨B, hb⟩ ⟨C, hc⟩
    exact ⟨B+C, fun r hr => (abs_add_le _ _).trans (add_le_add (hb r hr) (hc r hr))⟩
  smul_mem' := by
    rintro c f ⟨B, hb⟩
    refine ⟨|c| * B, fun r hr => ?_⟩
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hb r hr) (abs_nonneg c)

def invariant : Submodule ℝ (Radius → ℝ) where
  carrier := {f | ∀ r, f r = f ⟨1, one_pos⟩}
  zero_mem' := fun _ => rfl
  add_mem' := fun {f g} hf hg r => congrArg₂ (· + ·) (hf r) (hg r)
  smul_mem' := fun c f hf r => congrArg (c * ·) (hf r)

lemma bounded_power (e : ℝ) : power e ∈ bounded ↔ e ≤ 0 := by
  constructor
  · rintro ⟨B, hb⟩
    by_contra! he
    obtain ⟨r, hr, hB⟩ := ((Filter.eventually_ge_atTop (1:ℝ)).and
      ((tendsto_rpow_atTop he).eventually (Filter.eventually_gt_atTop B))).exists
    exact hB.not_ge ((le_abs_self _).trans (hb ⟨r, by linarith⟩ hr))
  · intro he
    refine ⟨1, fun r hr => ?_⟩
    rw [power, abs_of_pos (Real.rpow_pos_of_pos r.property _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hr he

lemma invariant_power (e : ℝ) : power e ∈ invariant ↔ e = 0 := by
  constructor
  · intro h
    apply (Real.rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp
    simpa [power] using h ⟨2, by norm_num⟩
  · rintro rfl r
    simp [power]

-- Apply separation to dilation orbits of fields with a common bump profile.
-- The submodule can encode boundedness or constancy on the positive radii.
def orbit (w : ι → ℝ) (S : (ι → Sp d → ℝ) → ℝ) (φ : ι → Sp d → ℝ) (r : Radius) :=
  S (dil w r.val φ)

lemma uv_iff (w : ι → ℝ) (S : (ι → Sp d → ℝ) → ℝ) :
    UVBounded d w S ↔ ∀ φ, IsTest φ → orbit w S φ ∈ bounded := by
  constructor
  · intro h φ ht
    obtain ⟨B, hb⟩ := h φ ht
    exact ⟨B, fun r => hb r.val⟩
  · intro h φ ht
    obtain ⟨B, hb⟩ := h φ ht
    exact ⟨B, fun r hr => hb ⟨r, by linarith⟩ hr⟩

lemma inv_iff (w : ι → ℝ) (S : (ι → Sp d → ℝ) → ℝ) :
    ScaleInv d w S ↔ ∀ φ, IsTest φ → orbit w S φ ∈ invariant := by
  have hone (φ : ι → Sp d → ℝ) : dil w 1 φ = φ := by funext i x; simp [dil]
  constructor
  · intro h φ ht r
    exact (h φ ht _ r.property).trans (h φ ht 1 one_pos).symm
  · intro h φ ht r hr
    simpa only [orbit, hone] using h φ ht ⟨r, hr⟩

lemma criterion (K : Submodule ℝ (Radius → ℝ)) (P : MvPolynomial ι ℝ)
    (h0 : P.coeff 0 = 0) (w : ι → ℝ) :
    (∀ φ : ι → Sp d → ℝ, IsTest φ → orbit w (pot P) φ ∈ K) ↔
    ∀ m ∈ P.support, power (wt w m - (d:ℝ)) ∈ K := by
  constructor
  · intro h m hm
    let v (n : ι →₀ ℕ) := (P.coeff n * moment d n) • power (wt w n - (d:ℝ))
    have hn := mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
      (moment_pos (d := d) (nonconstant h0 hm)).ne'
    apply (K.smul_mem_iff hn).mp
    apply separate K P.support v m hm
    intro a
    convert h (fields d a) (fields_test a) using 1
    funext r
    rw [Finset.sum_apply, orbit, pot_scale P h0 w (fields_test a) r.property]
    apply Finset.sum_congr rfl
    intro n _
    rw [int_fields]
    simp only [v, Pi.smul_apply, smul_eq_mul, power]
    ring
  · intro h φ ht
    have he : orbit w (pot P) φ = ∑ m ∈ P.support,
        (P.coeff m * ∫ x, integrand m φ x) • power (wt w m - (d:ℝ)) := by
      funext r
      rw [Finset.sum_apply]
      exact pot_scale P h0 w ht r.property
    rw [he]
    exact K.sum_mem fun m hm => K.smul_mem _ (h m hm)

lemma pot_uv (d : ℕ) (w : ι → ℝ) (P : MvPolynomial ι ℝ) (h0 : P.coeff 0 = 0) :
    UVBounded d w (pot P) ↔ ∀ m ∈ P.support, wt w m ≤ d := by
  rw [uv_iff, criterion bounded P h0]
  simp only [bounded_power, sub_nonpos]

lemma pot_inv (d : ℕ) (w : ι → ℝ) (P : MvPolynomial ι ℝ) (h0 : P.coeff 0 = 0) :
    ScaleInv d w (pot P) ↔ ∀ m ∈ P.support, wt w m = d := by
  rw [inv_iff, criterion invariant P h0]
  simp only [invariant_power, sub_eq_zero]

lemma deriv_scale (s r : ℝ) {φ : ι → Sp d → ℝ} (ht : IsTest φ) (i : ι) (x : Sp d) :
    fderiv ℝ (dil (fun _ => s) r φ i) x =
    (r ^ s * r) • fderiv ℝ (φ i) (r • x) := by
  have h := ((ht i).1.differentiable (by simp) (r • x)).hasFDerivAt
  have h' := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul r
  refine ((h.comp x h').const_mul (r ^ s)).fderiv.trans ?_
  ext y
  simp [mul_assoc]

lemma kin_scale (s : ℝ) {φ : ι → Sp d → ℝ} (ht : IsTest φ) {r : ℝ} (hr : 0 < r) :
    kin (dil (fun _ => s) r φ) = r ^ (2*s+2-(d:ℝ)) * kin φ := by
  have he : r ^ (2*s+2-(d:ℝ)) = (r ^ s * r)^2 / r ^ (d:ℝ) := by
    rw [show 2*s+2 = (s+1)+(s+1) by ring, Real.rpow_sub hr, Real.rpow_add hr,
      Real.rpow_add hr, Real.rpow_one, sq]
  unfold kin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [deriv_scale s r ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos hr s) hr), mul_pow]
  rw [integral_const_mul, change_var (fun y => ‖fderiv ℝ (φ i) y‖ ^ 2) hr, he]
  ring

lemma kin₁_scale (s : ℝ) (G : ι → ι → Fin d → ℝ) {φ : ι → Sp d → ℝ}
    (ht : IsTest φ) {r : ℝ} (hr : 0 < r) :
    kin₁ G (dil (fun _ => s) r φ) = r ^ (2*s+1-(d:ℝ)) * kin₁ G φ := by
  let F (ψ : ι → Sp d → ℝ) (x : Sp d) :=
    ∑ i, ∑ j, ∑ μ, G i j μ * (ψ i x * fderiv ℝ (ψ j) x (EuclideanSpace.single μ 1))
  have he (x : Sp d) : F (dil (fun _ => s) r φ) x = r ^ (2*s+1) * F φ (r • x) := by
    unfold F
    simp only [Finset.mul_sum, deriv_scale s r ht, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun μ _ => ?_
    rw [show 2*s+1 = s+(s+1) by ring, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]
    unfold dil
    ring
  change (∫ x, F (dil (fun _ => s) r φ) x) = _ * ∫ x, F φ x
  simp_rw [he]
  rw [integral_const_mul, change_var _ hr, Real.rpow_sub hr]
  ring

-- In positive dimension the bump is not constant, hence has nonzero gradient somewhere.
lemma kin_witness (hd : 1 ≤ d) :
    ∃ φ : Unit → Sp d → ℝ, IsTest φ ∧ kin φ ≠ 0 := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let f : Sp d → ℝ := bump d
  have hf : ContDiff ℝ ∞ f := (bump d).contDiff
  have hc : HasCompactSupport f := (bump d).hasCompactSupport
  have hn : ∃ x, fderiv ℝ f x ≠ 0 := by
    by_contra! h
    obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ (Sp d) (bump d).rOut
    have he := is_const_of_fderiv_eq_zero (hf.differentiable (by simp)) h 0 y
    have hz : bump d y = 0 := (bump d).zero_of_le_dist (by simpa using hy.le)
    simp [f, hz, bump_one] at he
  obtain ⟨x, hx⟩ := hn
  refine ⟨fun _ => f, fun _ => ⟨hf, hc⟩, ?_⟩
  simp only [kin, Fintype.sum_unique]
  apply ne_of_gt
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
  · exact (hf.continuous_fderiv (by simp)).norm.pow 2
  · exact (hc.fderiv ℝ).comp_left (g := fun a => ‖a‖ ^ 2) (by simp)
  · exact fun y => sq_nonneg _
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)

lemma scale_iff (s k : ℝ) (S : (ι → Sp d → ℝ) → ℝ)
    (hne : ∃ φ, IsTest φ ∧ S φ ≠ 0)
    (h : ∀ φ, IsTest φ → ∀ r : ℝ, 0 < r →
      S (dil (fun _ => s) r φ) = r ^ (2*s+k-(d:ℝ)) * S φ) :
    ScaleInv d (fun _ => s) S ↔ s = ((d:ℝ) - k) / 2 := by
  constructor
  · intro hi
    obtain ⟨φ, ht, hn⟩ := hne
    have he := (h φ ht 2 (by norm_num)).symm.trans (hi φ ht 2 (by norm_num))
    have hp : (2:ℝ) ^ (2*s+k-(d:ℝ)) = 2 ^ (0:ℝ) := by
      apply mul_right_cancel₀ hn
      simpa using he
    have := (Real.rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp hp
    linarith
  · intro hs φ ht r hr
    rw [h φ ht r hr, show 2*s+k-(d:ℝ) = 0 by linarith, Real.rpow_zero, one_mul]

lemma action_uv (P : MvPolynomial ι ℝ) :
    let w := fun _ : ι => ((d:ℝ)-2)/2
    UVBounded d w (fun φ => 1/2 * kin φ + pot P φ) ↔ UVBounded d w (pot P) := by
  intro w
  have he (φ : ι → Sp d → ℝ) (ht : IsTest φ) (r : ℝ) (hr : 1 ≤ r) :
      kin (dil w r φ) = kin φ := by
    rw [kin_scale _ ht (by linarith : 0 < r),
      show 2*(((d:ℝ)-2)/2)+2-(d:ℝ) = 0 by ring, Real.rpow_zero, one_mul]
  constructor
  · intro h φ ht
    obtain ⟨B, hb⟩ := h φ ht
    refine ⟨B + |1/2 * kin φ|, fun r hr => ?_⟩
    specialize hb r hr
    simp only [he φ ht r hr] at hb
    rw [abs_le] at hb ⊢
    constructor <;> linarith [le_abs_self (1/2 * kin φ), neg_le_abs (1/2 * kin φ)]
  · intro h φ ht
    obtain ⟨B, hb⟩ := h φ ht
    refine ⟨|1/2 * kin φ| + B, fun r hr => ?_⟩
    simp only [he φ ht r hr]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hb r hr))

lemma finite_weights (d : ℕ) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    {m : ι →₀ ℕ | wt w m ≤ d}.Finite := by
  classical
  let f : (ι →₀ ℕ) → (ι → ℕ) := fun m i => m i
  apply Set.Finite.of_finite_image (f := f) _ (fun _ _ _ _ he => Finsupp.ext (congrFun he))
  apply (Set.finite_Iic (fun i => ⌊(d:ℝ) / w i⌋₊)).subset
  rintro _ ⟨m, hm, rfl⟩ i
  apply Nat.le_floor
  apply (le_div_iff₀ (hw i)).mpr
  exact (Finset.single_le_sum (f := fun j => (m j : ℝ) * w j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j).le) (Finset.mem_univ i)).trans hm

lemma degree_iff (d : ℕ) (P : MvPolynomial ι ℝ) :
    (∀ m ∈ P.support, wt (fun _ => ((d:ℝ)-2)/2) m ≤ d) ↔
    (P.totalDegree : ℝ) * ((d:ℝ)-2) ≤ 2*d := by
  let deg (m : ι →₀ ℕ) := m.sum fun _ e => e
  have he (m : ι →₀ ℕ) : wt (fun _ => ((d:ℝ)-2)/2) m =
      (deg m : ℝ) * ((d:ℝ)-2)/2 := by
    unfold wt deg
    rw [Finsupp.sum_fintype _ _ (by simp), Nat.cast_sum, ← Finset.sum_mul]
    ring
  constructor
  · intro h
    by_cases hs : P.support.Nonempty
    · obtain ⟨m, hm, hd⟩ := Finset.exists_mem_eq_sup P.support hs deg
      change P.totalDegree = deg m at hd
      rw [hd]
      specialize h m hm
      rw [he] at h
      linarith
    · simp [MvPolynomial.totalDegree, Finset.not_nonempty_iff_eq_empty.mp hs]
  · intro h m hm
    rw [he]
    by_cases hd : 0 ≤ (d:ℝ)-2
    · have hl : (deg m : ℝ) ≤ P.totalDegree := Nat.cast_le.mpr (MvPolynomial.le_totalDegree hm)
      linarith [mul_le_mul_of_nonneg_right hl hd]
    · have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (deg m)) (le_of_not_ge hd)
      linarith [Nat.cast_nonneg (α := ℝ) d]

end Scaling

open Scaling

theorem OMA.solution : type_of% @OMA.S_mo_415180.main := by
  intro d hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact scale_iff s 2 kin (kin_witness hd) fun _ ht _ hr => kin_scale s ht hr
  · intro ι _ G hne s
    exact scale_iff s 1 (kin₁ G) hne fun _ ht _ hr => kin₁_scale s G ht hr
  · intro ι _ w P h0
    exact ⟨pot_uv d w P h0, pot_inv d w P h0⟩
  · intro ι _ w hw
    exact finite_weights d w hw
  · intro ι _ P h0
    exact (action_uv P).trans ((pot_uv d _ P h0).trans (degree_iff d P))
  · intro α β _ _ P h0
    rw [pot_uv d _ P h0]
    apply forall_congr'
    intro m
    apply forall_congr'
    intro _
    simp only [wt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_mul, Nat.cast_sum]
    constructor <;> intro h <;> linarith

