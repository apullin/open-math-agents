import OMAStatements.S_mo_281755

-- Problem: mo-281755
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_281755 Set Filter Topology MeasureTheory
noncomputable section
namespace HopfExample

variable {X U B : Type} [Zero U] [AddCommGroup B]

lemma length_mono {esc : Set (ℝ → X × U)} {q r : Values X U}
    (hq : CompleteLength esc q) (h : q ≤ r) : CompleteLength esc r := by
  intro c hc
  apply top_unique
  rw [← hq c hc]
  exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (Real.sqrt_le_sqrt (h (c t).1 (c t).2))

lemma criterion (θ : B →+ Values X U) (K : B) (forms : Set (Values X U))
    (hf : ∀ b, θ b ∈ forms) (esc : Set (ℝ → X × U)) (σ : X → Set (Values X U)) :
    Uniform θ K forms σ esc ↔ CurvatureCriterion θ K σ esc := by
  constructor
  · rintro ⟨E,m,φ,_,_,hma,hp,hc,he⟩
    refine ⟨m • E - K, ?_⟩
    rw [map_sub, map_nsmul, add_sub_cancel]
    refine ⟨?_, length_mono hc ?_, ?_⟩
    · intro x
      have ha := (hp x).1
      have hb := (he x).1
      simp only [Pi.sub_apply] at *
      exact ⟨by linarith, fun v hv => by
        have h := (hp x).2 v hv
        have g := (he x).2 v hv
        simp only [Pi.sub_apply] at h g
        linarith⟩
    · intro x v
      simp only [Pi.sub_apply, sub_le_sub_iff_right]
      by_cases hv : v = 0
      · subst v
        exact (sub_eq_zero.mp (he x).1).ge
      exact (sub_pos.mp ((he x).2 v hv)).le
    · intro p
      obtain ⟨a,ha,hs⟩ := hma p
      exact ⟨a,ha,fun x hx v hv => (hs x hx v hv).trans (sub_pos.mp ((he x).2 v hv))⟩
  · rintro ⟨L,hp,hc,hm⟩
    refine ⟨K + L + L, 1, θ K + θ L, one_pos, by rw [← map_add]; apply hf, hm, ?_⟩
    rw [add_sub_cancel_left, one_smul, map_add, map_add, add_sub_cancel_left]
    exact ⟨hp,hc,hp⟩

lemma unrestricted (θ : B →+ Values X U) (K : B) (forms : Set (Values X U))
    (hf : ∀ b, θ b ∈ forms) (esc : Set (ℝ → X × U)) :
    Uniform θ K forms (fun _ => forms) esc ↔
      ∃ L : B, Positive (θ L) ∧ CompleteLength esc (θ L) := by
  rw [criterion θ K forms hf]
  constructor
  · rintro ⟨L,hp,hc,_⟩
    exact ⟨L,hp,hc⟩
  · rintro ⟨L,hp,hc⟩
    refine ⟨L,hp,hc,fun p => ⟨θ K,hf K,fun x _ v hv => ?_⟩⟩
    exact lt_add_of_pos_right _ ((hp x).2 v hv)

-- Logarithmic polar coordinates turn deck transformations into integer translations.

abbrev S := Metric.sphere (0 : V) 1
abbrev C := AddCircle (1 : ℝ)
abbrev Z := AddSubgroup.zmultiples (1 : ℝ)

def polar : P ≃ₜ S × ℝ :=
  (homeomorphUnitSphereProd V).trans ((Homeomorph.refl _).prodCongr Real.expOrderIso.symm.toHomeomorph)

def project : S × ℝ → S × C := Prod.map id ((↑) : ℝ → C)

lemma proj_surj : Function.Surjective project :=
  Function.Surjective.prodMap Function.surjective_id QuotientAddGroup.mk_surjective

lemma proj_cover : IsCoveringMap project := by
  letI : AddAction Z (S × ℝ) := {
    vadd := fun g x => (x.1, g +ᵥ x.2)
    zero_vadd := by intro x; exact Prod.ext rfl (zero_vadd Z x.2)
    add_vadd := by intro a b x; exact Prod.ext rfl (add_vadd a b x.2) }
  have hc := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  have ho := AddCircle.isCoveringMap_coe (1 : ℝ)
  apply IsAddQuotientCoveringMap.isCoveringMap project Z
  refine { toIsQuotientMap := (IsOpenMap.id.prodMap ho.isOpenMap).isQuotientMap
              (continuous_id.prodMap ho.continuous) proj_surj
           continuous_const_vadd := ?_
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro g
    change Continuous (fun x : S × ℝ => (x.1, g.val + x.2))
    fun_prop
  · intro a b
    change (a.1, (a.2 : C)) = (b.1, (b.2 : C)) ↔ ∃ g : Z, (b.1, g +ᵥ b.2) = a
    rw [Prod.mk.injEq, hc.apply_eq_iff_mem_orbit, AddAction.mem_orbit_iff]
    constructor
    · rintro ⟨he,g,hg⟩
      exact ⟨g, Prod.ext he.symm hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨(congrArg Prod.fst hg).symm, g, congrArg Prod.snd hg⟩
  · intro x
    obtain ⟨U,hu,hd⟩ := hc.disjoint x.2
    refine ⟨Prod.snd ⁻¹' U, continuous_snd.continuousAt hu, ?_⟩
    rintro g ⟨_,⟨y,hy,rfl⟩,hg⟩
    exact hd g ⟨_,⟨y.2,hy,rfl⟩,hg⟩

lemma norm_deck {z : V} (hz : z ≠ 0) (m : ℤ) :
    Real.log ‖deck m z‖ = (m : ℝ) + Real.log ‖z‖ := by
  rw [deck, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hz), Real.log_exp]

lemma snd_polar (z : P) : (polar z).2 = Real.log ‖z.val‖ := by
  rw [Real.log_of_pos (norm_pos_iff.mpr z.property)]
  change Real.expOrderIso.symm ((homeomorphUnitSphereProd V z).2) = _
  congr 1
  exact Subtype.ext (div_one _)

lemma recover (z : P) : Real.exp (polar z).2 • (polar z).1.val = z.val := by
  exact congrArg Subtype.val (polar.symm_apply_apply z)

lemma orbit (z w : P) :
    project (polar w) = project (polar z) ↔ ∃ m : ℤ, w.val = deck m z.val := by
  change ((polar w).1, ((polar w).2 : C)) = ((polar z).1, ((polar z).2 : C)) ↔ _
  rw [Prod.mk.injEq, eq_comm (a := ((polar w).2 : C)), QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨he,m,hm⟩
    rw [zsmul_eq_mul, mul_one] at hm
    refine ⟨m, ?_⟩
    rw [← recover w, ← recover z, he, deck, smul_smul, ← Real.exp_add, hm]
    congr 2
    ring
  · rintro ⟨m,hm⟩
    have h : (polar w).2 = (m : ℝ) + (polar z).2 := by
      rw [snd_polar, snd_polar, hm, norm_deck z.property]
    refine ⟨?_,m, by rw [zsmul_eq_mul, mul_one, h]; ring⟩
    apply Subtype.ext
    apply smul_right_injective V (Real.exp_pos (polar w).2).ne'
    dsimp only
    rw [recover w, h, Real.exp_add, mul_smul, recover z, hm]
    rfl

lemma charts (u : V → V) (z : V) (hz : z ≠ 0) (hu : ContinuousAt u z)
    (h : ∀ᶠ w in 𝓝 z, ∃ m : ℤ, u w = deck m w) : DifferentiableAt ℂ u z := by
  obtain ⟨m, hm⟩ := h.self_of_nhds
  have hn : u z ≠ 0 := hm.symm ▸ smul_ne_zero (Real.exp_pos _).ne' hz
  let g (w : V) := Real.log ‖u w‖ - Real.log ‖w‖
  have hc : ContinuousAt g z :=
    (hu.norm.log (norm_ne_zero_iff.mpr hn)).sub
      (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hz))
  have he : g z = ↑m := by simp [g, hm, norm_deck hz]
  have hh : ∀ᶠ w in 𝓝 z, g w ∈ Ioo ((m : ℝ) - 1) (m + 1) :=
    hc (Ioo_mem_nhds (by rw [he]; linarith) (by rw [he]; linarith))
  have hloc : u =ᶠ[𝓝 z] deck m := by
    filter_upwards [hh,h,eventually_ne_nhds hz] with w hw ha hnw
    obtain ⟨k,hk⟩ := ha
    have hval : g w = ↑k := by simp [g, hk, norm_deck hnw]
    rw [hval, mem_Ioo] at hw
    have hk' : m - 1 < k ∧ k < m + 1 := by exact_mod_cast hw
    have : k = m := by omega
    exact this ▸ hk
  have hd : DifferentiableAt ℂ (deck m) z := by unfold deck; fun_prop
  exact hd.congr_of_eventuallyEq hloc

lemma surface : Surface := by
  refine ⟨?_, charts⟩
  have hr : 1 < Module.rank ℝ V :=
    Module.one_lt_rank_of_one_lt_finrank (by norm_num [V, Module.finrank_prod, Complex.finrank_real_complex])
  letI : ConnectedSpace S :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hr 0 zero_le_one)
  exact ⟨S × C, inferInstance, project ∘ polar, inferInstance, inferInstance,
    inferInstance, inferInstance, proj_surj.comp polar.surjective,
    proj_cover.comp_homeomorph polar, orbit⟩

-- A closed two-form on the parameter cube gives a divergence-free vector field.

abbrev D := Fin 3 → ℝ
abbrev Face := Fin 2 → ℝ
abbrev Form := D → D [⋀^Fin 2]→L[ℝ] ℝ
def basis (i : Fin 3) : D := Pi.single i 1
def flux (q : Form) (i : Fin 3) (x : D) := (-1 : ℝ) ^ i.val * q x (i.removeNth basis)

lemma dflux (q : Form) (x : D) (hd : DifferentiableAt ℝ q x) (i : Fin 3) :
    DifferentiableAt ℝ (flux q i) x := by
  exact (hd.continuousAlternatingMap_apply (g := fun j _ => i.removeNth basis j)
    (fun _ => differentiableAt_const _)).const_mul _

lemma divflux (q : Form) (x : D) (hd : DifferentiableAt ℝ q x) :
    ∑ i, fderiv ℝ (flux q i) x (basis i) = extDeriv q x basis := by
  rw [extDeriv_apply hd]
  apply Finset.sum_congr rfl
  intro i _
  have h := hd.continuousAlternatingMap_apply (g := fun j _ => i.removeNth basis j)
    (fun _ => differentiableAt_const _)
  unfold flux
  rw [fderiv_const_mul h]
  fin_cases i <;> simp

lemma dcurv {ω : Two} (h : Connection ω) {z : V} (hz : z ≠ 0) :
    DifferentiableAt ℝ ω z ∧ extDeriv ω z = 0 := by
  obtain ⟨A,ha,he⟩ := h.1 z hz
  refine ⟨?_, he.extDeriv_eq.trans (extDeriv_extDeriv_apply ha (by simp))⟩
  have hd := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).differentiableAt.comp
    z hd).congr_of_eventuallyEq he

def pull (f : D → V) (ω : Two) : Form :=
  fun x => (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma dpull {f : D → V} (hf : ContDiff ℝ 2 f) {ω : Two} (h : Connection ω)
    (x : D) (hx : f x ≠ 0) :
    DifferentiableAt ℝ (pull f ω) x ∧ extDeriv (pull f ω) x = 0 := by
  obtain ⟨hd,he⟩ := dcurv h hx
  constructor
  · exact (hd.comp x (hf.differentiable (by norm_num) x)).continuousAlternatingMapCompContinuousLinearMap
      ((hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  · unfold pull
    rw [extDeriv_pullback hd hf.contDiffAt (by simp), he]
    ext
    rfl

def side (i : Fin 3) (b : ℝ) (x : Face) : D := i.insertNth b x

lemma side_add (i : Fin 3) (x : Face) : side i 1 x = side i 0 x + basis i := by
  funext j
  cases j using Fin.succAboveCases i with
  | x => simp [side, basis]
  | p j => simp [side, basis, Pi.single_eq_of_ne (Fin.succAbove_ne i j)]

-- Periodicity on the first two pairs of faces and zero flux at the top
-- force the bottom integral to vanish.
lemma box (q : Form) (hd : Differentiable ℝ q) (he : ∀ x, extDeriv q x = 0)
    (h₀ : ∀ x, q (x + basis 0) = q x) (h₁ : ∀ x, q (x + basis 1) = q x)
    (h₂ : ∀ x : Face, flux q 2 (side 2 1 x) = 0) :
    (∫ x in Icc (0 : Face) 1, flux q 2 (side 2 0 x)) = 0 := by
  have H : (fun x => ∑ i, fderiv ℝ (flux q i) x (basis i)) = 0 := by
    funext x
    rw [divflux q x (hd x), he]
    rfl
  have d : ∀ i, Differentiable ℝ (flux q i) := fun i x => dflux q x (hd x) i
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    (0 : D) 1 zero_le_one (flux q) (fun i => fderiv ℝ (flux q i)) ∅ countable_empty
    (fun i => (d i).continuous.continuousOn) (fun x _ i => (d i x).hasFDerivAt)
    (by change IntegrableOn (fun x => ∑ i, fderiv ℝ (flux q i) x (basis i)) _ _
        rw [H]; exact integrableOn_zero)
  change (∫ x in Icc (0 : D) 1, ∑ i, fderiv ℝ (flux q i) x (basis i)) =
    ∑ i, ((∫ x in Icc (0 : Face) 1, flux q i (side i 1 x)) -
      ∫ x in Icc (0 : Face) 1, flux q i (side i 0 x)) at h
  have aux (i : Fin 3) (hi : ∀ x, q (x + basis i) = q x) (x : Face) :
      flux q i (side i 1 x) = flux q i (side i 0 x) := by rw [side_add, flux, hi]; rfl
  rw [H] at h
  simpa only [Pi.zero_def, integral_zero, Fin.sum_univ_three, aux 0 h₀, aux 1 h₁, h₂,
    sub_self, zero_add, zero_sub, neg_eq_zero] using h.symm

open Real in
def circle (t : ℝ) := Complex.exp (↑t * (2 * ↑π * Complex.I))

-- At height zero we sweep a complex line under rotations and dilations.
-- At height one the circle collapses to a point for each fixed dilation.
def fill (x : D) : V := Real.exp (x 0) • ((1 - (x 2 : ℂ)) * circle (x 1), (x 2 : ℂ))

lemma fill_ne (x : D) : fill x ≠ 0 := by
  apply smul_ne_zero (Real.exp_pos _).ne'
  by_cases h : x 2 = 0
  · simp [h, circle, Prod.mk_eq_zero]
  · simp [h, Prod.mk_eq_zero]

lemma fill_smooth : ContDiff ℝ 2 fill := by
  have hr : ContDiff ℝ 2 Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold fill circle
  fun_prop

lemma fill_deck (x : D) : fill (x + basis 0) = deck 1 (fill x) := by
  simp [fill, basis, deck, Real.exp_add, mul_comm, smul_smul, mul_assoc]

lemma fill_period (x : D) : fill (x + basis 1) = fill x := by
  simp [fill, basis, circle, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

lemma translate {f : D → V} {g : V → V} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (b : D) (hh : ∀ x, f (x+b) = g (f x)) (x : D) :
    fderiv ℝ f (x+b) = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) := by
  have h := (hf (x+b)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const b)
  have he : f ∘ (fun y => id y + b) = g ∘ f := funext hh
  rw [he] at h
  exact h.unique ((hg (f x)).hasFDerivAt.comp x (hf x).hasFDerivAt)

lemma periodic {ω : Two} (hc : Connection ω) (x : D) :
    pull fill ω (x + basis 0) = pull fill ω x ∧ pull fill ω (x + basis 1) = pull fill ω x := by
  have hf := fill_smooth.differentiable (by norm_num)
  have hg : Differentiable ℝ (deck 1) := by unfold deck; fun_prop
  constructor
  · unfold pull
    rw [translate hf hg _ fill_deck, fill_deck]
    ext v
    exact hc.2 1 _ (fill_ne x) (fderiv ℝ fill x ∘ v)
  · unfold pull
    rw [translate hf differentiable_id _ fill_period, fill_period]
    simp

lemma along (x b : D) (v : V)
    (h : HasDerivAt (fun t : ℝ => fill (x + t • b)) v 0) :
    fderiv ℝ fill x b = v := by
  have hl : HasDerivAt (fun t : ℝ => x + t • b) b 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add x)
  have h' := (fill_smooth.differentiable (by norm_num) (x + (0:ℝ) • b)).hasFDerivAt.comp_hasDerivAt
    0 hl
  simpa using h'.unique h

lemma dir₀ (x : D) : fderiv ℝ fill x (basis 0) = fill x := by
  apply along
  have e : (fun t : ℝ => fill (x + t • basis 0)) = fun t : ℝ => Real.exp t • fill x := by
    funext t
    simp [basis, fill, Real.exp_add, mul_comm, mul_assoc]
  rw [e]
  simpa using (Real.hasDerivAt_exp 0).smul_const (fill x)

lemma dirTop (x : D) (hx : x 2 = 1) : fderiv ℝ fill x (basis 1) = 0 := by
  apply along
  simpa [basis, fill, hx] using (hasDerivAt_const (0 : ℝ) (fill x))

lemma dirBottom (x : D) (hx : x 2 = 0) :
    fderiv ℝ fill x (basis 1) = (2 * Real.pi) • (Complex.I • fill x) := by
  apply along
  have hc : HasDerivAt (fun t : ℝ => circle (x 1 + t))
      (circle (x 1) * (2 * ↑Real.pi * Complex.I)) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (x 1))
    simpa [circle, Function.comp_def] using (h.mul_const (2 * ↑Real.pi * Complex.I)).cexp
  have h := (hc.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))).const_smul (Real.exp (x 0))
  convert! h using 1
  · funext t
    simp [basis, fill, hx]
  · apply Prod.ext <;> simp [fill, hx, Complex.real_smul] <;> ring

def bottom (ω : Two) (x : Face) := flux (pull fill ω) 2 (side 2 0 x)

lemma vanishes {ω : Two} (h : Connection ω) :
    Continuous (bottom ω) ∧ (∫ x in Icc (0 : Face) 1, bottom ω x) = 0 := by
  have hd : Differentiable ℝ (pull fill ω) :=
    fun x => (dpull fill_smooth h x (fill_ne x)).1
  constructor
  · have hcont : Continuous (flux (pull fill ω) 2) :=
      (show Differentiable ℝ _ from fun x => dflux _ x (hd x) 2).continuous
    exact hcont.comp (Continuous.finInsertNth (A := fun _ : Fin 3 => ℝ) 2 continuous_const continuous_id)
  · refine box _ hd (fun x => (dpull fill_smooth h x (fill_ne x)).2)
      (fun x => (periodic h x).1) (fun x => (periodic h x).2) ?_
    intro x
    apply mul_eq_zero_of_right
    change ω (fill (side 2 1 x)) (fderiv ℝ fill (side 2 1 x) ∘ (2 : Fin 3).removeNth basis) = 0
    apply ContinuousAlternatingMap.map_coord_zero _ 1
    exact dirTop _ (Fin.insertNth_apply_same _ _ _)

lemma bottom_eq (ω : Two) (x : Face) :
    bottom ω x = (2 * Real.pi) * ω (fill (side 2 0 x))
      ![fill (side 2 0 x), Complex.I • fill (side 2 0 x)] := by
  let a := side 2 0 x
  let z := fill a
  have ha : a 2 = 0 := Fin.insertNth_apply_same _ _ _
  have he : fderiv ℝ fill a ∘ (2 : Fin 3).removeNth basis =
      Function.update ![z, Complex.I • z] 1 ((2 * Real.pi) • (Complex.I • z)) := by
    funext j
    fin_cases j
    · exact dir₀ a
    · exact dirBottom a ha
  change (-1 : ℝ) ^ 2 * ω z (fderiv ℝ fill a ∘ (2 : Fin 3).removeNth basis) = _
  rw [he, ContinuousAlternatingMap.map_update_smul]
  have hu : Function.update ![z, Complex.I • z] 1 (Complex.I • z) = ![z, Complex.I • z] :=
    Function.update_eq_self _ _
  rw [hu, smul_eq_mul, neg_sq, one_pow, one_mul]

-- Both curvatures integrate to zero, whereas the proposed inequalities
-- would make the integral of their weighted difference strictly positive.
lemma obstruction (E K : Two) (hE : Connection E) (hK : Connection K) :
    ¬ ∃ (m : ℕ) (φ : V → V → ℝ), ∀ z ≠ 0, ∀ v ≠ 0,
      K z ![v, Complex.I • v] < φ z v ∧ φ z v < m * E z ![v, Complex.I • v] := by
  rintro ⟨m,φ,h⟩
  obtain ⟨ce, ie⟩ := vanishes hE
  obtain ⟨ck, ik⟩ := vanishes hK
  let g (x : Face) := (m : ℝ) * bottom E x - bottom K x
  have hg : ∀ x, 0 < g x := by
    intro x
    have hn := fill_ne (side 2 0 x)
    obtain ⟨h₁,h₂⟩ := h _ hn _ hn
    unfold g
    rw [bottom_eq, bottom_eq, mul_left_comm, ← mul_sub]
    exact mul_pos (by positivity) (sub_pos.mpr (h₁.trans h₂))
  have hint : 0 < ∫ x in Icc (0 : Face) 1, g x := by
    have cg : Continuous g := (continuous_const.mul ce).sub ck
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (fun x => (hg x).le)) (cg.integrableOn_Icc)).2
    have hs : Icc (0 : Face) 1 ⊆ Function.support g := fun x _ => (hg x).ne'
    rw [inter_eq_self_of_subset_right hs, Real.volume_Icc_pi]
    simp
  unfold g at hint
  rw [integral_sub (ce.integrableOn_Icc.const_mul (m : ℝ)) ck.integrableOn_Icc,
      integral_const_mul, ie, ik, mul_zero, sub_zero] at hint
  exact lt_irrefl _ hint

end HopfExample

open HopfExample

theorem OMA.solution : type_of% @OMA.S_mo_281755.main := by
  refine ⟨?_, surface, obstruction⟩
  intro X U _ B _ θ K forms hf esc
  exact ⟨criterion θ K forms hf esc, unrestricted θ K forms hf esc⟩
