import OMAStatements.S_mo_338008

-- Problem: mo-338008
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_338008


private theorem weightedRoot (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x + y) :
    ∃! t : ℝ, 0 < t ∧ t ^ 4 * x + t ^ 6 * y = 1 := by
  let f := fun t : ℝ => t ^ 4 * x + t ^ 6 * y
  have mono : StrictMonoOn f (Set.Ici 0) := by
    intro a ha b _ hab
    have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by decide)
    have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by decide)
    rcases hx.eq_or_lt with h | h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right h4.le hx)
        (mul_lt_mul_of_pos_right h6 (by linarith : 0 < y))
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h4 h)
        (mul_le_mul_of_nonneg_right h6.le hy)
  let b := 1 + (x + y)⁻¹
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hfb : 1 ≤ f b := calc
    1 ≤ b * (x + y) := by
      dsimp [b]
      rw [add_mul, inv_mul_cancel₀ hs.ne', one_mul]
      linarith
    _ ≤ f b := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_self_pow₀ hb (by decide)) hx)
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hb (by decide)) hy)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le_one.trans hb) hf.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (f 0) (f b) from ⟨by simp [f], hfb⟩)
  refine ⟨t, ⟨ht.1.lt_of_ne ?_, he⟩, ?_⟩
  · rintro rfl
    simp [f] at he
  · intro u hu
    exact mono.injOn hu.1.le ht.1 (hu.2.trans he.symm)

private theorem radiusRoot : ∃! a : ℝ, 0 < a ∧ a ^ 4 + a ^ 6 = 1 := by
  simpa using weightedRoot 1 1 zero_le_one zero_le_one (by norm_num)

private theorem scaleCusp (t : ℝ) (p : ℂ × ℂ) (ht : 0 < t) :
    wScale t p ∈ cuspSet ↔ p ∈ cuspSet := by
  change (((t : ℂ) ^ 3 * p.2) ^ 2 = ((t : ℂ) ^ 2 * p.1) ^ 3) ↔ _
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 3 * 2 = 2 * 3 by rfl]
  exact mul_right_inj' (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))

private theorem undoScale {t : ℝ} (ht : 0 < t) (p : ℂ × ℂ) :
    wScale t⁻¹ (wScale t p) = p := by
  have h : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp [wScale, ← mul_assoc, ← mul_pow, h]

private theorem scaleSphere (t : ℝ) (p : ℂ × ℂ) (ht : 0 < t) :
    wScale t p ∈ sphere3 ↔ t ^ 4 * ‖p.1‖ ^ 2 + t ^ 6 * ‖p.2‖ ^ 2 = 1 := by
  simp only [sphere3, Set.mem_setOf_eq, wScale, norm_mul, norm_pow, Complex.norm_of_nonneg ht.le]
  ring_nf

private theorem normalizer (p : ℂ × ℂ) (hp : p ∉ cuspSet) :
    ∃! t : ℝ, 0 < t ∧ wScale t p ∈ sphere3 := by
  have hs : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    by_cases hx : p.1 = 0
    · have hy : p.2 ≠ 0 := by
        intro hy
        exact hp (by simp [cuspSet, hx, hy])
      positivity
    · positivity
  have h := weightedRoot _ _ (sq_nonneg ‖p.1‖) (sq_nonneg ‖p.2‖) hs
  obtain ⟨t, ⟨ht, he⟩, hu⟩ := h
  exact ⟨t, ⟨ht, (scaleSphere _ _ ht).mpr he⟩, fun s hs =>
    hu s ⟨hs.1, (scaleSphere _ _ hs.1).mp hs.2⟩⟩

private theorem coordinates :
    ∃ f : {p : ℂ × ℂ // p ∉ cuspSet} →
        {p : ℂ × ℂ // p ∈ sphere3 ∧ p ∉ cuspSet} × {t : ℝ // 0 < t},
      Function.Bijective f ∧ ∀ p, wScale (f p).2.1 (f p).1.1 = p.1 := by
  let g : {p : ℂ × ℂ // p ∈ sphere3 ∧ p ∉ cuspSet} × {t : ℝ // 0 < t} →
      {p : ℂ × ℂ // p ∉ cuspSet} := fun q =>
    ⟨wScale q.2.1 q.1.1, (scaleCusp _ _ q.2.2).not.mpr q.1.2.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro q r h
      have hq : wScale q.2.1⁻¹ (g q).1 = q.1.1 := undoScale q.2.2 _
      have hr : wScale r.2.1⁻¹ (g q).1 = r.1.1 := by rw [h]; exact undoScale r.2.2 _
      have ht : q.2.1⁻¹ = r.2.1⁻¹ := (normalizer _ (g q).2).unique
        ⟨inv_pos.mpr q.2.2, by rw [hq]; exact q.1.2.1⟩
        ⟨inv_pos.mpr r.2.2, by rw [hr]; exact r.1.2.1⟩
      rw [ht] at hq
      exact Prod.ext (Subtype.ext (hq.symm.trans hr)) (Subtype.ext (inv_injective ht))
    · intro p
      obtain ⟨t, ⟨ht, hs⟩, _⟩ := normalizer p.1 p.2
      exact ⟨(⟨wScale t p.1, hs, (scaleCusp _ _ ht).not.mpr p.2⟩, ⟨t⁻¹, inv_pos.mpr ht⟩),
        Subtype.ext (undoScale ht _)⟩
  let e := Equiv.ofBijective g hg
  exact ⟨e.symm, e.symm.bijective, fun p => congrArg Subtype.val (e.apply_symm_apply p)⟩

private theorem trefoilParam (a : ℝ) (ha : 0 < a) (he : a ^ 4 + a ^ 6 = 1) :
    let f : {z : ℂ // ‖z‖ = 1} → ℂ × ℂ :=
      fun u => ((a : ℂ) ^ 2 * u.1 ^ 2, (a : ℂ) ^ 3 * u.1 ^ 3)
    (∀ u, f u ∈ trefoil) ∧ Function.Injective f ∧ ∀ p ∈ trefoil, ∃ u, f u = p := by
  intro f
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have recover (u : {z : ℂ // ‖z‖ = 1}) : (f u).2 / (f u).1 = (a : ℂ) * u.1 := by
    have hu : u.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [u.2]; norm_num)
    dsimp [f]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro u
    constructor
    · simp only [cuspSet, Set.mem_setOf_eq, f]
      ring
    · simp only [sphere3, Set.mem_setOf_eq, f, norm_mul, norm_pow, u.2,
        Complex.norm_of_nonneg ha.le, one_pow, mul_one, ← pow_mul]
      exact he
  · intro u v huv
    apply Subtype.ext
    apply mul_left_cancel₀ ha'
    rw [← recover, ← recover, huv]
  · rintro ⟨x, y⟩ ⟨hc, hs⟩
    change y ^ 2 = x ^ 3 at hc
    change ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 at hs
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hc
      simp [hc] at hs
    let z := y / x
    have hz2 : z ^ 2 = x := by
      rw [show z = y / x from rfl, div_pow, hc]
      field_simp
    have hz3 : z ^ 3 = y := by rw [pow_succ, hz2]; exact mul_div_cancel₀ y hx
    have hz : z ≠ 0 := by
      intro h
      exact hx (by rw [← hz2, h]; simp)
    have hnorm : ‖z‖ = a := by
      apply radiusRoot.unique _ ⟨ha, he⟩
      refine ⟨norm_pos_iff.mpr hz, ?_⟩
      rw [← hz2, ← hz3, norm_pow, norm_pow, ← pow_mul, ← pow_mul] at hs
      exact hs
    refine ⟨⟨z / a, ?_⟩, ?_⟩
    · rw [norm_div, hnorm, Complex.norm_of_nonneg ha.le, div_self ha.ne']
    · dsimp [f]
      rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ ha', hz2, hz3]

private theorem braidMatrices :
    sig1.det = 1 ∧ sig2.det = 1 ∧
    sig1 * sig2 * sig1 = sig2 * sig1 * sig2 ∧
    (let u := sig1 * sig2 * sig1; let v := sig1 * sig2;
      u ^ 2 = -1 ∧ v ^ 3 = -1 ∧ u ^ 2 = v ^ 3 ∧ u ^ 4 = 1 ∧ v ^ 6 = 1 ∧
      v * sig1 = u ∧ u * sig2 = v ^ 2) := by
  simp only [sig1, sig2, Matrix.det_fin_two]
  decide

private theorem braidRelation :
    ∀ (G : Type) [Group G] (u v : G),
    u ^ 2 = v ^ 3 ↔
      (let s1 := v⁻¹ * u; let s2 := u⁻¹ * v ^ 2;
        s1 * s2 * s1 = s2 * s1 * s2 ∧ s1 * s2 * s1 = u ∧ s1 * s2 = v) := by
  intro G _ u v
  let a := v⁻¹ * u
  let b := u⁻¹ * v ^ 2
  have hab : a * b = v := by unfold a b; group
  have haba : a * b * a = u := by rw [hab]; unfold a; group
  have hbab : b * a * b = u⁻¹ * v ^ 3 := by
    rw [mul_assoc, hab]
    unfold b
    group
  change u ^ 2 = v ^ 3 ↔ a * b * a = b * a * b ∧ a * b * a = u ∧ a * b = v
  rw [haba, hbab, hab]
  simp only [and_true, eq_inv_mul_iff_mul_eq, pow_two]

private theorem shapeIdentities :
    omegaShape ^ 2 - omegaShape + 1 = 0 ∧
    omegaShape * (1 - omegaShape) = 1 ∧
    ‖omegaShape‖ = 1 ∧ ‖1 - omegaShape‖ = 1 ∧
    0 < omegaShape.im ∧
    omegaShape ^ 3 = -1 ∧ omegaShape ^ 6 = 1 ∧
    omegaShape ^ 2 * (1 - omegaShape)⁻¹ * omegaShape ^ 2 * (1 - omegaShape)⁻¹ = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : omegaShape * (1 - omegaShape) = 1 := by
    apply Complex.ext <;> simp [omegaShape] <;> nlinarith
  have hq : omegaShape ^ 2 - omegaShape + 1 = 0 := by linear_combination -hp
  have hn : ‖omegaShape‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hr : omegaShape.re * omegaShape.re + omegaShape.im * omegaShape.im = 1 := by
      dsimp [omegaShape]
      nlinarith
    rw [hr, Real.sqrt_one]
  have hn' := congrArg norm hp
  rw [norm_mul, hn, one_mul, norm_one] at hn'
  have hc : omegaShape ^ 3 = -1 := by linear_combination (omegaShape + 1) * hq
  have h6 : omegaShape ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by rfl, pow_mul, hc]
    norm_num
  refine ⟨hq, hp, hn, hn', by dsimp [omegaShape]; positivity, hc, h6, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left hp]
  linear_combination h6

theorem OMA.solution : type_of% @OMA.S_mo_338008.main := by
  refine ⟨⟨scaleCusp, coordinates⟩, ⟨radiusRoot, trefoilParam, ?_⟩,
    ⟨braidMatrices, braidRelation, by norm_num⟩, shapeIdentities⟩
  intro p _
  simp [Prod.ext_iff]
