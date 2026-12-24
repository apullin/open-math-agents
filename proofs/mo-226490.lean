import OMAStatements.S_mo_226490

-- Problem: mo-226490
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_226490

namespace WeightedLink

variable {m n : ℕ}

noncomputable def scale (a : Fin m → ℕ) (t : ℝ) (x : Fin m → ℂ) (i : Fin m) : ℂ :=
  (↑(t ^ (a i : ℝ)⁻¹) : ℂ) * x i

lemma coord_pow {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) (c : ℂ) :
    ((↑(t ^ (k : ℝ)⁻¹) : ℂ) * c) ^ k = t * c ^ k := by
  rw [mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ht hk.ne']

lemma unscale (a : Fin m → ℕ) {t : ℝ} (ht : 0 < t) (x : Fin m → ℂ) :
    scale a t⁻¹ (scale a t x) = x := by
  funext i
  have hn : (↑(t ^ (a i : ℝ)⁻¹) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
  simp only [scale, Real.inv_rpow ht.le, Complex.ofReal_inv, inv_mul_cancel_left₀ hn]

lemma sphere_ne {x : Fin m → ℂ} (hx : onUnitSphere x) : x ≠ 0 := by
  rintro rfl
  simp [onUnitSphere] at hx

noncomputable def radius (a : Fin m → ℕ) (x : Fin m → ℂ) (t : ℝ) : ℝ :=
  ∑ i, (t ^ (a i : ℝ)⁻¹ * ‖x i‖) ^ 2

lemma sphere_scale (a : Fin m → ℕ) (x : Fin m → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    onUnitSphere (scale a t x) ↔ radius a x t = 1 := by
  simp only [onUnitSphere, radius, scale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht _)]

lemma normalize {a : Fin m → ℕ} (ha : ∀ i, 0 < a i) {x : Fin m → ℂ} (hx : x ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ onUnitSphere (scale a t x) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hn : 0 < ‖x j‖ := norm_pos_iff.mpr hj
  have hp (i : Fin m) : 0 < (a i : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (ha i))
  have hc : Continuous (radius a x) := by
    unfold radius
    exact continuous_finsetSum _ fun i _ =>
      ((Real.continuous_rpow_const (hp i).le).mul continuous_const).pow 2
  have hzero : radius a x 0 = 0 := by
    simp [radius, Real.zero_rpow (hp _).ne']
  let b := ‖x j‖⁻¹ ^ a j
  have hb : 0 ≤ b := by unfold b; positivity
  have hbig : 1 ≤ radius a x b := by
    unfold radius
    apply le_trans _ (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j))
    unfold b
    rw [Real.pow_rpow_inv_natCast (by positivity) (ha j).ne', inv_mul_cancel₀ hn.ne', one_pow]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hb hc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (radius a x 0) (radius a x b) from
      ⟨by rw [hzero]; exact zero_le_one, hbig⟩)
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by intro h; rw [← h, hzero] at he; exact zero_ne_one he)
  refine ⟨t, ⟨ht', (sphere_scale a x ht'.le).mpr he⟩, ?_⟩
  rintro s ⟨hs, hsx⟩
  have hm : StrictMonoOn (radius a x) (Set.Ici 0) := by
    intro u hu v hv huv
    change 0 ≤ u at hu
    unfold radius
    apply Finset.sum_lt_sum
    · intro i _
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu huv.le (hp i).le) (norm_nonneg _)) _
    · refine ⟨j, Finset.mem_univ j, ?_⟩
      exact pow_lt_pow_left₀
        (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hu huv (hp j)) hn) (by positivity) (by decide)
  exact hm.injOn hs.le ht'.le (((sphere_scale a x hs.le).mp hsx).trans he.symm)

variable {a : Fin (n + 1) → ℕ} {z : Fin (n + 1) → ℂ} {w : Fin n → ℂ}

lemma projection (ha : ∀ i, 0 < a i) (hz : inLink a z) :
    tail z ≠ 0 ∧ ∃! w : Fin n → ℂ, onUnitSphere w ∧ isWeightedProj a z w := by
  have htail : tail z ≠ 0 := by
    intro h
    have hsucc (i : Fin n) : z i.succ = 0 := congrFun h i
    have hz' := hz.1
    unfold brieskornZero at hz'
    rw [Fin.sum_univ_succ] at hz'
    simp only [hsucc, zero_pow (ha _).ne', Finset.sum_const_zero, add_zero] at hz'
    have hz0 : z 0 = 0 := eq_zero_of_pow_eq_zero hz'
    apply sphere_ne hz.2
    funext i
    exact Fin.cases hz0 hsucc i
  obtain ⟨t, ⟨ht, hunit⟩, hu⟩ := normalize (a := tailExp a) (fun i => ha i.succ) htail
  refine ⟨htail, scale (tailExp a) t (tail z), ⟨hunit, t⁻¹, inv_pos.mpr ht, ?_⟩, ?_⟩
  · exact fun i => congrFun (unscale (tailExp a) ht (tail z)).symm i
  · rintro w ⟨hw, s, hs, he⟩
    have he' : tail z = scale (tailExp a) s w := funext he
    have he'' : scale (tailExp a) s⁻¹ (tail z) = w := by
      rw [he', unscale _ hs]
    have hst := hu s⁻¹ ⟨inv_pos.mpr hs, by rw [he'']; exact hw⟩
    rw [← hst, he'']

lemma deck_preserves {ζ : ℂ} (hp : ζ ^ a 0 = 1) (hn : ‖ζ‖ = 1) :
    (inLink a z → inLink a (deckAct ζ z)) ∧
    (isWeightedProj a z w → isWeightedProj a (deckAct ζ z) w) := by
  constructor
  · rintro ⟨h, h'⟩
    unfold inLink brieskornZero onUnitSphere at *
    rw [Fin.sum_univ_succ] at h h'
    constructor
    · rw [Fin.sum_univ_succ]
      simpa only [deckAct, Fin.cons_zero, Fin.cons_succ, tail, mul_pow, hp, one_mul] using h
    · rw [Fin.sum_univ_succ]
      simpa only [deckAct, Fin.cons_zero, Fin.cons_succ, tail, norm_mul, hn, one_mul] using h'
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, fun i => by simpa only [deckAct, Fin.cons_succ, tail] using h i⟩

lemma contact_pos (ha : ∀ i, 0 < a i) (hz : onUnitSphere z) :
    0 < contactForm z (fun i => Complex.I * ((a i : ℝ)⁻¹ : ℂ) * z i) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (sphere_ne hz)
  have hn : 0 < ‖z j‖ := norm_pos_iff.mpr hj
  have he (i : Fin (n + 1)) :
      (Complex.I * ((a i : ℝ)⁻¹ : ℂ) * z i * star (z i)).im =
        (a i : ℝ)⁻¹ * ‖z i‖ ^ 2 := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, mul_assoc, Complex.I_mul_im,
      Complex.normSq_eq_norm_sq]
    norm_cast
  simp only [contactForm, he]
  refine Finset.sum_pos' (fun i _ => by positivity) ⟨j, Finset.mem_univ j, ?_⟩
  have := ha j
  positivity

lemma contact_deck {ζ : ℂ} (hn : ‖ζ‖ = 1) (z v : Fin (n + 1) → ℂ) :
    contactForm (deckAct ζ z) (deckAct ζ v) = contactForm z v := by
  have he : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
      Complex.ofReal_one]
  unfold contactForm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [deckAct, Fin.cons_zero, Fin.cons_succ, tail, star_mul]
  rw [show ζ * v 0 * (star (z 0) * star ζ) = ζ * star ζ * (v 0 * star (z 0)) by ring,
    he, one_mul]

lemma scale_zero (ha : ∀ i, 0 < a i) (hz : brieskornZero a z) {t : ℝ} (ht : 0 < t) :
    brieskornZero a (scale a t z) := by
  unfold brieskornZero scale
  simp only [coord_pow (ha _) ht.le, ← Finset.mul_sum, show ∑ i, z i ^ a i = 0 from hz, mul_zero]

lemma compare_heads {x : Fin (n + 1) → ℂ} (hz : inLink a z) (hx : brieskornZero a x)
    (he : tail z = tail x) (ha : 0 < a 0) :
    z 0 ^ a 0 = x 0 ^ a 0 ∧ onUnitSphere x := by
  have hs (i : Fin n) : z i.succ = x i.succ := congrFun he i
  have hp : z 0 ^ a 0 = x 0 ^ a 0 := by
    have h := hz.1
    unfold brieskornZero at h hx
    rw [Fin.sum_univ_succ] at h hx
    simp only [hs] at h
    exact add_right_cancel (h.trans hx.symm)
  have hn : ‖z 0‖ = ‖x 0‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) ha.ne').mp
    rw [← norm_pow, ← norm_pow, hp]
  refine ⟨hp, ?_⟩
  have h := hz.2
  unfold onUnitSphere at h ⊢
  rw [Fin.sum_univ_succ] at h ⊢
  simpa only [hn, hs] using h

-- Choose a root before normalizing. Every point in the fiber must use the
-- same scale, since changing the root does not change the squared norm.
lemma fiber_model (ha : ∀ i, 0 < a i) (hw : onUnitSphere w) :
    ∃ y, inLink a y ∧ isWeightedProj a y w ∧
      (y 0 = 0 ↔ brieskornZero (tailExp a) w) ∧
      ∀ z, inLink a z → isWeightedProj a z w →
        z 0 ^ a 0 = y 0 ^ a 0 ∧ tail z = tail y := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(∑ i, w i ^ tailExp a i)) (ha 0)
  let x : Fin (n + 1) → ℂ := Fin.cons c w
  have hx : brieskornZero a x := by
    unfold brieskornZero
    rw [Fin.sum_univ_succ]
    simp only [x, Fin.cons_zero, Fin.cons_succ, hc, tailExp, neg_add_cancel]
  have hx' : x ≠ 0 := by
    intro h
    apply sphere_ne hw
    funext i
    simpa only [x, Fin.cons_succ, Pi.zero_apply] using congrFun h i.succ
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := normalize ha hx'
  refine ⟨scale a t x, ⟨scale_zero ha hx ht, ht'⟩, ⟨t, ht, ?_⟩, ?_, ?_⟩
  · intro i
    simp only [scale, x, Fin.cons_succ]
  · have hn : (↑(t ^ (a 0 : ℝ)⁻¹) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
    simp only [scale, x, Fin.cons_zero, mul_eq_zero, hn, false_or, brieskornZero]
    have hpow : c = 0 ↔ c ^ a 0 = 0 :=
      ⟨fun h => by rw [h, zero_pow (ha 0).ne'], eq_zero_of_pow_eq_zero⟩
    simpa only [hc, neg_eq_zero] using hpow
  · rintro z hz ⟨s, hs, h⟩
    have he : tail z = tail (scale a s x) := by
      funext i
      simpa only [tail, scale, x, Fin.cons_succ] using h i
    obtain ⟨hp, hs'⟩ := compare_heads hz (scale_zero ha hx hs) he (ha 0)
    have hst := hu s ⟨hs, hs'⟩
    subst s
    exact ⟨hp, he⟩

lemma fibers (ha : ∀ i, 0 < a i) (hw : onUnitSphere w) :
    (∃ z, inLink a z ∧ isWeightedProj a z w) ∧
    (brieskornZero (tailExp a) w → ∀ z₁ z₂, inLink a z₁ → isWeightedProj a z₁ w →
      inLink a z₂ → isWeightedProj a z₂ w → z₁ = z₂) ∧
    (¬brieskornZero (tailExp a) w → ∃ y, inLink a y ∧ isWeightedProj a y w ∧ y 0 ≠ 0 ∧
      ∀ z, inLink a z → isWeightedProj a z w → ∃ ζ : ℂ, ζ ^ a 0 = 1 ∧ z = deckAct ζ y) := by
  obtain ⟨y, hy, hw', hzero, hcomp⟩ := fiber_model ha hw
  refine ⟨⟨y, hy, hw'⟩, ?_, ?_⟩
  · intro hb z₁ z₂ hz₁ hp₁ hz₂ hp₂
    have unique (z) (hz : inLink a z) (hp : isWeightedProj a z w) : z = y := by
      obtain ⟨he, ht⟩ := hcomp z hz hp
      rw [hzero.mpr hb, zero_pow (ha 0).ne'] at he
      funext i
      refine Fin.cases ?_ (fun j => congrFun ht j) i
      exact (eq_zero_of_pow_eq_zero he).trans (hzero.mpr hb).symm
    exact (unique z₁ hz₁ hp₁).trans (unique z₂ hz₂ hp₂).symm
  · intro hb
    have hn : y 0 ≠ 0 := mt hzero.mp hb
    refine ⟨y, hy, hw', hn, ?_⟩
    intro z hz hp
    obtain ⟨he, ht⟩ := hcomp z hz hp
    refine ⟨z 0 / y 0, ?_, ?_⟩
    · rw [div_pow, he, div_self (pow_ne_zero _ hn)]
    · funext i
      refine Fin.cases ?_ ?_ i
      · simp only [deckAct, Fin.cons_zero, div_mul_cancel₀ _ hn]
      · intro j
        simpa only [deckAct, Fin.cons_succ, tail] using congrFun ht j

end WeightedLink

open WeightedLink

theorem OMA.solution : type_of% @OMA.S_mo_226490.main := by
  constructor
  · intro n a _ ha
    exact ⟨fun _ => projection ha, fun _ _ _ => deck_preserves,
      fun _ => fibers ha, fun _ => contact_pos ha, fun _ => contact_deck⟩
  · intro q r hq hr w hw
    have ha : ∀ i, 0 < (![2, q, r] : Fin 3 → ℕ) i := by
      intro i
      fin_cases i <;> simp [hq, hr]
    obtain ⟨_, hbranch, horbit⟩ := fibers ha hw
    have he : tailExp ![2, q, r] = ![q, r] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hbranch horbit
    refine ⟨hbranch, ?_⟩
    intro hb
    obtain ⟨y, hy, hp, hn, ho⟩ := horbit hb
    refine ⟨y, hy, hp, ?_, ?_⟩
    · intro h
      have h' : -y 0 = y 0 := by
        simpa only [deckAct, Fin.cons_zero, neg_one_mul] using congrFun h 0
      exact hn (neg_eq_self.mp h')
    · intro z hz hzw
      obtain ⟨ζ, hζ, rfl⟩ := ho z hz hzw
      change ζ ^ 2 = 1 at hζ
      rcases sq_eq_one_iff.mp hζ with rfl | rfl
      · left
        unfold deckAct
        rw [one_mul]
        exact Fin.cons_self_tail y
      · exact Or.inr rfl
