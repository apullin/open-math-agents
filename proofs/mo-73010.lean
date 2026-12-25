import OMAStatements.S_mo_73010

-- Problem: mo-73010
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Set intervalIntegral

namespace IntervalEnergy

-- Integrate the square of the deviation from the mean, scaled by the length.
lemma sq_integral_le {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  let L := b - a
  let M := ∫ t in a..b, g t
  have h : (∫ t in a..b, (2 * L * M) * g t) ≤
      ∫ t in a..b, L ^ 2 * g t ^ 2 + M ^ 2 := by
    apply integral_mono_on hab.le
    · exact (hg.intervalIntegrable_of_Icc hab.le).const_mul _
    · exact (((hg.pow 2).intervalIntegrable_of_Icc hab.le).const_mul _).add
        intervalIntegrable_const
    · intro t _
      nlinarith only [sq_nonneg (L * g t - M)]
  rw [integral_const_mul, integral_add, integral_const_mul, integral_const, smul_eq_mul] at h
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    dsimp [L, M] at h
    linarith only [h]
  · exact ((hg.pow 2).intervalIntegrable_of_Icc hab.le).const_mul _
  · exact intervalIntegrable_const

lemma oscillation (a b : ℝ) (f g : ℝ → ℝ) (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (Icc a b))
    (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) :
    (f x - f y) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  have sub := uIcc_subset_Icc hy hx
  have ftc : (∫ t in y..x, g t) = f x - f y :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hd t (sub ht))
      (hg.mono sub).intervalIntegrable
  rw [← ftc]
  calc
    _ ≤ (∫ t in y..x, ‖g t‖) ^ 2 := by
      rw [sq_le_sq, ← Real.norm_eq_abs]
      exact norm_integral_le_abs_integral_norm
    _ ≤ (∫ t in a..b, ‖g t‖) ^ 2 := by
      rw [sq_le_sq]
      apply abs_integral_mono_interval _ _ (hg.norm.intervalIntegrable_of_Icc hab.le)
      · apply uIoc_subset_uIoc_of_uIcc_subset_uIcc
        rwa [uIcc_of_le hab.le]
      · exact Filter.Eventually.of_forall fun t => norm_nonneg (g t)
    _ ≤ _ := by simpa only [Real.norm_eq_abs, sq_abs] using sq_integral_le hab hg.norm

lemma mean_bounds {a b K : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (f x - f y) ^ 2 ≤ K) :
    let m := (b - a)⁻¹ * ∫ t in a..b, f t
    (∀ x ∈ Icc a b, |f x - m| ≤ Real.sqrt K) ∧
      (∫ x in a..b, (f x - m) ^ 2) ≤ (b - a) * K := by
  intro m
  obtain ⟨c, hc, he⟩ := exists_eq_interval_average hab.ne
    (show ContinuousOn f (uIcc a b) by rwa [uIcc_of_le hab.le])
  rw [uIoo_of_lt hab] at hc
  rw [interval_average_eq, smul_eq_mul] at he
  have bound (x : ℝ) (hx : x ∈ Icc a b) : (f x - m) ^ 2 ≤ K := by
    rw [show m = f c from he.symm]
    exact h x hx c (Ioo_subset_Icc_self hc)
  refine ⟨fun x hx => Real.abs_le_sqrt (bound x hx), ?_⟩
  calc
    _ ≤ ∫ _ in a..b, K :=
      integral_mono_on hab.le
        (((hf.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hab.le)
        intervalIntegrable_const bound
    _ = _ := by rw [integral_const, smul_eq_mul]

lemma binary_pos (p q r : ℝ) :
    (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < p * x ^ 2 + 2 * q * x * y + r * y ^ 2) ↔
      0 < p ∧ 0 < p * r - q ^ 2 := by
  constructor
  · intro h
    have hp : 0 < p := by simpa using h 1 0 (Or.inl one_ne_zero)
    refine ⟨hp, pos_of_mul_pos_right ?_ hp.le⟩
    linarith only [h (-q) p (Or.inr hp.ne')]
  · rintro ⟨hp, hd⟩ x y h
    by_cases hy : y = 0
    · subst y
      simpa using mul_pos hp (sq_pos_of_ne_zero (h.resolve_right (not_not.mpr rfl)))
    apply pos_of_mul_pos_right _ hp.le
    linarith only [sq_nonneg (p * x + q * y), mul_pos hd (sq_pos_of_ne_zero hy)]

end IntervalEnergy

open IntervalEnergy

theorem OMA.solution : type_of% @OMA.S_mo_73010.main := by
  refine ⟨oscillation, ?_, ?_, binary_pos, by norm_num⟩
  · intro a b f g hab hd hf hg
    simpa only [sq, mul_assoc] using
      mean_bounds hab hf (oscillation a b f g hab hd hg)
  · intro a b f g hab hd hg hz x hx
    have h := oscillation a b f g hab hd hg x hx a (left_mem_Icc.mpr hab.le)
    rw [hz, mul_zero] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
