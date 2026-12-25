import OMAStatements.S_mo_443688

-- Problem: mo-443688
-- Credit: @apullin

open OMA.S_mo_443688

namespace HandleModel

variable {E : Type} [NormedAddCommGroup E]

noncomputable def disk (E : Type) [NormedAddCommGroup E] :
    Hem E ≃ₜ Metric.closedBall (0 : E) 1 where
  toFun u := ⟨u.val.1, by
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [u.property.1, sq_nonneg u.val.2]⟩
  invFun x := ⟨(x.val, Real.sqrt (1 - ‖x.val‖ ^ 2)), by
    have hx := x.property
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h : 0 ≤ 1 - ‖x.val‖ ^ 2 := by nlinarith [norm_nonneg x.val]
    exact ⟨by dsimp; rw [Real.sq_sqrt h]; ring, Real.sqrt_nonneg _⟩⟩
  left_inv u := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change Real.sqrt (1 - ‖u.val.1‖ ^ 2) = u.val.2
    rw [show 1 - ‖u.val.1‖ ^ 2 = u.val.2 ^ 2 by linarith [u.property.1],
      Real.sqrt_sq u.property.2]
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- The hemisphere uses the Euclidean sum of squares, while the product norm uses max.
noncomputable def radius (p : E × ℝ) : ℝ :=
  Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)

lemma radius_sq (p : E × ℝ) :
    radius p ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma radius_pos {p : E × ℝ} (hp : p ≠ 0) : 0 < radius p := by
  apply Real.sqrt_pos_of_pos
  by_cases hx : p.1 = 0
  · have ht : p.2 ≠ 0 := fun h => hp (Prod.ext hx h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) (sq_nonneg _)

lemma hem_ne_zero (u : Hem E) : u.val ≠ 0 := by
  intro h
  have hu := u.property.1
  simp [h] at hu

variable [NormedSpace ℝ E]

lemma radius_smul (p : E × ℝ) {a : ℝ} (ha : 0 ≤ a) :
    radius (a • p) = a * radius p := by
  unfold radius
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ha, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ha]

lemma radius_unit (u : Hem E) {a : ℝ} (ha : 0 ≤ a) :
    radius (a • u.val) = a := by
  rw [radius_smul _ ha]
  simp [radius, u.property.1]

abbrev Punctured (E : Type) [NormedAddCommGroup E] :=
  {q : E × ℝ // 0 ≤ q.2 ∧ q ≠ 0}

lemma normalize (q : Punctured E) :
    let p := (radius q.val)⁻¹ • q.val
    ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2 := by
  have hr := radius_pos q.property.2
  constructor
  · rw [← radius_sq, radius_smul _ (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne', one_pow]
  · exact mul_nonneg (inv_nonneg.mpr hr.le) q.property.1

noncomputable def polar (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Hem E × Set.Ioi (0 : ℝ)) ≃ₜ Punctured E where
  toFun x := ⟨x.2.val • x.1.val,
    mul_nonneg (le_of_lt x.2.property) x.1.property.2,
    smul_ne_zero (ne_of_gt x.2.property) (hem_ne_zero x.1)⟩
  invFun q := (⟨(radius q.val)⁻¹ • q.val, normalize q⟩,
    ⟨radius q.val, radius_pos q.property.2⟩)
  left_inv x := by
    have hr : 0 < x.2.val := x.2.property
    apply Prod.ext <;> apply Subtype.ext
    · dsimp
      rw [radius_unit _ hr.le, inv_smul_smul₀ hr.ne']
    · exact radius_unit _ hr.le
  right_inv q := Subtype.ext (smul_inv_smul₀ (radius_pos q.property.2).ne' _)
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hc : Continuous (fun q : Punctured E => radius q.val) := by
      unfold radius
      fun_prop
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (hc.inv₀ (fun q => (radius_pos q.property.2).ne')).smul continuous_subtype_val
    · exact hc.subtype_mk _

lemma collar_norm (u : Metric.sphere (0 : E) 1) (s : Set.Ico (0 : ℝ) 1) :
    ‖(1 - s.val) • u.val‖ = 1 - s.val := by
  have hu : ‖u.val‖ = 1 := by simpa [Metric.mem_sphere] using u.property
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr s.property.2), hu, mul_one]

-- The first coordinate has norm 1 - s, which is positive throughout the collar.
noncomputable def collar (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] :
    (Metric.sphere (0 : V) 1 × Metric.closedBall (0 : W) 1 × Set.Ico (0 : ℝ) 1) ≃ₜ
      ({x : V // ‖x‖ ≤ 1 ∧ x ≠ 0} × Metric.closedBall (0 : W) 1) where
  toFun y := (⟨(1 - y.2.2.val) • y.1.val, by
    rw [← norm_pos_iff, collar_norm]
    exact ⟨sub_le_self _ y.2.2.property.1, sub_pos.mpr y.2.2.property.2⟩⟩, y.2.1)
  invFun z := (⟨‖z.1.val‖⁻¹ • z.1.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.1.property.2)]⟩,
    z.2, ⟨1 - ‖z.1.val‖, sub_nonneg.mpr z.1.property.1,
      sub_lt_self _ (norm_pos_iff.mpr z.1.property.2)⟩)
  left_inv y := by
    refine Prod.ext (Subtype.ext ?_) (Prod.ext rfl (Subtype.ext ?_))
    · dsimp
      rw [collar_norm, inv_smul_smul₀ (sub_pos.mpr y.2.2.property.2).ne']
    · dsimp
      rw [collar_norm, sub_sub_cancel]
  right_inv z := by
    refine Prod.ext (Subtype.ext ?_) rfl
    dsimp
    rw [sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.mpr z.1.property.2)]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    fun_prop (disch := exact fun z => norm_ne_zero_iff.mpr z.1.property.2)

end HandleModel

open HandleModel

theorem OMA.solution : type_of% @OMA.S_mo_443688.main := by
  constructor
  · intro E _ _
    refine ⟨⟨disk E, fun _ => rfl⟩, ?_, ?_, ⟨polar E, fun _ => rfl⟩⟩
    · intro q hq
      by_cases h : q = 0
      · exact ⟨⟨(0, 1), by simp⟩, 0, le_rfl, by rw [zero_smul, h]⟩
      · obtain ⟨x, hx⟩ := (polar E).surjective ⟨q, hq, h⟩
        exact ⟨x.1, x.2.val, le_of_lt x.2.property, congrArg Subtype.val hx⟩
    · intro u r
      simp [smul_eq_zero, hem_ne_zero u]
  · intro V W _ _ _
    exact ⟨collar V W, fun _ => ⟨rfl, rfl⟩⟩
