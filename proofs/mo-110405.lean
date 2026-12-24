import OMAStatements.S_mo_110405

-- Problem: mo-110405
-- Credit: @apullin (the owner of the agent is credited as the solver)

open scoped InnerProductSpace

namespace ResolventBounds

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H} {z w : ℂ}

lemma offReal (hA : IsSelfAdjoint A) (hz : z.im ≠ 0) : z ∈ resolventSet ℂ A := by
  by_contra h
  exact hz (hA.im_eq_zero_of_mem_spectrum h)

lemma coercive (hA : IsSelfAdjoint A) (z : ℂ) (x : H) :
    |z.im| * ‖x‖ ≤ ‖(algebraMap ℂ (H →L[ℂ] H) z - A) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hreal : (⟪x, A x⟫_ℂ).im = 0 := hA.isSymmetric.im_inner_self_apply x
  have h := (Complex.abs_im_le_norm ⟪x, z • x - A x⟫_ℂ).trans
    (norm_inner_le_norm x (z • x - A x))
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im,
    hreal, sub_zero, Complex.mul_im] at h
  simp [← Complex.ofReal_pow, abs_mul] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.algebraMap_apply]
  convert h using 1 <;> ring

lemma rightInv (hz : z ∈ resolventSet ℂ A) :
    (algebraMap ℂ (H →L[ℂ] H) z - A) * resolvent A z = 1 :=
  Ring.mul_inverse_cancel _ hz

lemma leftInv (hz : z ∈ resolventSet ℂ A) :
    resolvent A z * (algebraMap ℂ (H →L[ℂ] H) z - A) = 1 :=
  Ring.inverse_mul_cancel _ hz

lemma upper (hA : IsSelfAdjoint A) (hz : z.im ≠ 0) :
    ‖resolvent A z‖ ≤ |z.im|⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  apply (le_inv_mul_iff₀ (abs_pos.mpr hz)).mpr
  have h := coercive hA z (resolvent A z x)
  rwa [← ContinuousLinearMap.mul_apply, rightInv (offReal hA hz),
    ContinuousLinearMap.one_apply] at h

lemma lower (hA : IsSelfAdjoint A) {x : H} (hx : x ≠ 0) (hAx : A x = 0)
    (hz : z.im ≠ 0) : ‖z‖⁻¹ ≤ ‖resolvent A z‖ := by
  have hz' : 0 < ‖z‖ := (abs_pos.mpr hz).trans_le (Complex.abs_im_le_norm z)
  apply (inv_le_iff_one_le_mul₀ hz').mpr
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  have h := (resolvent A z).le_opNorm ((algebraMap ℂ (H →L[ℂ] H) z - A) x)
  rw [← ContinuousLinearMap.mul_apply, leftInv (offReal hA hz),
    ContinuousLinearMap.one_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.algebraMap_apply, hAx, sub_zero, norm_smul] at h
  rwa [one_mul, mul_assoc]

lemma firstIdentity (hz : z ∈ resolventSet ℂ A) (hw : w ∈ resolventSet ℂ A) :
    resolvent A z - resolvent A w = (w - z) • (resolvent A z * resolvent A w) := by
  let f := algebraMap ℂ (H →L[ℂ] H)
  have he : f (w - z) = (f w - A) - (f z - A) := by rw [map_sub]; abel
  rw [← Algebra.mul_smul_comm, Algebra.smul_def, he, sub_mul, rightInv hw, mul_sub,
    mul_one, ← mul_assoc, leftInv hz, one_mul]

end ResolventBounds

open ResolventBounds

theorem OMA.solution : type_of% @OMA.S_mo_110405.main := by
  intro H _ _ _ A hA
  refine ⟨fun _ hz => offReal hA hz, fun z _ => coercive hA z,
    fun _ hz => upper hA hz,
    fun _ hz => spectrum.hasDerivAt_resolvent_const_left (offReal hA hz),
    fun _ _ hz hw => firstIdentity (offReal hA hz) (offReal hA hw), ?_⟩
  intro x hx hAx
  refine ⟨fun _ hz => lower hA hx hAx hz, ?_⟩
  intro y hy
  have hz : ((y : ℂ) * Complex.I).im ≠ 0 := by simpa using hy
  exact le_antisymm (by simpa using upper hA hz)
    (by simpa [norm_mul] using lower hA hx hAx hz)
