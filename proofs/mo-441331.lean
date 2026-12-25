import OMAStatements.S_mo_441331

-- Problem: mo-441331
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_441331

namespace CliffordHopf

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A B : V →ₗ[ℝ] V}

lemma skew_orthogonal (ha : ∀ v w, inner ℝ (A v) w = -inner ℝ v (A w)) (v : V) :
    inner ℝ v (A v) = 0 := by
  have h := ha v v
  rw [real_inner_comm v] at h
  linarith

lemma skew_isometry_sq (ha : ∀ v w, inner ℝ (A v) w = -inner ℝ v (A w))
    (haa : ∀ v, A (A v) = -v) (v : V) :
    ‖A v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ha, haa, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq]

lemma skew_pair (ha : ∀ v w, inner ℝ (A v) w = -inner ℝ v (A w))
    (hb : ∀ v w, inner ℝ (B v) w = -inner ℝ v (B w))
    (hab : ∀ v, A (B v) = -(B (A v))) (v : V) :
    inner ℝ (A v) (B v) = 0 := by
  have h := ha v (B v)
  rw [hab, inner_neg_right, neg_neg] at h
  have h' := hb v (A v)
  rw [real_inner_comm (A v) (B v)] at h'
  linarith

variable {m : ℕ} {J : Fin m → V →ₗ[ℝ] V}

lemma cliff_norm_sq (h : IsCliffordModule m J) (x0 : ℝ) (x : Fin m → ℝ) (v : V) :
    ‖cliff J x0 x v‖ ^ 2 = (x0 ^ 2 + ∑ i, x i ^ 2) * ‖v‖ ^ 2 := by
  have hv (i) := skew_orthogonal (h.1 i) v
  have hs : ‖∑ i, x i • J i v‖ ^ 2 = (∑ i, x i ^ 2) * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        skew_isometry_sq (h.1 i) (h.2.1 i), sq (x i), mul_assoc]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right,
        skew_pair (h.1 i) (h.1 j) (h.2.2 i j hji.symm), mul_zero, mul_zero]
  rw [cliff, norm_add_sq_real, hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, add_mul]
  simp [inner_sum, real_inner_smul_left, real_inner_smul_right, hv]

lemma quat_clifford : IsCliffordModule 3 quatJ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i v w
    change inner ℝ (qunit i * v) w = -inner ℝ v (qunit i * w)
    have hi : star (qunit i) = -qunit i := by
      apply Quaternion.star_eq_neg.mpr
      fin_cases i <;> rfl
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, hi, mul_neg, mul_neg,
      Quaternion.re_neg, neg_neg, mul_assoc, ← mul_assoc v]
    simp only [Quaternion.re_mul (qunit i) (v * star w),
      Quaternion.re_mul (v * star w) (qunit i), mul_comm]
  · intro i v
    change qunit i * (qunit i * v) = -v
    have hi : qunit i * qunit i = -1 := by
      fin_cases i <;> ext <;> simp <;> simp [qunit] <;> rfl
    rw [← mul_assoc, hi, neg_one_mul]
  · intro i j hij v
    change qunit i * (qunit j * v) = -(qunit j * (qunit i * v))
    have hij' : qunit i * qunit j = -(qunit j * qunit i) := by
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | (ext <;> simp <;> simp [qunit])
    rw [← mul_assoc, hij', neg_mul, mul_assoc]

end CliffordHopf

open CliffordHopf

theorem OMA.solution : type_of% @OMA.S_mo_441331.main := by
  refine ⟨?_, quat_clifford⟩
  intro V _ _ m J h
  refine ⟨cliff_norm_sq h, ?_, ?_⟩
  · intro x0 x v
    simp only [hopfCon, norm_smul, Real.norm_ofNat, mul_pow, cliff_norm_sq h]
    ring
  · intro J' hsk hsq hac t x0 x v hx
    have hj (i) := skew_pair (h.1 i) hsk (hac i) v
    have hperp : inner ℝ (cliff J x0 x v) (J' v) = 0 := by
      simp [cliff, inner_add_left, sum_inner, real_inner_smul_left,
        skew_orthogonal hsk v, hj]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hperp,
      norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, cliff_norm_sq h, hx, skew_isometry_sq hsk hsq]
    rw [mul_zero, mul_zero, mul_zero, add_zero, one_mul, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
