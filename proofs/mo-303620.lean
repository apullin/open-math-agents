import OMAStatements.S_mo_303620

-- Problem: mo-303620
-- Credit: @apullin

namespace Counit

-- Split the reduced Artinian algebra, then identify each residue field with ℂ.
lemma split (B : Type) [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B] [IsReduced B] :
    ∃ n : ℕ, Nonempty (B ≃ₐ[ℂ] (Fin n → ℂ)) := by
  classical
  haveI : IsArtinianRing B := .of_finite ℂ B
  letI (m : MaximalSpectrum B) : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI := Fintype.ofFinite (MaximalSpectrum B)
  refine ⟨Fintype.card (MaximalSpectrum B), ⟨((IsArtinianRing.equivPi B).restrictScalars ℂ).trans ?_⟩⟩
  refine (AlgEquiv.piCongrRight fun m : MaximalSpectrum B ↦
    (AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ m.asIdeal))
      (IsSepClosed.algebraMap_bijective _ _)).symm).trans ?_
  exact AlgEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) (Fintype.equivFin (MaximalSpectrum B))

variable {A : Type} [CommRing A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (ε : A →ₗ[ℂ] ℂ)
  (hp : ∀ a : A, a ≠ 0 → 0 < (ε (star a * a)).re ∧ (ε (star a * a)).im = 0)

include hp in
lemma reduced : IsReduced A := by
  have hz (x : A) (h : star x * x = 0) : x = 0 := by
    by_contra hx
    simpa [h] using (hp x hx).1
  apply (isReduced_iff_pow_one_lt 2 one_lt_two).2
  intro x hx
  apply hz
  apply hz
  rw [star_mul, star_star, ← sq, mul_pow, hx, mul_zero]

variable {n : ℕ} (φ : A ≃ₐ[ℂ] (Fin n → ℂ))

lemma trace (a : A) :
    LinearMap.trace ℂ A (LinearMap.mulLeft ℂ a) = ∑ i, φ a i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin n)).map φ.symm.toLinearEquiv)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp [Pi.basisFun_apply]

noncomputable def point (i : Fin n) : A := φ.symm (Pi.single i 1)

lemma point_apply (i : Fin n) : φ (point φ i) = Pi.single i 1 := by
  simp [point]

lemma point_ne (i : Fin n) : point φ i ≠ 0 := by
  intro h
  have := congrFun (congrArg φ h) i
  simp [point_apply] at this

lemma mul_point (a : A) (i : Fin n) : a * point φ i = φ a i • point φ i := by
  apply φ.injective
  funext j
  by_cases h : j = i <;> simp [point_apply, Pi.single_apply, h]

-- Positivity lets us cancel the i-th coordinate of the starred idempotent.
include hp in
lemma star_eq (a : A) : φ (star a) = star (φ a) := by
  funext i
  have hn : φ (star (point φ i)) i ≠ 0 := by
    intro h
    have hz := (hp (point φ i) (point_ne φ i)).1
    simpa [mul_point φ, h] using hz
  have h := congrFun (congrArg φ (congrArg star (mul_point φ a i))) i
  rw [star_mul, star_smul, map_mul, map_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm (star _)] at h
  exact mul_left_cancel₀ hn h

include hp in
lemma point_pos (i : Fin n) :
    0 < (ε (point φ i)).re ∧ (ε (point φ i)).im = 0 := by
  simpa [mul_point φ, star_eq ε hp φ, point_apply] using hp (point φ i) (point_ne φ i)

include hp in
lemma expand (a : A) :
    ε a = ∑ i, ((ε (point φ i)).re : ℂ) * φ a i := by
  have ha : a = ∑ i, φ a i • point φ i := by
    apply φ.injective
    funext j
    simp [Finset.sum_apply, point_apply, Pi.single_apply]
  conv_lhs => rw [ha, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ((ε (point φ i)).re : ℂ) = ε (point φ i) := by
    exact Complex.ext rfl (point_pos ε hp φ i).2.symm
  rw [hi, map_smul, smul_eq_mul, mul_comm]

lemma model (n : ℕ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ ε : (Fin n → ℂ) →ₗ[ℂ] ℂ, (∀ a, ε a = ∑ i, (w i : ℂ) * a i) ∧
      ∀ a : Fin n → ℂ, a ≠ 0 → 0 < (ε (star a * a)).re ∧ (ε (star a * a)).im = 0 := by
  let μ : (Fin n → ℂ) →ₗ[ℂ] ℂ := ∑ i, (w i : ℂ) • LinearMap.proj i
  have hμ (a) : μ a = ∑ i, (w i : ℂ) * a i := by
    simp [μ, LinearMap.sum_apply]
  refine ⟨μ, hμ, ?_⟩
  intro a ha
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have h : μ (star a * a) = ↑(∑ j, w j * Complex.normSq (a j)) := by
    simp only [hμ, Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  rw [h, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (Complex.normSq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (Complex.normSq_pos.mpr hi)⟩, rfl⟩

variable (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
  (hε : ∀ a, ε a = ∑ i, (w i : ℂ) * φ a i)

include hw hε in
lemma handle :
    ∃ H : A, ∀ a, ε (H * a) = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ a) := by
  refine ⟨φ.symm (fun i => (w i : ℂ)⁻¹), fun a => ?_⟩
  rw [hε, trace φ, map_mul, φ.apply_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
  exact mul_inv_cancel_left₀ hn _

include hw hε in
lemma genus (H : A)
    (hH : ∀ a, ε (H * a) = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ a)) (g : ℕ) :
    ε (H ^ g) = ∑ i, (w i : ℂ) ^ (1 - (g : ℤ)) := by
  rw [hε, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
  -- Testing the trace equation on one idempotent determines this coordinate of H.
  have hi : (w i : ℂ) * φ H i = 1 := by
    have h := hH (point φ i)
    rw [hε, trace φ, map_mul, point_apply] at h
    simpa [Pi.single_apply] using h
  have he : φ H i = (w i : ℂ)⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [hi, mul_inv_cancel₀ hn]
  rw [Pi.pow_apply, he, inv_pow, zpow_sub₀ hn, zpow_one, zpow_natCast, div_eq_mul_inv]

end Counit

theorem OMA.solution : type_of% @OMA.S_mo_303620.main := by
  refine ⟨?_, Counit.model, ?_⟩
  · intro A _ _ _ _ _ ε hp
    haveI : IsReduced A := Counit.reduced ε hp
    obtain ⟨n, ⟨φ⟩⟩ := Counit.split A
    let w (i : Fin n) := (ε (Counit.point φ i)).re
    have hw (i) : 0 < w i := (Counit.point_pos ε hp φ i).1
    have hε := Counit.expand ε hp φ
    exact ⟨n, φ, w, hw, hε, Counit.star_eq ε hp φ,
      Counit.handle ε φ w hw hε, Counit.genus ε φ w hw hε⟩
  · rintro w w' ⟨φ, hφ⟩
    simpa using (hφ 1).symm
