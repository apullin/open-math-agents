import OMAStatements.S_mo_350982

-- Problem: mo-350982
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_350982
open Module

-- Multiplying the anti-fixed difference by i makes both kernel and range fixed.
private theorem fixed_finrank {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : V →ₗ[ℝ] V)
    (hinv : ∀ v : V, σ (σ v) = v)
    (hconj : ∀ (c : ℂ) (v : V), σ (c • v) = (starRingEnd ℂ c) • σ v) :
    2 * finrank ℝ (fixedSub σ) = finrank ℝ V := by
  let f : V →ₗ[ℝ] V := Complex.I • (LinearMap.id - σ)
  have hk : LinearMap.ker f = fixedSub σ := by
    ext v
    change Complex.I • (v - σ v) = 0 ↔ σ v = v
    rw [smul_eq_zero, or_iff_right Complex.I_ne_zero, sub_eq_zero, eq_comm]
  have hr : LinearMap.range f = fixedSub σ := by
    ext v
    change (∃ w, Complex.I • (w - σ w) = v) ↔ σ v = v
    constructor
    · rintro ⟨w, rfl⟩
      rw [hconj, map_sub, hinv, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    · intro hv
      refine ⟨(-Complex.I / 2) • v, ?_⟩
      rw [hconj, hv, ← sub_smul, smul_smul]
      suffices Complex.I * (-Complex.I / 2 - starRingEnd ℂ (-Complex.I / 2)) = 1 by
        rw [this, one_smul]
      simp only [map_div₀, map_neg, Complex.conj_I, map_ofNat, neg_neg]
      linear_combination -Complex.I_mul_I
  have h := f.finrank_range_add_finrank_ker
  rwa [hr, hk, ← two_mul] at h

theorem OMA.solution : type_of% @OMA.S_mo_350982.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ _
    exact finrank_real_of_complex V
  · intro T0 T1 _ _ _ _ _ _
    rw [finrank_real_of_complex T0, finrank_real_of_complex T1, vdim2]
    push_cast
    rw [← mul_sub]
    exact ⟨rfl, even_two_mul _⟩
  · intro V _ _ _ σ hinv hconj
    have h := fixed_finrank σ hinv hconj
    refine ⟨h, ?_⟩
    rw [finrank_real_of_complex V] at h
    omega
  · rintro t e ⟨m, hm⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num, by norm_num⟩
  · intro d k
    omega

