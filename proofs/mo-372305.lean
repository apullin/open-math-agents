import OMAStatements.S_mo_372305

-- Problem: mo-372305
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372305.main) := by ...). No sorry, no axiom, no native_decide.

-- Elementary algebra of the equivariant Euler class e(V) = C (∏ wᵢ) * X^r in k[X]:
-- multiplicativity via Fin.prod_univ_add, injectivity of p ↦ e * p via cancellation in a domain,
-- range = (X^r) since the leading coefficient is a unit, and k[X]/(X^r) via AdjoinRoot.powerBasis'.
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_372305.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ r₁ r₂ w₁ w₂
    simp only [OMA.S_mo_372305.eulerClass, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      map_mul, pow_add]
    ring
  · intro k _ _ r w
    have he : OMA.S_mo_372305.eulerClass k w ≠ 0 ↔ ∀ i : Fin r, (w i : k) ≠ 0 := by
      simp only [OMA.S_mo_372305.eulerClass, ne_eq, mul_eq_zero, C_eq_zero, pow_eq_zero_iff',
        X_ne_zero, false_and, or_false]
      exact Finset.prod_ne_zero_iff.trans (by simp)
    rw [← he]
    constructor
    · intro hinj h0
      apply @zero_ne_one (Polynomial k)
      apply hinj
      simp [OMA.S_mo_372305.gysinMap, h0]
    · intro h p q hpq
      simp only [OMA.S_mo_372305.gysinMap, LinearMap.mulLeft_apply] at hpq
      exact mul_left_cancel₀ h hpq
  · intro k _ r w hw
    have hc : (∏ i : Fin r, (w i : k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)
    have hnat : (OMA.S_mo_372305.eulerClass k w).natDegree = r := by
      rw [OMA.S_mo_372305.eulerClass, natDegree_C_mul_X_pow _ _ hc]
    refine ⟨?_, hnat, by rw [hnat], ?_, by simp [finrank_quotient_span_eq_natDegree]⟩
    · ext p
      simp only [LinearMap.mem_range, OMA.S_mo_372305.gysinMap, LinearMap.mulLeft_apply,
        Ideal.mem_span_singleton, OMA.S_mo_372305.eulerClass]
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨C (∏ i : Fin r, (w i : k)) * q, by ring⟩
      · rintro ⟨q, rfl⟩
        refine ⟨C (∏ i : Fin r, (w i : k))⁻¹ * q, ?_⟩
        rw [show C (∏ i : Fin r, (w i : k)) * X ^ r * (C (∏ i : Fin r, (w i : k))⁻¹ * q)
            = (C (∏ i : Fin r, (w i : k)) * C (∏ i : Fin r, (w i : k))⁻¹) * (X ^ r * q) by ring,
          ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    · have hmon : (X ^ r : k[X]).Monic := monic_X_pow r
      let pb := AdjoinRoot.powerBasis' hmon
      have hdim : pb.dim = r := by simp [pb, AdjoinRoot.powerBasis'_dim]
      exact ⟨(pb.basis.reindex (finCongr hdim)).equivFun⟩
  · intro k _
    refine ⟨by simp [finrank_quotient_span_eq_natDegree], ?_⟩
    have hX : (X : k[X]) = X - C 0 := by simp
    rw [hX]
    exact ⟨quotientSpanXSubCAlgEquiv 0⟩
  · rintro k _ r w ⟨i, hi⟩
    have he : OMA.S_mo_372305.eulerClass k w = 0 := by
      rw [OMA.S_mo_372305.eulerClass,
        Finset.prod_eq_zero (f := fun j => (w j : k)) (Finset.mem_univ i) hi, C_0, zero_mul]
    have hg : OMA.S_mo_372305.gysinMap k w = 0 := by
      simp [OMA.S_mo_372305.gysinMap, he]
    refine ⟨he, hg, ?_, ?_⟩
    · rw [hg]; exact LinearMap.ker_zero
    · rw [hg]; exact LinearMap.range_zero
