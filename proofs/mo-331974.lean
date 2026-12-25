import OMAStatements.S_mo_331974

-- Problem: mo-331974
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial

namespace IntegralLift

variable {W : Type} [CommRing W] (p : W)

theorem X_survives (hp : ¬ IsUnit p) :
    Ideal.Quotient.mk (Ideal.span {C p * X}) X ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  apply hp
  rw [isUnit_iff_dvd_one]
  simpa using (evalRingHom (1 : W)).map_dvd h

theorem specialFiber (I : Ideal W[X]) (h : I ≤ Ideal.span {C p}) :
    Nonempty (((W[X] ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I (C p)}) ≃+*
      Polynomial (W ⧸ Ideal.span {p})) := by
  have e := DoubleQuot.quotQuotEquivQuotOfLE h
  have f := (Ideal.polynomialQuotientEquivQuotientPolynomial (Ideal.span {p})).symm
  rw [Ideal.map_span, Set.image_singleton] at e f
  exact ⟨e.trans f⟩

end IntegralLift

theorem OMA.solution : type_of% @OMA.S_mo_331974.main := by
  intro W _ p I R mk
  refine ⟨?_, IntegralLift.X_survives p, IntegralLift.specialFiber p I ?_⟩
  · rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  · exact Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _)
