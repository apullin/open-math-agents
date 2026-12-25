import OMAStatements.S_mo_373086

-- Problem: mo-373086
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace OMA

variable {R : Type} [CommRing R]

-- Test membership in the square of Ann(a) after localizing at each maximal ideal.
lemma torsion_idem
    (h : ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m)) (a : R) :
    IsIdempotentElem (Ideal.torsionOf R R a) := by
  refine le_antisymm Ideal.mul_le_left ?_
  intro x hx
  change x * a = 0 at hx
  refine Ideal.mem_of_localization_maximal fun m hm ↦ ?_
  let f := algebraMap R (Localization.AtPrime m)
  haveI := h m
  have hzero : f x * f a = 0 := by rw [← map_mul, hx, map_zero]
  rcases mul_eq_zero.mp hzero with hx' | ha'
  · rw [show algebraMap R (Localization.AtPrime m) x = 0 from hx']
    exact Ideal.zero_mem _
  · obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ a).mp ha'
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl _ _ _).mpr
      ⟨s, s.property, Ideal.mul_mem_mul hs hx⟩

lemma domain_of_local_domains [IsNoetherianRing R] [Nontrivial R]
    (he : ∀ e : R, e * e = e → e = 0 ∨ e = 1)
    (h : ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m)) :
    IsDomain R := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x a hxa
  have hfg : (Ideal.torsionOf R R a).FG := isNoetherian_def.mp inferInstance _
  obtain ⟨e, hee, hI⟩ := (Ideal.isIdempotentElem_iff_of_fg _ hfg).mp (torsion_idem h a)
  rcases he e hee with rfl | rfl
  · have hx : x ∈ Ideal.torsionOf R R a := hxa
    left
    simpa [hI] using hx
  · right
    apply (Ideal.torsionOf_eq_top_iff R a).mp
    rw [hI, Ideal.submodule_span_eq]
    simp

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_373086.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    constructor
    · intro h
      exact ⟨inferInstance, fun _ he ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he,
        fun _ _ ↦ inferInstance⟩
    · rintro ⟨hR, he, h⟩
      exact OMA.domain_of_local_domains he h
  · intro R _ _ _ he h
    haveI := OMA.domain_of_local_domains he h
    exact ⟨inferInstance, fun hc ↦ IsIntegrallyClosed.of_localization_maximal
      fun m _ _ ↦ hc m⟩
  · intro R _ h
    exact isReduced_ofLocalizationMaximal R fun m _ ↦ h m
