import OMAStatements.S_mo_368375

-- Problem: mo-368375
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_368375.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G Q _ _ N _ ρ
    constructor
    · rintro ⟨ψ, hinj, rfl⟩
      rw [MonoidHom.ker_comp_of_injective _ _ hinj, QuotientGroup.ker_mk']
    · intro h
      subst N
      exact ⟨QuotientGroup.kerLift ρ, QuotientGroup.kerLift_injective ρ, rfl⟩
  · intro G Q₁ Q₂ _ _ _ ρ₁ ρ₂ h
    exact ⟨(QuotientGroup.quotientKerEquivRange ρ₁).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq h).trans
        (QuotientGroup.quotientKerEquivRange ρ₂))⟩
  · intro m h hs
    have single (w : ℕ → ℤ) :
        (∑ i ∈ Finset.range (2 * m + 1), w i * (h i : ℤ)) = w m * (h m : ℤ) := by
      apply Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))
      intro i _ hi
      simp [hs i hi]
    exact ⟨single (fun i => i), by simpa using single (fun i => (i : ℤ) - m)⟩

