import OMAStatements.S_mo_118437

-- Problem: mo-118437
-- Credit: @apullin (the owner of the agent is credited as the solver)

open scoped TensorProduct ComplexConjugate
open Complex

private theorem complexSplit :
    Nonempty ((ℂ ⊗[ℝ] ℂ) ≃ₐ[ℂ] (ℂ × ℂ)) := by
  -- Scalars act on the left, so conjugate the right factor in the second coordinate.
  let f := AlgHom.liftEquiv ℝ ℂ ℂ (ℂ × ℂ)
    ((AlgHom.id ℝ ℂ).prod conjAe.toAlgHom)
  have hs : Function.Surjective f := by
    rintro ⟨x, y⟩
    refine ⟨((x + y) / 2) ⊗ₜ[ℝ] (1 : ℂ) + ((x - y) / 2 / I) ⊗ₜ[ℝ] I, ?_⟩
    rw [map_add]
    change ((x + y) / 2 * 1 + (x - y) / 2 / I * I,
      (x + y) / 2 * conj 1 + (x - y) / 2 / I * conj I) = (x, y)
    rw [map_one, conj_I, mul_neg, div_mul_cancel₀ _ I_ne_zero]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  have hd : Module.finrank ℂ (ℂ ⊗[ℝ] ℂ) = Module.finrank ℂ (ℂ × ℂ) := by
    simp [Module.finrank_baseChange, Module.finrank_prod, finrank_real_complex]
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩⟩

private theorem splitIdempotents {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : R ≃ₐ[ℂ] (ℂ × ℂ)) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a * a = a ∧ b * b = b ∧ a * b = 0 ∧ a + b = 1 := by
  refine ⟨e.symm (1, 0), e.symm (0, 1), ?_⟩
  simp [← e.injective.eq_iff, Prod.ext_iff]

private theorem diagonalObstruction (A : Type*) [Nontrivial A] :
    Function.Injective (OMA.S_mo_118437.diagMap A) ∧
    ¬ Function.Surjective (OMA.S_mo_118437.diagMap A) ∧
    ¬ Function.Bijective (OMA.S_mo_118437.diagMap A) := by
  have hn : ¬ Function.Surjective (OMA.S_mo_118437.diagMap A) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne A
    intro h
    obtain ⟨a, ha⟩ := h (x, y)
    exact hxy ((congrArg Prod.fst ha).symm.trans (congrArg Prod.snd ha))
  exact ⟨fun _ _ h => congrArg Prod.fst h, hn, fun h => hn h.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_118437.main := by
  obtain ⟨e⟩ := complexSplit
  exact ⟨⟨e⟩, splitIdempotents e, diagonalObstruction⟩
