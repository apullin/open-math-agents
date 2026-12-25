import OMAStatements.S_mo_495784

-- Problem: mo-495784
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem coord_swap {B : Type} [AddCommGroup B] (e : B ≃ₗ[ℤ] ℤ) (x y : B) :
    e x • y = e y • x := by
  apply e.injective
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

private theorem quotient_annihilator {B : Type} [AddCommGroup B] (e : B ≃ₗ[ℤ] ℤ)
    (P : Submodule ℤ B) {x : B} (hx : x ∈ P) (hne : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ q : B ⧸ P, n • q = 0 := by
  refine ⟨(e x).natAbs, Int.natAbs_pos.mpr ((map_ne_zero_iff e e.injective).mpr hne), ?_⟩
  intro q
  have h : e x • q = 0 := by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective P q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, coord_swap e]
    exact P.smul_mem _ hx
  rcases Int.natAbs_eq (e x) with he | he <;> rw [he] at h <;> simpa using h

private theorem coord_dependence {B : Type} [AddCommGroup B] (e : B ≃ₗ[ℤ] ℤ) (x y : B) :
    ∃ c d : ℤ, (c ≠ 0 ∨ d ≠ 0) ∧ c • x + d • y = 0 := by
  by_cases hy : y = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hy]⟩
  refine ⟨e y, -e x, Or.inl ((map_ne_zero_iff e e.injective).mpr hy), ?_⟩
  rw [neg_smul, coord_swap e y x, add_neg_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_495784.main := by
  intro A B _ _ _ _ _ _ f hf
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  refine ⟨hle, ?_⟩
  rintro hB ⟨a, ha⟩
  have hpos : 0 < Module.finrank ℤ A := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨a, ha⟩
  obtain ⟨u⟩ := Module.nonempty_linearEquiv_iff_finrank_eq_one.mpr hB
  obtain ⟨n, hn, hk⟩ := quotient_annihilator u.symm (LinearMap.range f)
    (LinearMap.mem_range_self f a) ((map_ne_zero_iff f hf).mpr ha)
  exact ⟨by omega, fun q => ⟨n, hn, hk q⟩, coord_dependence u.symm⟩
