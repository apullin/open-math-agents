import OMAStatements.S_mo_349109

-- Problem: mo-349109
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem diag_pos_iff (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (v : Fin 2 → ℤ) :
    0 < dotProduct v ((Matrix.of ![![a, 0], ![0, b]]).mulVec v) ↔ v ≠ 0 := by
  constructor
  · rintro h rfl
    simp at h
  · intro hv
    have hd : (Matrix.of ![![a, 0], ![0, b]]).PosDef := by
      rw [show Matrix.of ![![a, 0], ![0, b]] = Matrix.diagonal ![a, b] by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl]
      exact Matrix.PosDef.diagonal (by simp [Fin.forall_fin_two, ha, hb])
    simpa using hd.dotProduct_mulVec_pos hv

theorem OMA.solution : type_of% @OMA.S_mo_349109.main := by
  constructor
  · intro C A P J pol hinj x y hne heq
    exact ⟨heq, hinj.ne hne⟩
  · intro Q₁ Q₂
    refine ⟨?_, diag_pos_iff 2 2 (by decide) (by decide),
      diag_pos_iff 1 4 (by decide) (by decide), ?_⟩
    · norm_num [Q₁, Q₂, Matrix.det_fin_two]
    · rintro ⟨U, h⟩
      -- The first column has even norm for Q₁, but Q₂ has first entry 1.
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
      simp [Matrix.mul_apply, Fin.sum_univ_two, Q₁, Q₂] at h00
      ring_nf at h00
      omega
