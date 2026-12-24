import OMAStatements.S_mo_467697

-- Problem: mo-467697
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Module LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_467697.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K C0 C1 C2 _ _ _ _ _ _ _ _ _ _ d0 d1 hd
    have hB : range d0 ≤ ker d1 := range_le_ker_iff.mpr hd
    have hmid := ((range d0).comap (ker d1).subtype).finrank_quotient_add_finrank
    rw [(Submodule.comapSubtypeEquivOfLe hB).finrank_eq] at hmid
    have hlast := (range d1).finrank_quotient_add_finrank
    have r0 := d0.finrank_range_add_finrank_ker
    have r1 := d1.finrank_range_add_finrank_ker
    dsimp only
    constructor <;> omega
  · intro K _ n hn
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hs : Function.Surjective (Matrix.traceLinearMap (Fin n) K K) :=
      Matrix.trace_surjective
    have h := (Matrix.traceLinearMap (Fin n) K K).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hs, finrank_top, add_comm] at h
    have dim : finrank K (ker (Matrix.traceLinearMap (Fin n) K K)) + 1 = n ^ 2 := by
      simpa [Module.finrank_matrix, pow_two] using h
    refine ⟨?_, dim, Nat.eq_sub_of_add_eq dim⟩
    intro X _ Y _
    change (X * Y - Y * X).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
  · intro K _ n g X hX
    exact (Matrix.trace_units_conj g X).trans hX
