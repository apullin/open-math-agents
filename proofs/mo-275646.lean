import OMAStatements.S_mo_275646

-- Problem: mo-275646
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_275646.main := by
  intro R _ u n hn
  refine ⟨fun hsep ↦ ?_, Polynomial.separable_X_pow_sub_C_unit u⟩
  by_contra hnu
  obtain ⟨m, hm, hnm⟩ := Ideal.exists_le_maximal (Ideal.span {(n : R)})
    (mt Ideal.span_singleton_eq_top.mp hnu)
  letI := Ideal.Quotient.field m
  let q := Ideal.Quotient.mk m
  have hmap : (Polynomial.X ^ n - Polynomial.C (q u)).Separable := by
    simpa using hsep.map (f := q)
  have hu0 : q u ≠ 0 := (u.isUnit.map q).ne_zero
  have hn0 : (n : R ⧸ m) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hnm (Ideal.mem_span_singleton_self _))
  exact (Polynomial.X_pow_sub_C_separable_iff hn hu0).mp hmap hn0
