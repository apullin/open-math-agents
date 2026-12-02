import OMAStatements.S_mo_451754

-- Problem: mo-451754
-- Credit: @apullin
theorem OMA.solution : type_of% @OMA.S_mo_451754.main := by
  intro K _ C A
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
