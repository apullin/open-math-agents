import OMAStatements.S_mo_291645

-- Problem: The inverse of sum of two positive matrices with almost orthogonal supports
-- Upstream: OMA.S_mo_291645.main
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba hright hleft
  have hcomm : (a + b) * a = a * (a + b) := by
    simp only [add_mul, mul_add, hab, hba, add_zero]
  have h : (a + b) * (a * c * a) = (a + b) * a := calc
    (a + b) * (a * c * a) = ((a + b) * a) * c * a := by
      simp only [mul_assoc]
    _ = (a * (a + b)) * c * a := by rw [hcomm]
    _ = a * a := by rw [mul_assoc a (a + b) c, hright, mul_one]
    _ = (a + b) * a := by rw [add_mul, hba, add_zero]
  simpa only [← mul_assoc c (a + b), hleft, one_mul] using congrArg (fun x => c * x) h
