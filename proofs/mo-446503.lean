import OMAStatements.S_mo_446503

-- Problem: mo-446503
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_446503

private theorem two_nonzero_coords {K : Type*} [Field K] {n : ℕ} {x : Fin n → K}
    (hs : ∑ i, x i ^ 2 = 0) (hx : x ≠ 0) :
    ∃ i j, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have second : ∃ j, j ≠ i ∧ x j ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hs
    · exact pow_ne_zero 2 hi hs
    · intro j _ hji
      simp [h j hji]
  obtain ⟨j, hji, hj⟩ := second
  exact ⟨i, j, hji.symm, hi, hj⟩

private theorem pencil_congruence_det {R : Type*} [CommRing R] {n : ℕ}
    (A M N : Matrix (Fin n) (Fin n) R) (u v : R) :
    (u • (A.transpose * M * A) + v • (A.transpose * N * A)).det =
      A.det ^ 2 * (u • M + v • N).det := by
  have h : A.transpose * (u • M + v • N) * A =
      u • (A.transpose * M * A) + v • (A.transpose * N * A) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_446503.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ n lam x htwo hlam hs hx
    obtain ⟨i, j, hij, hi, hj⟩ := two_nonzero_coords hs hx
    refine ⟨i, j, hij, ?_⟩
    have hdiff : lam j - lam i ≠ 0 := sub_ne_zero.mpr (hlam.ne hij.symm)
    convert mul_ne_zero (mul_ne_zero (mul_ne_zero htwo hi) (mul_ne_zero htwo hj)) hdiff using 1
    ring
  · intro R _ n lam c u v
    unfold pencilDisc
    have h (i : Fin n) : c * u - lam i * (c * v) = c * (u - lam i * v) := by ring
    simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro K _ n lam hlam
    refine ⟨fun _ _ => Matrix.det_diagonal, ?_, ?_⟩
    · intro u v
      simp [pencilDisc, Finset.prod_eq_zero_iff, sub_eq_zero]
    · intro i j c _ hij hc
      rw [mul_one] at hc
      exact hlam (by simpa [← hc] using hij)
  · intro R _ n g M N u v
    exact pencil_congruence_det g.1 M N u v
  · intro k _
    unfold doubleCoverGenus
    push_cast
    norm_num <;> omega
