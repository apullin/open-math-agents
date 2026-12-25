import OMAStatements.S_mo_80275

-- Problem: mo-80275
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Kazhdan-Lusztig (1979) multiplication identities in the Iwahori-Hecke algebra H(S_3) (MO 80275).

open OMA.S_mo_80275 in
theorem OMA.solution : type_of% @OMA.S_mo_80275.main := by
  intro R _ v
  have hv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := Units.mul_inv v
  have h6 : mulCs v (Cts v) = fun i => Csts v i + Cs v i := by
    ext i; fin_cases i <;> dsimp [Cts, Cs, Csts, mulCs, mulCt, mulTs, mulTt, e1, qParam] <;> grind
  refine ⟨?_, ?_, ?_, ?_, ?_, h6, ?_, ?_, fun _ hEq => ?_⟩
  · intro x; ext i; fin_cases i <;> dsimp [mulTs, qParam] <;> ring
  · intro x; ext i; fin_cases i <;> dsimp [mulTt, qParam] <;> ring
  · intro x; ext i; fin_cases i <;> dsimp [mulTs, mulTt, qParam] <;> ring
  · ext i; fin_cases i <;> dsimp [Cs, mulCs, mulTs, e1, qParam] <;> grind
  · ext i; fin_cases i <;> dsimp [Ct, mulCt, mulTt, e1, qParam] <;> grind
  · ext i; fin_cases i <;> dsimp [Cst, Ct, Csts, mulCs, mulCt, mulTs, mulTt, e1, qParam] <;> grind
  · ext i; fin_cases i <;> dsimp [Csts, mulCs, mulTs, qParam] <;> grind
  · have hEq1 : (fun i => Csts v i + Cs v i) 1 = Csts v 1 := by rw [← h6, hEq]
    dsimp [Cs, mulCs, mulTs, e1] at hEq1
    simp at hEq1
