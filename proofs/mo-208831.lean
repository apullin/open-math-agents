import OMAStatements.S_mo_208831

-- Problem: mo-208831
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_208831 MvPolynomial TensorProduct

private theorem node_kernel (K : Type) [Field K] :
    nodeJacIdeal K = RingHom.ker (aeval (R := K) (0 : Fin 2 → K)) := by
  ext p
  change p ∈ nodeJacIdeal K ↔ eval (0 : Fin 2 → K) p = 0
  have vars : Set.range (X : Fin 2 → MvPolynomial (Fin 2) K) = {X 0, X 1} := by
    ext q
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm]
  rw [eval_zero, nodeJacIdeal, ← vars]
  change p ∈ idealOfVars (Fin 2) K ↔ coeff 0 p = 0
  -- At exponent one the only monomial of smaller degree is the constant.
  simpa [Finsupp.degree_eq_zero_iff, Nat.lt_one_iff] using
    (mem_pow_idealOfVars_iff' 1 p)

private theorem node_finrank (K : Type) [Field K] :
    Module.finrank K (MvPolynomial (Fin 2) K ⧸ nodeJacIdeal K) = 1 := by
  have surj : Function.Surjective (aeval (R := K) (0 : Fin 2 → K)) :=
    fun c => ⟨C c, by simp⟩
  rw [node_kernel, (Ideal.quotientKerAlgEquivOfSurjective surj).toLinearEquiv.finrank_eq,
    Module.finrank_self]

theorem OMA.solution : type_of% @OMA.S_mo_208831.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g n i k hi hk h₁ h₂
    unfold isStable at h₁ h₂
    unfold isStable moduliDim
    omega
  · intro g n hg
    unfold isStable moduliDim
    omega
  · norm_num [moduliDim]
  · intro K _ H1 H2 E T1 T2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dη sm hinj hsurj hex h₁ h₂
    have ht : Module.finrank K (T1 ⊗[K] T2) = 1 := by
      rw [Module.finrank_tensorProduct, h₁, h₂, one_mul]
    refine ⟨ht, ?_, ?_⟩
    · rw [← sm.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hsurj,
        finrank_top, ht, ← hex, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
        Nat.add_comm]
    · intro v
      rw [← LinearMap.mem_range, hex, LinearMap.mem_ker]
  · intro K _
    refine ⟨?_, node_finrank K, ?_⟩
    · rw [node_kernel, RingHom.mem_ker, map_one]
      exact one_ne_zero
    · intro p
      rw [node_kernel, RingHom.mem_ker]
      rfl
  · intro K _
    constructor
    · simp [Module.finrank_tensorProduct]
    · rw [Fintype.card_perm, Fintype.card_fin]
      rfl
