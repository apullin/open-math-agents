import OMAStatements.S_mo_448966

-- Problem: mo-448966
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem five_coordinates :
    Nonempty ({k : Matrix (Fin 3) (Fin 3) ℝ // k.transpose = k ∧ k.trace = 0} ≃
      (Fin 5 → ℝ)) := by
  refine ⟨{
    toFun := fun k => ![k.val 0 0, k.val 0 1, k.val 0 2, k.val 1 1, k.val 1 2]
    invFun := fun v => ⟨!![v 0, v 1, v 2; v 1, v 3, v 4; v 2, v 4, -(v 0 + v 3)],
      by constructor
         · ext i j
           fin_cases i <;> fin_cases j <;> rfl
         · simp [Matrix.trace, Fin.sum_univ_succ]
           <;> ring⟩
    left_inv := ?_
    right_inv := ?_
  }⟩
  · rintro ⟨k, hs, ht⟩
    have symm (i j : Fin 3) : k i j = k j i := congrArg (fun m => m j i) hs
    have diag : -(k 0 0 + k 1 1) = k 2 2 := by
      simp [Matrix.trace, Fin.sum_univ_succ] at ht
      linarith
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact diag | exact symm _ _
  · intro v
    funext i
    fin_cases i <;> rfl

private theorem frobenius_sq (k : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ ∑ i, ∑ j, (k i j) ^ 2 ∧ ((∑ i, ∑ j, (k i j) ^ 2) = 0 ↔ k = 0) := by
  have row (i : Fin 3) : 0 ≤ ∑ j, (k i j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (k i j)
  refine ⟨Finset.sum_nonneg (fun i _ => row i), ?_, ?_⟩
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (k i j))).mp hi j
      (Finset.mem_univ j)
    simpa using hj
  · rintro rfl
    simp

private theorem scaled_deriv (φ u : ℝ → ℝ) (t : ℝ) (hne : φ t ≠ 0)
    (hp : DifferentiableAt ℝ φ t) (hu : DifferentiableAt ℝ (deriv u) t) :
    deriv (fun s => (φ s)⁻¹ * deriv u s) t =
      (φ t)⁻¹ * deriv (deriv u) t - (φ t)⁻¹ ^ 2 * deriv φ t * deriv u t := by
  rw [((hp.hasDerivAt.fun_inv hne).fun_mul hu.hasDerivAt).deriv, div_eq_mul_inv, ← inv_pow]
  ring

private theorem wave_trace (φ : ℝ) (A B H F : Matrix (Fin 3) (Fin 3) ℝ)
    (ha : A.trace = 0) (hb : B.trace = 0)
    (h : -(φ⁻¹ ^ 2) • A + B = (φ⁻¹ ^ 2) • H + F) :
    (φ⁻¹ ^ 2) * H.trace + F.trace = 0 := by
  simpa [Matrix.trace_add, Matrix.trace_smul, ha, hb] using congrArg Matrix.trace h.symm

private theorem endpoint_bound (a b : ℝ) (φ c : ℝ → ℝ) (hab : a ≤ b)
    (hs : ∀ x ∈ Set.Icc a b, 0 ≤ c x ∧ 0 ≤ φ x)
    (hd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x ∧
      DifferentiableAt ℝ (deriv φ) x ∧ deriv (deriv φ) x = c x * φ x)
    (x : ℝ) (hx : x ∈ Set.Icc a b) : φ x ≤ max (φ a) (φ b) := by
  have hc : ConvexOn ℝ (Set.Icc a b) φ := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc a b)
      (fun y hy => (hd y hy).1.differentiableWithinAt)
      (fun y hy => (hd y hy).2.1.differentiableWithinAt) ?_
    intro y hy
    change 0 ≤ deriv (deriv φ) y
    rw [(hd y hy).2.2]
    exact mul_nonneg (hs y hy).1 (hs y hy).2
  exact hc.le_max_of_mem_Icc (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hx

theorem OMA.solution : type_of% @OMA.S_mo_448966.main := by
  exact ⟨five_coordinates, frobenius_sq,
    fun φ u t hne hp _ hu => scaled_deriv φ u t hne hp hu,
    wave_trace, endpoint_bound⟩
