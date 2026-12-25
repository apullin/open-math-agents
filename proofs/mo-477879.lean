import OMAStatements.S_mo_477879

-- Problem: mo-477879
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477879.main) := by ...). No sorry, no axiom, no native_decide.

-- Proof sketch: (1) swap the double sum of dA i j * du j to collect the drift b;
-- (2) the transposed quadratic form equals the original by Finset.sum_comm, so the
-- symmetrization has the same quadratic form; (3) ellipticity then transfers verbatim;
-- (4) triangle inequality plus n copies of the bound C / δ; (5) C / δ ≤ C / ε for ε ≤ δ.
theorem OMA.solution : type_of% @OMA.S_mo_477879.main := by
  intro n lam Lam C A dA du d2u hlam hLam hC hA b Asym
  have hsym : ∀ ξ : Fin n → ℝ, ∑ i, ∑ j, Asym i j * ξ i * ξ j
      = ∑ i, ∑ j, A i j * ξ i * ξ j := by
    intro ξ
    have h1 : ∑ i, ∑ j, A j i * ξ i * ξ j = ∑ i, ∑ j, A i j * ξ i * ξ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    have h2 : ∑ i, ∑ j, Asym i j * ξ i * ξ j
        = (∑ i, ∑ j, A i j * ξ i * ξ j + ∑ i, ∑ j, A j i * ξ i * ξ j) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Asym]
      ring
    rw [h2, h1]
    ring
  have hb : ∀ δ : ℝ, 0 < δ → (∀ i j, |dA i j| ≤ C / δ) →
      ∀ j, |b j| ≤ (n : ℝ) * C / δ := by
    intro δ hδ hd j
    calc |b j| ≤ ∑ i, |dA i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, C / δ := Finset.sum_le_sum (fun i _ => hd i j)
      _ = (n : ℝ) * C / δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  refine ⟨?_, hsym, fun ξ => (hsym ξ).symm ▸ hA ξ, hb, ?_⟩
  · have hc : ∑ i, ∑ j, dA i j * du j = ∑ j, ∑ i, dA i j * du j := Finset.sum_comm
    simp only [b, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hc]
    ring
  · intro δ ε hε hεδ hd j
    refine le_trans (hb δ (lt_of_lt_of_le hε hεδ) hd j) ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) hC) hε hεδ
