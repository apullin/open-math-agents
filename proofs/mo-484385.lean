import OMAStatements.S_mo_484385

-- Problem: mo-484385
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_484385

private lemma delta_symm {n : ℕ} (i j : Fin n) : delta i j = delta j i := by
  simp [delta, eq_comm]

private lemma symbols (n : ℕ) (e : ℝ) (u : Fin n → ℝ) (k i j : Fin n) (he : 0 < e) :
    christoffel e u k i j = delta k j * u i + delta k i * u j - delta i j * u k := by
  unfold christoffel
  rw [Finset.sum_eq_single k]
  · unfold dMetric
    rw [show delta k k = 1 by simp [delta], delta_symm j k, delta_symm i k]
    field_simp
    <;> ring
  · intro l _ hl
    simp [delta, Ne.symm hl]
  · simp

private lemma hessian (n : ℕ) (e : ℝ) (u : Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (i j : Fin n) (he : 0 < e) :
    covHess e u H p i j = H i j - u i * p j - u j * p i + delta i j * ∑ k, u k * p k := by
  unfold covHess
  simp only [fun k => symbols n e u k i j he, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp [delta, ite_mul]
  <;> ring

private lemma trace_formula (n : ℕ) (e : ℝ) (u : Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (he : 0 < e) :
    ∑ i, covHess e u H p i i = ∑ i, H i i + ((n : ℝ) - 2) * ∑ k, u k * p k := by
  simp only [fun i => hessian n e u H p i i he, delta, if_true, one_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_484385.main := by
  refine ⟨symbols, hessian, trace_formula, ?_⟩
  intro e u H T p he hT
  have ht := trace_formula 2 e u H p he
  simpa [hT, Fin.sum_univ_two] using ht.symm
