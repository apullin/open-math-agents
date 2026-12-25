import OMAStatements.S_mo_365109

-- Problem: mo-365109
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MvPolynomial

lemma real_open_vanishing {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (p : MvPolynomial ι ℝ)
    (hp : ∀ x ∈ U, eval x p = 0) : p = 0 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf (i : ι) : (Metric.ball (a i) r).Infinite :=
    infinite_of_mem_nhds (a i) (Metric.ball_mem_nhds _ hr)
  choose S hS hcard using fun i =>
    (hinf i).exists_subset_card_eq (p.degreeOf i + 1)
  apply eq_zero_of_eval_zero_at_prod_finset p S
  · intro i
    rw [hcard i]
    exact Nat.lt_succ_self _
  · intro x hx
    apply hp x
    apply hball
    exact (dist_pi_lt_iff hr).mpr fun i => hS i (hx i)

theorem OMA.solution : type_of% @OMA.S_mo_365109.main := by
  intro n U hU hne
  refine ⟨real_open_vanishing hU hne, ?_⟩
  intro p q hpq
  apply sub_eq_zero.mp
  apply real_open_vanishing hU hne
  intro x hx
  rw [map_sub, hpq x hx, sub_self]
