import OMAStatements.S_mo_139291

-- Problem: mo-139291
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_139291

private theorem hierarchy_coords (m : SuturedChi) (steps : List ℤ) :
    (runHierarchy m steps).rp = m.rp + steps.sum ∧
    (runHierarchy m steps).rm = m.rm + steps.sum := by
  induction steps generalizing m with
  | nil => simp [runHierarchy]
  | cons s rest ih =>
    simpa [runHierarchy, decomposeStep, add_assoc] using ih (decomposeStep m s)

private theorem terminal_coords (m : SuturedChi) (steps : List ℤ)
    (h : runHierarchy m steps = torusProdChi) :
    m.rp = m.rm ∧ steps.sum = -m.rp := by
  have hc := hierarchy_coords m steps
  rw [h] at hc
  change 0 = m.rp + steps.sum ∧ 0 = m.rm + steps.sum at hc
  omega

private theorem disc_sum (steps : List ℤ) (h : ∀ s ∈ steps, s = 1) :
    steps.sum = (steps.length : ℤ) := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    simp only [List.forall_mem_cons] at h
    simp [h.1, ih h.2, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_139291.main := by
  refine ⟨?_, hierarchy_coords, terminal_coords, ?_, ?_⟩
  · intro m steps
    obtain ⟨hp, hm⟩ := hierarchy_coords m steps
    rw [hp, hm, add_sub_add_right_eq_sub]
  · intro m steps ht hd
    have hs := (terminal_coords m steps ht).2
    rw [disc_sum steps hd] at hs
    omega
  · intro m steps hb ht
    obtain ⟨he, hs⟩ := terminal_coords m steps ht
    omega
