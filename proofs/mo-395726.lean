import OMAStatements.S_mo_395726

-- Problem: mo-395726
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace FiberCounts

theorem excess (k d : ℕ) (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (hd : ∑ i, e i = d) :
    (∑ i, (e i - 1)) = d - k ∧ k ≤ d ∧ (k = d ↔ ∀ i, e i = 1) := by
  have h : (∑ i, (e i - 1)) + k = d := by
    calc
      _ = ∑ i : Fin k, ((e i - 1) + 1) := by simp [Finset.sum_add_distrib]
      _ = d := by simp only [Nat.sub_add_cancel (he _), hd]
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro hkd i
    have hle : e i - 1 ≤ ∑ j, (e j - 1) :=
      Finset.single_le_sum (f := fun j => e j - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := he i
    omega
  · intro h1
    simpa [h1] using hd

end FiberCounts

theorem OMA.solution : type_of% @OMA.S_mo_395726.main := by
  refine ⟨?_, ?_, FiberCounts.excess, ?_⟩
  · intro g d R h hg
    exact ⟨by omega, ⟨d + g - 1, by omega⟩, by omega⟩
  · intro V E F d R hEuler hFaces
    dsimp only
    constructor
    · linear_combination d * hFaces
    · linear_combination d * hEuler
  · intro X _ _ S hclosed hdiscrete
    exact hclosed.isCompact.finite hdiscrete
