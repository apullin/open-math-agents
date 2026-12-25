import OMAStatements.S_mo_299510

-- Problem: mo-299510
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_299510

-- Keep the first coordinate: it determines the next odd-genus evaluation.
private theorem even_handles (t : ℚ) (k : ℕ) :
    (handleT t)^[2 * k] (1, 0) = (2 ^ (2 * k) * t ^ k, 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext <;> simp [handleT, pow_add, pow_succ] <;> ring

private theorem zero_handles (g : ℕ) (hg : 2 ≤ g) :
    (handleT 0)^[g] (1, 0) = (0, 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Nat.add_comm, Function.iterate_add_apply]
  rw [show (handleT 0)^[2] (1, 0) = (0, 0) by simpa using even_handles 0 1]
  exact Function.iterate_fixed (f := handleT 0) (by simp [handleT]) n

theorem OMA.solution : type_of% @OMA.S_mo_299510.main := by
  intro t x y z k
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mulT, Prod.ext_iff]
    repeat' first | constructor | ring
  · intro h
    exact Prod.ext (by simpa [counit, mulT] using h (0, 1))
      (by simpa [counit, mulT] using h (1, 0))
  · simp only [comulT, mulT, actL, actR, Prod.ext_iff]
    repeat' first | constructor | ring
  · ext <;> simp only [handleT, mulT] <;> ring
  · rw [Function.iterate_succ_apply', even_handles]
    simp [counit, handleT, pow_succ]
    ring
  · refine ⟨rfl, ?_, fun g hg => ?_⟩
    · norm_num [counit, handleT]
    · rw [zero_handles g hg]
      rfl
  · norm_num [mulT, Prod.ext_iff]
