import OMAStatements.S_mo_333083

-- Problem: mo-333083
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma genus_gap (d : ℤ) : (d - 1) * (d - 2) ≠ 4 := by
  intro h
  rcases le_or_gt d 3 with h₁ | h₁
  · rcases le_or_gt 0 d with h₂ | h₂
    · interval_cases d <;> norm_num at h
    · nlinarith [show d ≤ -1 by omega]
  · nlinarith [show 4 ≤ d by omega]

private lemma hodge_lower_bound {A c k : ℤ} (ha : 0 ≤ A) (hc : 0 ≤ c)
    (hk : k ^ 2 ≤ A * c) : 0 ≤ c + 4 * k + 4 * A := by
  rcases hc.eq_or_lt with h | h
  · subst c
    have : k = 0 := by simpa [sq_nonpos_iff] using hk
    omega
  · apply nonneg_of_mul_nonneg_left _ h
    linarith only [hk, sq_nonneg (c + 2 * k)]

theorem OMA.solution : type_of% @OMA.S_mo_333083.main := by
  refine ⟨genus_gap, ?_, ?_⟩
  · intro d hd
    dsimp only
    constructor
    · ring
    · nlinarith
  · intro χ A c k g χC ha hc hadj hrr hk
    constructor
    · linarith
    · intro hlarge
      linarith [hodge_lower_bound ha hc hk]
