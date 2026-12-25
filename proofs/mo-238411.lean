import OMAStatements.S_mo_238411

-- Problem: mo-238411
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem mass_counts (p : ℕ) (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) :
    let a : ℕ := if p % 3 = 2 then 1 else 0
    let b : ℕ := if p % 4 = 3 then 1 else 0
    let n := p / 12 + if p % 12 = 1 then 0 else if p % 12 = 11 then 2 else 1
    n = p / 12 + a + b ∧ p - 1 = 12 * (p / 12) + 4 * a + 6 * b := by
  dsimp only
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_238411.main := by
  intro p hp h5 a b n
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_def.mp hp).2 2 h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_def.mp hp).2 3 h
    omega
  obtain ⟨hn, he⟩ := mass_counts p h2 h3
  change n = p / 12 + a + b at hn
  change p - 1 = 12 * (p / 12) + 4 * a + 6 * b at he
  have hg : n - a - b = p / 12 := by omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hg, he]
  push_cast
  ring
