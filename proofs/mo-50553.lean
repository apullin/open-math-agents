import OMAStatements.S_mo_50553

-- Problem: mo-50553
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_50553

private lemma weighted_pos {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hne : p ≠ 0 ∨ q ≠ 0) :
    0 < a * p + b * q := by
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne hp h.symm)) (mul_nonneg hb.le hq)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hp) (mul_pos hb (lt_of_le_of_ne hq h.symm))

private lemma effective_pos (e : ℕ) (x : ℝ × ℝ) (hx : x ∈ kahlerCone e)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hne : p ≠ 0 ∨ q ≠ 0) :
    0 < intPair e x (p, q) := by
  have h := weighted_pos (sub_pos.mpr hx.2) hx.1 hp hq hne
  dsimp [intPair]
  linarith only [h]

theorem OMA.solution : type_of% @OMA.S_mo_50553.main := by
  intro e
  refine ⟨?_, ?_, effective_pos e, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [kahlerCone, intPair, fiberClass, negCurve, neg_mul, neg_add_eq_sub, sub_pos]
  · intro x hx
    have hb := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg e) hx.1.le) hx.2
    exact effective_pos e x hx x.1 x.2 hx.1.le hb.le (.inl hx.1.ne')
  · intro x hx y hy t ht ht'
    have hu := sub_nonneg.mpr ht'
    have hn : t ≠ 0 ∨ 1 - t ≠ 0 := by
      by_cases h : t = 0
      · exact Or.inr (by simp [h])
      · exact Or.inl h
    constructor
    · simpa only [mul_comm] using weighted_pos hx.1 hy.1 ht hu hn
    · dsimp
      linarith only [weighted_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ht hu hn]
  · intro x hx hneg
    exact (neg_nonpos.mpr hx.1.le).not_gt hneg.1
  · simp [kahlerCone, fiberClass]
  · norm_num [kahlerCone, c1Class]
    rw [show (e : ℝ) * 2 < (e : ℝ) + 2 ↔ (e : ℝ) < 2 by constructor <;> intro h <;> linarith]
    norm_cast
    omega
