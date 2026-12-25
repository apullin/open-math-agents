import OMAStatements.S_mo_121022

-- Problem: mo-121022
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem two_minors {K : Type} [Field K] {m : ℕ} {a b c d : K}
    (ends : (a*d)^(m+1) = (c*b)^(m+1))
    (adj : a^(m+1) * (c^m*d) = c^(m+1) * (a^m*b)) :
    a*d = c*b := by
  by_cases ha : a = 0
  · symm
    simpa [ha] using ends.symm
  by_cases hc : c = 0
  · simpa [hc] using ends
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m ha) (pow_ne_zero m hc))
  rw [pow_succ, pow_succ] at adj
  exact (show a^m * c^m * (a*d) = a^m * a * (c^m*d) by ac_rfl).trans
    (adj.trans (by ac_rfl))

private theorem ordered_minor {K : Type} [CommMonoid K] {a b c d : K}
    (h : a*d = c*b) {i j k l : ℕ} (deg : i+j = k+l) (hi : k ≤ i) :
    a^i*b^j * (c^k*d^l) = c^i*d^j * (a^k*b^l) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hl : l = j+t := by omega
  rw [hl, pow_add, pow_add, pow_add, pow_add]
  calc
    _ = (a^k*b^j) * (c^k*d^j) * (a*d)^t := by rw [mul_pow]; ac_rfl
    _ = _ := by rw [h, mul_pow]; ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_121022.main := by
  intro K _ m a b c d
  constructor
  · intro H
    apply two_minors (m := m)
    · simpa only [mul_pow, pow_zero, mul_one, one_mul] using
        H (m+1) 0 0 (m+1) rfl (Nat.zero_add _)
    · simpa only [pow_zero, mul_one, pow_one] using H (m+1) 0 m 1 rfl rfl
  · intro h i j k l hij hkl
    rcases le_total k i with hi | hi
    · exact ordered_minor h (hij.trans hkl.symm) hi
    · simpa only [mul_comm] using ordered_minor h.symm (hkl.trans hij.symm) hi
