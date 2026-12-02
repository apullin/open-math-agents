import OMAStatements.S_mo_202788

-- Problem: mo-202788
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma two_pow_mod_seven (k : ℕ) : 2 ^ (3 * k) % 7 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hcard
  have h2 : (2 : F) = 0 := by
    have h0 : ((Fintype.card F : ℕ) : F) = 0 := by
      have h := addOrderOf_dvd_card (x := (1 : F))
      have hns : Fintype.card F • (1 : F) = 0 := by
        rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
        exact h
      simp only [nsmul_eq_mul, mul_one] at hns
      exact hns
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at h0
    exact eq_zero_of_pow_eq_zero h0
  have hadd : ∀ x y : F, (x + y) ^ 4 + (x + y) ^ 2 + (x + y)
      = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) := by
    intro x y
    have hsq : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      linear_combination a * b * h2
    have h4 : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
      have : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
      rw [this, hsq, hsq]
      ring
    rw [h4, hsq]
    ring
  refine ⟨hadd, ?_⟩
  intro hq
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  set z : F := x + y
  have hz : z ^ 4 + z ^ 2 + z = 0 := by
    have h1 := hadd x y
    change z ^ 4 + z ^ 2 + z = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) at h1
    dsimp only at hxy
    rw [h1, hxy]
    linear_combination (y ^ 4 + y ^ 2 + y) * h2
  have hz0 : z = 0 := by
    by_contra hne
    have h3 : z ^ 3 + z + 1 = 0 := by
      have : z * (z ^ 3 + z + 1) = 0 := by
        linear_combination hz
      exact (mul_eq_zero.mp this).resolve_left hne
    have h7 : z ^ 7 = 1 := by
      linear_combination (z ^ 4 - z ^ 2 + z - 1) * h3 + (z ^ 3 - z ^ 4) * h2
    have hfermat : z ^ (2 ^ q) = z := by
      rw [← hcard]
      exact FiniteField.pow_card z
    have hmod : q % 3 = 1 ∨ q % 3 = 2 := by
      have hdiv : q % 3 ≠ 0 := fun h => hq (Nat.dvd_of_mod_eq_zero h)
      omega
    have hqeq : q = 3 * (q / 3) + q % 3 := (Nat.div_add_mod q 3).symm
    rcases hmod with h1 | h2m
    · have h2q : 2 ^ q % 7 = 2 := by
        rw [hqeq, h1, Nat.pow_add, Nat.mul_mod, two_pow_mod_seven]
      have hdiv : 2 ^ q = 7 * (2 ^ q / 7) + 2 := by
        have := (Nat.div_add_mod (2 ^ q) 7).symm
        omega
      have hz2 : z ^ 2 = z := by
        calc z ^ 2 = (z ^ 7) ^ (2 ^ q / 7) * z ^ 2 := by rw [h7, one_pow, one_mul]
          _ = z ^ (7 * (2 ^ q / 7) + 2) := by rw [pow_add, pow_mul]
          _ = z ^ (2 ^ q) := by rw [← hdiv]
          _ = z := hfermat
      have hz1 : z = 1 := by
        have : z * (z - 1) = 0 := by linear_combination hz2
        have hsub := (mul_eq_zero.mp this).resolve_left hne
        exact sub_eq_zero.mp hsub
      rw [hz1] at h3
      have : (1 : F) = 0 := by linear_combination h3 - h2
      exact one_ne_zero this
    · have h2q : 2 ^ q % 7 = 4 := by
        rw [hqeq, h2m, Nat.pow_add, Nat.mul_mod, two_pow_mod_seven]
      have hdiv : 2 ^ q = 7 * (2 ^ q / 7) + 4 := by
        have := (Nat.div_add_mod (2 ^ q) 7).symm
        omega
      have hz4 : z ^ 4 = z := by
        calc z ^ 4 = (z ^ 7) ^ (2 ^ q / 7) * z ^ 4 := by rw [h7, one_pow, one_mul]
          _ = z ^ (7 * (2 ^ q / 7) + 4) := by rw [pow_add, pow_mul]
          _ = z ^ (2 ^ q) := by rw [← hdiv]
          _ = z := hfermat
      have hsq0 : z ^ 2 = 0 := by
        linear_combination hz - hz4 - z * h2
      exact hne (eq_zero_of_pow_eq_zero hsq0)
  linear_combination hz0 - y * h2
