import OMAStatements.S_mo_80784

-- Problem: mo-80784
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial OMA.S_mo_80784

private lemma factor_deriv (K : Type) [Field K] (m n : ℕ) (c x : K) :
    (derivative (C c * X ^ (m + 1) * (1 - X) ^ (n + 1))).eval x =
      c * x ^ m * (1 - x) ^ n *
        (((m + 1 : ℕ) : K) - x * ((m + 1 + (n + 1) : ℕ) : K)) := by
  simp [derivative_mul, derivative_pow_succ]
  ring

private lemma ratio_eval (K : Type) [Field K] [CharZero K] (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (belyi K m n).eval ((m : K) / ((m + n : ℕ) : K)) = 1 := by
  have hm' := (Nat.cast_ne_zero (R := K)).mpr hm.ne'
  have hn' := (Nat.cast_ne_zero (R := K)).mpr hn.ne'
  have hs := (Nat.cast_ne_zero (R := K)).mpr (Nat.add_pos_left hm n).ne'
  have he : 1 - (m : K) / ((m + n : ℕ) : K) = n / ((m + n : ℕ) : K) := by
    rw [← div_self hs, ← sub_div, Nat.cast_add, add_sub_cancel_left]
  simp only [belyi, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, he, div_pow, pow_add]
  field_simp

private lemma critical (K : Type) [Field K] [CharZero K] (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (x : K) (hx : (derivative (belyi K m n)).eval x = 0) :
    x = 0 ∨ x = 1 ∨ x = (m : K) / ((m + n : ℕ) : K) := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  by_cases h1 : x = 1
  · exact Or.inr (Or.inl h1)
  have hm' := (Nat.cast_ne_zero (R := K)).mpr hm.ne'
  have hn' := (Nat.cast_ne_zero (R := K)).mpr hn.ne'
  have hs := (Nat.cast_ne_zero (R := K)).mpr (Nat.add_pos_left hm n).ne'
  have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [belyi, factor_deriv] at hx
  right
  right
  apply (eq_div_iff hs).mpr
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by positivity))).symm

private lemma move_ratio (q : ℚ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    (0 < q ∧ q < 1) ∨ (0 < 1 / q ∧ 1 / q < 1) ∨
      (0 < q / (q - 1) ∧ q / (q - 1) < 1) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have hd : q - 1 < 0 := by linarith
    exact Or.inr (Or.inr ⟨div_pos_of_neg_of_neg h hd, (div_lt_one_of_neg hd).mpr (by linarith)⟩)
  rcases lt_or_gt_of_ne h1 with h' | h'
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr (Or.inl ⟨one_div_pos.mpr h, (div_lt_one h).mpr h'⟩)

private lemma represent_ratio (q : ℚ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ q = (m : ℚ) / ((m + n : ℕ) : ℚ) := by
  have hp := Rat.num_pos.mpr h0
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [← q.num_div_den, div_lt_one hd] at h1
  have hl : q.num < (q.den : ℤ) := by exact_mod_cast h1
  refine ⟨q.num.toNat, q.den - q.num.toNat, by omega, by omega, ?_⟩
  rw [Nat.add_sub_of_le (by omega : q.num.toNat ≤ q.den),
    ← Int.cast_natCast, Int.toNat_of_nonneg hp.le, q.num_div_den]

theorem OMA.solution : type_of% @OMA.S_mo_80784.main := by
  refine ⟨?_, move_ratio, represent_ratio⟩
  intro K _ _ m n hm hn
  have hz : (belyi K m n).eval 0 = 0 := by simp [belyi, zero_pow hm.ne']
  have ho : (belyi K m n).eval 1 = 0 := by simp [belyi, zero_pow hn.ne']
  have hr := ratio_eval K m n hm hn
  have hc := critical K m n hm hn
  refine ⟨hz, ho, hr, hc, ?_⟩
  intro x hx
  rcases hc x hx with rfl | rfl | rfl
  · exact Or.inl hz
  · exact Or.inl ho
  · exact Or.inr hr

