import OMAStatements.S_mo_271623

-- Problem: mo-271623
-- Credit: @apullin

private lemma primeExponentZero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {k l : ℤ} (h : (p : ℚ) ^ k * (q : ℚ) ^ l = 1) : k = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hq0 : padicValRat p q = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr hne), Int.ofNat_zero]
  have hv := congrArg (padicValRat p) h
  rw [padicValRat.mul (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero)), padicValRat.zpow,
    padicValRat.zpow, padicValRat.self hp.one_lt, hq0, padicValRat.one] at hv
  simpa using hv

private lemma primeLogRatio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Irrational (Real.log p / Real.log q) := by
  rintro ⟨r, hr⟩
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [Rat.cast_def, div_eq_div_iff hd hlog.ne'] at hr
  have he : (p : ℚ) ^ (r.den : ℤ) * (q : ℚ) ^ (-r.num) = 1 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by simp)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow,
      Real.log_one]
    push_cast
    linarith
  exact r.den_ne_zero (by exact_mod_cast primeExponentZero hp hq hne he)

private lemma logProductRatio (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (k l : ℤ) : Real.log (a ^ k * b ^ l / c) =
      (k : ℝ) * Real.log a + (l : ℝ) * Real.log b - Real.log c := by
  rw [Real.log_div (by positivity) hc.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow]

private lemma unitSubgroupOrder {p : ℕ} [hp : Fact p.Prime] (H : Subgroup (ZMod p)ˣ) :
    Nat.card H ∣ p - 1 := by
  have hc : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [← hc]
  exact H.card_subgroup_dvd_card

theorem OMA.solution : type_of% @OMA.S_mo_271623.main := by
  refine ⟨?_, fun _ _ hp hq hne => primeLogRatio hp hq hne, logProductRatio, ?_⟩
  · intro p q hp hq hne k l h
    exact ⟨primeExponentZero hp hq hne h,
      primeExponentZero hq hp hne.symm (mul_comm _ _ |>.trans h)⟩
  · intro p hp _ u v
    exact unitSubgroupOrder (Subgroup.closure ({u, v} : Set (ZMod p)ˣ))
