import OMAReductions.R_mo_408125_R1

-- Step mo-408125.R1.H1: hypothesis H1 of reduction mo-408125.R1
-- Credit: @apullin

open OMA.S_mo_408125

theorem OMA.solution : OMA.R_mo_408125_R1.H1 := by
  intro n t hn ht
  have hm : 1 < (3 : ℕ) ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn) (by decide)
  have : NeZero ((3 : ℕ) ^ n) := ⟨(zero_lt_one.trans hm).ne'⟩
  have hc : Nat.Coprime 2 (3 ^ n) := (show Nat.Coprime 2 3 by decide).pow_right n
  have hinv : (2 : ZMod (3 ^ n)) * 2⁻¹ = 1 := by
    simpa only [Nat.cast_two] using ZMod.coe_mul_inv_eq_one 2 hc
  have hcast : ((2 ^ t * invPow2 n t : ℕ) : ZMod (3 ^ n)) = (1 : ℕ) := by
    rw [invPow2, Nat.cast_mul, Nat.cast_pow, Nat.cast_two, ZMod.natCast_zmod_val,
      ← mul_pow, hinv, one_pow, Nat.cast_one]
  have hmod : (2 ^ t * invPow2 n t) % 3 ^ n = 1 := by
    simpa only [Nat.mod_eq_of_lt hm] using (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  have hpow : 1 < (2 : ℕ) ^ t := Nat.one_lt_pow (Nat.ne_of_gt ht) (by decide)
  have hne : 2 ^ t * invPow2 n t ≠ 1 :=
    fun h => hpow.ne' (Nat.eq_one_of_mul_eq_one_right h)
  by_contra! hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hne ((Nat.mod_eq_of_lt hlt).symm.trans hmod)
  · simp [heq] at hmod
