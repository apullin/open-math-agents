import OMAStatements.S_mo_46256

-- Problem: mo-46256
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_46256

private theorem mont_dvd {R N N' : ℤ} (hinv : N * N' ≡ -1 [ZMOD R]) (T : ℤ) :
    R ∣ T + montQ R N' T * N := by
  apply Int.modEq_zero_iff_dvd.mp
  calc
    T + montQ R N' T * N ≡ T + T * N' * N [ZMOD R] :=
      ((Int.mod_modEq (T * N') R).mul_right N).add_left T
    _ = T + T * (N * N') := by ring
    _ ≡ T + T * (-1) [ZMOD R] := (hinv.mul_left T).add_left T
    _ = 0 := by ring

private theorem mont_exact {R N N' : ℤ} (hinv : N * N' ≡ -1 [ZMOD R]) (T : ℤ) :
    R * montRedc R N N' T = T + montQ R N' T * N :=
  Int.mul_ediv_cancel' (mont_dvd hinv T)

private theorem mont_at_modulus {R N N' : ℤ} (hR : 1 < R) (hinv : N * N' ≡ -1 [ZMOD R]) :
    montRedc R N N' N = N := by
  have hq : montQ R N' N = R - 1 := by
    have h : N * N' ≡ R + (-1) [ZMOD R] := hinv.trans Int.add_modEq_left.symm
    exact h.eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
  unfold montRedc
  rw [hq, show N + (R - 1) * N = R * N by ring, Int.mul_ediv_cancel_left _ (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_46256.main := by
  intro R N N' hR hN hinv
  have hr : 0 < R := by omega
  have hn : 0 < N := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    refine ⟨mont_dvd hinv T, ?_⟩
    rw [mont_exact hinv]
    exact Int.add_mul_modulus_modEq_iff.mpr Int.ModEq.rfl
  · intro T hT hlt
    have hq : 0 ≤ montQ R N' T := Int.emod_nonneg _ hr.ne'
    have hq' : montQ R N' T < R := Int.emod_lt_of_pos _ hr
    unfold montRedc
    refine ⟨Int.ediv_nonneg (add_nonneg hT (mul_nonneg hq hn.le)) hr.le, ?_⟩
    apply (Int.ediv_lt_iff_lt_mul hr).mpr
    calc
      _ < R * N + R * N := add_lt_add hlt (mul_lt_mul_of_pos_right hq' hn)
      _ = 2 * N * R := by ring
  · have hbound : N < R * N := by simpa using mul_lt_mul_of_pos_right hR hn
    refine ⟨0, N, le_rfl, mul_pos hr hn, hn.le, hbound, hn.ne, ?_⟩
    rw [mont_at_modulus hR hinv]
    simp [montRedc, montQ]
  · intro A B ha ha' hb hb' hred hq
    have h : montRedc R N N' A ≡ montRedc R N N' B [ZMOD N] := hred
    have he := h.mul_left' (c := R)
    rw [mont_exact hinv, mont_exact hinv, hq] at he
    have hab := (Int.ModEq.add_right_cancel' _ he).eq
    rwa [Int.emod_eq_of_lt ha ha', Int.emod_eq_of_lt hb hb'] at hab
