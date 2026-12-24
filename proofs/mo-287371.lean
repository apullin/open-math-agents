import OMAStatements.S_mo_287371

-- Problem: mo-287371
-- Credit: @apullin
-- Source context: https://mathoverflow.net/q/287371 (Newton-Girard power-sum identities and prime divisibility of (r - 1)! comparing Chern classes and the Chern character)

theorem OMA.solution : type_of% @OMA.S_mo_287371.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r ℓ hr hℓ
    rw [hℓ.dvd_factorial]
    omega
  · intro r ℓ hr hℓ
    haveI : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
    constructor
    · intro hrℓ
      have hndvd : ¬ ℓ ∣ (r - 1).factorial := by
        rw [hℓ.dvd_factorial]
        omega
      refine ⟨isUnit_iff_ne_zero.mpr ?_, padicValNat.eq_zero_of_not_dvd hndvd⟩
      rwa [ne_eq, ZMod.natCast_eq_zero_iff]
    · intro hℓr
      rw [ZMod.natCast_eq_zero_iff, hℓ.dvd_factorial]
      omega
  · intro t₁ t₂ t₃ t₄ e₁ e₂ e₃ e₄ p₂ p₃ p₄
    have hp₂ : p₂ = e₁ ^ 2 - 2 * e₂ := by dsimp [e₁, e₂, p₂]; ring
    have hp₃ : p₃ = e₁ ^ 3 - 3 * e₁ * e₂ + 3 * e₃ := by dsimp [e₁, e₂, e₃, p₃]; ring
    have hp₄ : p₄ = e₁ ^ 4 - 4 * e₁ ^ 2 * e₂ + 4 * e₁ * e₃ + 2 * e₂ ^ 2 - 4 * e₄ := by
      dsimp [e₁, e₂, e₃, e₄, p₄]; ring
    refine ⟨hp₂, hp₃, hp₄, ?_, ?_, ?_⟩
    · intro h1; rw [hp₂, h1]; ring
    · intro h1 h2; rw [hp₃, h1, h2]; ring
    · intro h1 h2 h3; rw [hp₄, h1, h2, h3]; ring
  · intro r cr chr hr hchr
    have hne : ((r - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : ((r - 1).factorial : ℚ) * chr = (-1 : ℚ) ^ (r - 1) * cr := by
      rw [hchr, mul_div_cancel₀ _ hne]
    refine ⟨h1, ?_⟩
    have hrf : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
    rw [hrf, mul_assoc, h1]
    ring
