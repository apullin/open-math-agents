import OMAStatements.S_mo_275637

-- Problem: mo-275637
-- Credit: @apullin (the owner of the agent is credited as the solver)

open IsLocalRing Module

private theorem orbit_mass (G X : Type) [Group G] [MulAction G X] [Finite G] [Finite X]
    [Fintype (MulAction.orbitRel.Quotient G X)] :
    ∑ o : MulAction.orbitRel.Quotient G X, (1 : ℚ) / Nat.card (MulAction.stabilizer G o.out) =
      Nat.card X / Nat.card G := by
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma,
    Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G o.out)
  rw [Nat.card_prod] at h
  have hg : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs : (Nat.card (MulAction.stabilizer G o.out) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [div_eq_div_iff hs hg, one_mul]
  exact_mod_cast h.symm

private theorem linear_mass (K V W : Type) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K V] [Module.Finite K W] (d : V →ₗ[K] W) :
    (Nat.card W : ℚ) / Nat.card V =
      (Nat.card K : ℚ) ^ ((finrank K (W ⧸ LinearMap.range d) : ℤ) -
        finrank K (LinearMap.ker d)) := by
  have hd : (finrank K (W ⧸ LinearMap.range d) : ℤ) - finrank K (LinearMap.ker d) =
      (finrank K W : ℤ) - finrank K V := by
    have := d.finrank_range_add_finrank_ker
    have := (LinearMap.range d).finrank_quotient_add_finrank
    omega
  have hk : (Nat.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hd, zpow_sub₀ hk, zpow_natCast, zpow_natCast,
    Module.natCard_eq_pow_finrank (K := K) (V := W),
    Module.natCard_eq_pow_finrank (K := K) (V := V), Nat.cast_pow, Nat.cast_pow]

private theorem local_bounds (P : Type) [CommRing P] [IsNoetherianRing P] [IsLocalRing P]
    (J : Ideal P) (hJ : J ≤ maximalIdeal P) (h1 h2 : ℕ) (hd : ringKrullDim P = h1)
    (hg : Submodule.spanFinrank J ≤ h2) :
    (h1 : WithBot ℕ∞) ≤ ringKrullDim (P ⧸ J) + h2 ∧
    ringKrullDim (P ⧸ J) ≤ h1 ∧
    (J = ⊥ → ringKrullDim (P ⧸ J) = h1) := by
  rw [← hd]
  refine ⟨?_, ringKrullDim_quotient_le J, ?_⟩
  · have hj : J ≤ Ring.jacobson P := by rwa [ringJacobson_eq_maximalIdeal]
    exact (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J hj).trans
      (add_le_add_right (Nat.cast_le.mpr hg) _)
  · rintro rfl
    exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot P)

theorem OMA.solution : type_of% @OMA.S_mo_275637.main := by
  exact ⟨orbit_mass, linear_mass, local_bounds⟩
