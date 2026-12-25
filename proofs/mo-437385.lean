import OMAStatements.S_mo_437385

-- Problem: mo-437385
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem duality (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ω : V →ₗ[K] (V →ₗ[K] K)) (L : Submodule K V)
    (hi : Function.Injective ω) (hL : ∀ v : V, (∀ w : L, ω v w.1 = 0) ↔ v ∈ L) :
    let ψ : V →ₗ[K] Module.Dual K L := L.subtype.dualMap.comp ω
    LinearMap.ker ψ = L ∧ Function.Surjective ψ ∧
      Module.finrank K V = 2 * Module.finrank K L := by
  intro ψ
  have hk : LinearMap.ker ψ = L := by
    ext v
    rw [LinearMap.mem_ker, ← hL v]
    exact ⟨fun h w => DFunLike.congr_fun h w, fun h => LinearMap.ext h⟩
  have hs : Function.Surjective ω :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi
  have hψ : Function.Surjective ψ :=
    (LinearMap.dualMap_surjective_of_injective L.subtype_injective).comp hs
  refine ⟨hk, hψ, ?_⟩
  have hd := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hψ, finrank_top, Subspace.dual_finrank_eq, hk] at hd
  rw [two_mul]
  exact hd.symm

private theorem extendPowers (R : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (p q a b : R) (m n : ℕ)
    (hp : Prime p) (hq : Prime q) (hne : ¬ Associated p q)
    (h : a * q ^ n = b * p ^ m) : ∃ r : R, a = p ^ m * r ∧ b = q ^ n * r := by
  have hrel : IsRelPrime p q :=
    hp.irreducible.isRelPrime_iff_not_dvd.mpr fun hd => hne (hp.associated_of_dvd hq hd)
  have hd : p ^ m ∣ a * q ^ n := h.symm ▸ dvd_mul_left _ _
  obtain ⟨r, hr⟩ := hrel.pow.dvd_of_dvd_mul_right hd
  refine ⟨r, hr, mul_right_cancel₀ (pow_ne_zero m hp.ne_zero) ?_⟩
  rw [← h, hr]
  ac_rfl

private theorem separateVariables (K : Type) [Field K] :
    ¬ Associated (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) (MvPolynomial.X 1) := by
  intro h
  exact zero_ne_one (MvPolynomial.X_dvd_X.mp h.dvd)

theorem OMA.solution : type_of% @OMA.S_mo_437385.main := by
  refine ⟨@duality, @extendPowers, ?_⟩
  intro K _ a b m n h
  exact extendPowers _ _ _ a b m n MvPolynomial.X_prime MvPolynomial.X_prime
    (separateVariables K) h
