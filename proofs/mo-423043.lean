import OMAStatements.S_mo_423043

-- Problem: mo-423043
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_423043 Polynomial

-- Clearing negative powers reduces the comparison to translation of a polynomial.
theorem borel_polynomial (f : ℤ[X]) :
    toBorel ℤ (toLaurent f) = (taylor 1 f : ℤ[X]) := by
  rw [toBorel, LaurentPolynomial.eval₂_toLaurent, taylor_apply]
  have hv : (lineBundle ℤ).val = 1 + PowerSeries.X := rfl
  rw [hv]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, mul_comp, C_comp, pow_comp, X_comp,
      coe_mul, coe_add, coe_C, coe_X, coe_pow, coe_one, map_one, add_comm]

theorem borel_injective : Function.Injective (toBorel ℤ) := by
  intro a b h
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow (a - b)
  have hz : toBorel ℤ (toLaurent f) = 0 := by rw [hf, map_mul, map_sub, h, sub_self, zero_mul]
  rw [borel_polynomial] at hz
  have h0 : f = 0 := by
    apply taylor_injective 1
    apply Polynomial.coe_injective ℤ
    simpa using hz
  rw [h0, map_zero] at hf
  exact sub_eq_zero.mp ((LaurentPolynomial.isUnit_T (R := ℤ) n).mul_left_eq_zero.mp hf.symm)

theorem borel_not_surjective : ¬ Function.Surjective (toBorel ℤ) := by
  classical
  intro h
  haveI : Countable (LaurentPolynomial ℤ) :=
    (AddMonoidAlgebra.coeff_injective (R := ℤ) (M := ℤ)).countable
  haveI : Countable (PowerSeries ℤ) := h.countable
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (PowerSeries ℤ)
  let f : Set ℕ → PowerSeries ℤ := fun s => PowerSeries.mk fun i => if i ∈ s then 1 else 0
  apply Function.cantor_injective (g ∘ f)
  apply hg.comp
  intro s t hst
  ext i
  have e := congrArg (PowerSeries.coeff i) hst
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [f, hs, ht] at e ⊢

theorem euler_neg_assoc (n : ℤ) : Associated (euler ℂ (-n)) (euler ℂ n) := by
  have h := associated_mul_unit_left (euler ℂ n) (-LaurentPolynomial.T (-n))
    (LaurentPolynomial.isUnit_T (-n)).neg
  convert h using 1
  unfold euler
  rw [sub_mul, mul_neg, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, one_mul]
  ring

theorem borel_euler_nat (n : ℕ) (hn : n ≠ 0) :
    Associated (toBorel ℂ (euler ℂ n)) PowerSeries.X := by
  rw [euler, map_sub, map_one, toBorel, LaurentPolynomial.eval₂_T_n]
  have hv : (lineBundle ℂ).val = 1 + PowerSeries.X := rfl
  rw [hv, ← mul_geom_sum, add_sub_cancel_left]
  apply associated_mul_unit_left
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [hn]

-- A primitive root of order |m| detects whether m divides n.
theorem euler_dvd_index (m n : ℤ) (h : Associated (euler ℂ m) (euler ℂ n)) :
    m.natAbs ∣ n.natAbs := by
  by_cases hm : m = 0
  · subst m
    have he := h.eq_zero_iff.mp (by simp [euler, LaurentPolynomial.T_zero])
    have hh := congrArg (fun p : LaurentPolynomial ℂ => p.coeff n) (sub_eq_zero.mp he)
    by_cases hn : n = 0
    · simp [hn]
    · rw [← LaurentPolynomial.T_zero] at hh
      rw [LaurentPolynomial.T_apply, LaurentPolynomial.T_apply, if_pos rfl, if_neg (Ne.symm hn)] at hh
      exact (one_ne_zero hh).elim
  have h0 := Int.natAbs_ne_zero.mpr hm
  have hz := Complex.isPrimitiveRoot_exp _ h0
  let u := (hz.isUnit h0).unit
  have he := (h.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) u)).eq_zero_iff
  simp only [euler, map_sub, map_one, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    sub_eq_zero, u, IsUnit.unit_spec, hz.zpow_eq_one_iff_dvd] at he
  rw [Int.natAbs_dvd, Int.natAbs_dvd] at he
  exact Int.natAbs_dvd_natAbs.mpr (he.mp (dvd_refl m))

theorem borel_euler (n : ℤ) (hn : n ≠ 0) :
    Associated (toBorel ℂ (euler ℂ n)) PowerSeries.X := by
  have h := borel_euler_nat n.natAbs (Int.natAbs_ne_zero.mpr hn)
  rcases Int.natAbs_eq n with he | he
  · exact he.symm ▸ h
  · have h' := ((euler_neg_assoc (n.natAbs : ℤ)).map (toBorel ℂ)).trans h
    rw [← he] at h'
    exact h'

theorem euler_iff (m n : ℤ) :
    Associated (euler ℂ m) (euler ℂ n) ↔ m = n ∨ m = -n := by
  constructor
  · intro h
    exact Int.natAbs_eq_natAbs_iff.mp
      (Nat.dvd_antisymm (euler_dvd_index m n h) (euler_dvd_index n m h.symm))
  · rintro (rfl | rfl)
    · exact Associated.refl _
    · exact euler_neg_assoc n

-- Krull intersection gives a fixed point criterion for the kernel of completion.
theorem completion_criterion {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    Function.Injective (AdicCompletion.of I R) ↔
      ∀ x : R, (∃ r : I, (r : R) * x = x) → x = 0 := by
  rw [AdicCompletion.of_injective_iff, isHausdorff_iff]
  apply forall_congr'
  intro x
  have h := I.mem_iInf_smul_pow_eq_bot_iff x
  simp only [Submodule.mem_iInf, smul_eq_mul] at h
  simp only [SModEq.zero]
  exact imp_congr h Iff.rfl

-- Each cyclotomic factor takes value zero or p at one.
theorem cyclic_coprime (p k : ℕ) (hp : Nat.Prime p) (f : ℤ[X]) (hf : f.eval 1 = 1) :
    IsRelPrime (X ^ (p ^ k) - 1) f := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← prod_cyclotomic_eq_X_pow_sub_one (pow_pos hp.pos k)]
  apply IsRelPrime.prod_left
  intro d hd
  rw [(cyclotomic.irreducible (Nat.pos_of_mem_divisors hd)).isRelPrime_iff_not_dvd]
  intro h
  have h1 := map_dvd (evalRingHom 1) h
  change (cyclotomic d ℤ).eval 1 ∣ f.eval 1 at h1
  rw [hf] at h1
  have hu := Int.isUnit_iff.mp (isUnit_of_dvd_one h1)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd)
  cases j with
  | zero => simp at hu
  | succ j =>
    rw [eval_one_cyclotomic_prime_pow] at hu
    have := hp.two_le
    omega

theorem cyclic_injective (p k : ℕ) (hp : Nat.Prime p) :
    Function.Injective (AdicCompletion.of (augmentation (p ^ k)) (RepCyclic (p ^ k))) := by
  rw [completion_criterion]
  let F := (X ^ (p ^ k) - 1 : ℤ[X])
  rintro x ⟨⟨r, hr⟩, hx⟩
  change r * x = x at hx
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hr
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective (g := F) a
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective (g := F) x
  let f : ℤ[X] := 1 - (X - 1) * b
  have hm : AdjoinRoot.mk F f = 1 - r := by
    rw [ha]
    simp [f, AdjoinRoot.mk_X, F]
  apply AdjoinRoot.mk_eq_zero.mpr
  apply (cyclic_coprime p k hp f (by simp [f])).dvd_of_dvd_mul_left
  apply (AdjoinRoot.mk_eq_zero (f := F)).mp
  rw [map_mul, hm, sub_mul, one_mul, hx, sub_self]

-- The complementary factor survives in the quotient and is fixed by 1 - Φₙ.
theorem cyclic_not_injective (n : ℕ) (hn : 0 < n)
    (h : ∀ {p : ℕ}, Nat.Prime p → ∀ k : ℕ, p ^ k ≠ n) :
    ¬ Function.Injective (AdicCompletion.of (augmentation n) (RepCyclic n)) := by
  rw [completion_criterion]
  intro hi
  let F := (X ^ n - 1 : ℤ[X])
  let f := cyclotomic n ℤ
  obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
  have hm : AdjoinRoot.mk F (1 - f) ∈ augmentation n := by
    have hd : X - C (1 : ℤ) ∣ 1 - f := by
      apply dvd_iff_isRoot.mpr
      simp [IsRoot, f, eval_one_cyclotomic_not_prime_pow h]
    apply Ideal.mem_span_singleton.mpr
    simpa [AdjoinRoot.mk_X, F] using map_dvd (AdjoinRoot.mk F) hd
  have he : AdjoinRoot.mk F g = 0 := by
    apply hi
    refine ⟨⟨_, hm⟩, ?_⟩
    change AdjoinRoot.mk F (1 - f) * AdjoinRoot.mk F g = _
    rw [map_sub, map_one, sub_mul, one_mul, ← map_mul, show f * g = F from hg.symm,
      AdjoinRoot.mk_self, sub_zero]
  have hd : f * g ∣ g := hg ▸ AdjoinRoot.mk_eq_zero.mp he
  have hg0 : g ≠ 0 := by
    intro hz
    have hh := congrArg (eval 0) hg
    simp [hz, hn.ne'] at hh
  apply (cyclotomic.irreducible hn).not_isUnit
  apply isUnit_of_dvd_one
  exact (mul_dvd_mul_iff_right hg0).mp (by simpa only [one_mul] using hd)

theorem cyclic_iff (n : ℕ) (hn : 0 < n) :
    Function.Injective (AdicCompletion.of (augmentation n) (RepCyclic n)) ↔
      n = 1 ∨ IsPrimePow n := by
  rw [isPrimePow_nat_iff]
  constructor
  · intro hi
    by_contra h
    apply cyclic_not_injective n hn _ hi
    intro p hp k he
    cases k with
    | zero => exact h (.inl (by simpa using he.symm))
    | succ k => exact h (.inr ⟨p, k + 1, hp, by omega, he⟩)
  · rintro (rfl | ⟨p, k, hp, -, rfl⟩)
    · simpa using cyclic_injective 2 0 Nat.prime_two
    · exact cyclic_injective p k hp

theorem OMA.solution : type_of% @OMA.S_mo_423043.main := by
  refine ⟨⟨borel_injective, borel_not_surjective, ?_⟩, ⟨borel_euler, euler_iff⟩, cyclic_iff⟩
  intro f
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, borel_injective ?_⟩
    rw [ha, toBorel, LaurentPolynomial.eval₂_C]
  · rintro ⟨a, rfl⟩
    exact ⟨a, LaurentPolynomial.eval₂_C _ _ _⟩
