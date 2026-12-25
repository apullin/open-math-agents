import OMAStatements.S_mo_35771

-- Problem: mo-35771
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial OMA.S_mo_35771

namespace WeightedStack

variable {n : ℕ} (a : Fin (n + 1) → ℕ)

theorem koszul_split :
    koszul a = (1 - X) ^ (n + 1) * ∏ i, ∑ j ∈ Finset.range (a i), (X : ℚ[X]) ^ j := by
  simp only [koszul, ← geom_sum_mul_neg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact mul_comm _ _

theorem coprime_parts (ha : ∀ i, 0 < a i) :
    IsCoprime ((1 - X : ℚ[X]) ^ (n+1)) (∏ i, ∑ j ∈ Finset.range (a i), (X : ℚ[X]) ^ j) := by
  apply IsCoprime.pow_left
  rw [← neg_sub, ← C_1 (R := ℚ)]
  apply IsCoprime.neg_left
  rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp [eval_finsetSum, (ha i).ne']

theorem deg_factor (m : ℕ) : (1 - (X : ℚ[X]) ^ m).natDegree = m := by
  rw [← neg_sub, natDegree_neg, ← C_1 (R := ℚ), natDegree_X_pow_sub_C]

theorem nz_factor {m : ℕ} (hm : 0 < m) : (1 - (X : ℚ[X]) ^ m) ≠ 0 := by
  intro h
  have e := deg_factor m
  rw [h, natDegree_zero] at e
  omega

theorem deg_geom {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ Finset.range m, (X : ℚ[X]) ^ j).natDegree = m - 1 := by
  have h := nz_factor hm
  rw [← geom_sum_mul_neg] at h
  obtain ⟨hs, hx⟩ := mul_ne_zero_iff.mp h
  have e := natDegree_mul hs hx
  rw [geom_sum_mul_neg, deg_factor, show (1 - (X : ℚ[X])).natDegree = 1 by
    simpa using deg_factor 1] at e
  omega

theorem deg_koszul (ha : ∀ i, 0 < a i) :
    (koszul a).natDegree = ∑ i, a i := by
  unfold koszul
  rw [natDegree_prod _ _ (fun i _ => nz_factor (ha i))]
  simp only [deg_factor]

theorem deg_unipotent (n : ℕ) :
    ((1 - X : ℚ[X]) ^ (n + 1)).natDegree = n + 1 := by
  rw [natDegree_pow, show (1 - (X : ℚ[X])).natDegree = 1 by
    simpa using deg_factor 1, mul_one]

theorem deg_twisted (ha : ∀ i, 0 < a i) :
    (∏ i, ∑ j ∈ Finset.range (a i), (X : ℚ[X]) ^ j).natDegree = ∑ i, (a i - 1) := by
  rw [natDegree_prod]
  · exact Finset.sum_congr rfl fun i _ => deg_geom (ha i)
  · intro i _
    have h := nz_factor (ha i)
    rw [← geom_sum_mul_neg] at h
    exact (mul_ne_zero_iff.mp h).1

theorem comparison_crt (I J K : Ideal ℚ[X]) (h : I = J * K) (hc : IsCoprime J K) :
    ∃ φ : ℚ[X] ⧸ I →ₐ[ℚ] ℚ[X] ⧸ J,
      (∀ p, φ (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J p) ∧
      Function.Surjective φ ∧
      ∃ e : ℚ[X] ⧸ I ≃+* (ℚ[X] ⧸ J) × (ℚ[X] ⧸ K), ∀ x, (e x).1 = φ x := by
  subst I
  exact ⟨Ideal.Quotient.factorₐ ℚ Ideal.mul_le_left, fun _ => rfl,
    Ideal.Quotient.factor_surjective Ideal.mul_le_left,
    Ideal.quotientMulEquivQuotientProd J K hc,
    Ideal.quotientMulEquivQuotientProd_fst J K hc⟩

theorem comparison (ha : ∀ i, 0 < a i) :
    ∃ φ : KTheory a →ₐ[ℚ] KCohomology n,
      (∀ p, φ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p) ∧
      Function.Surjective φ ∧
      ∃ e : KTheory a ≃+* KCohomology n × Twisted a, ∀ x, (e x).1 = φ x := by
  apply comparison_crt
  · rw [Ideal.span_singleton_mul_span_singleton, koszul_split]
  · exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (coprime_parts a ha)

theorem injective_iff (ha : ∀ i, 0 < a i)
    (φ : KTheory a →ₐ[ℚ] KCohomology n)
    (hm : ∀ p, φ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p)
    (hs : Function.Surjective φ) :
    Function.Injective φ ↔ ∀ i, a i = 1 := by
  constructor
  · intro hi
    have e := (AlgEquiv.ofBijective φ ⟨hi, hs⟩).toLinearEquiv.finrank_eq
    unfold KTheory KCohomology at e
    rw [finrank_quotient_span_eq_natDegree, finrank_quotient_span_eq_natDegree,
        deg_koszul a ha, deg_unipotent] at e
    have he : ∑ _i : Fin (n + 1), 1 = ∑ i, a i := by simp [e]
    exact fun i => ((Finset.sum_eq_sum_iff_of_le (fun j _ => ha j)).mp he i
      (Finset.mem_univ _)).symm
  · intro hall x y h
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hm, hm, Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq]
    simpa [koszul, hall] using h

theorem scalar_remainder (k u p : ℚ[X]) (hk : k = u * (X - C (-1))) :
    Ideal.Quotient.mk (Ideal.span {k}) (u * p) =
      (eval (-1) p) • Ideal.Quotient.mk (Ideal.span {k}) u := by
  rw [← Ideal.Quotient.mkₐ_eq_mk ℚ, ← map_smul, Polynomial.smul_eq_C_mul,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton, hk, mul_comm (C _),
      ← mul_sub]
  exact mul_dvd_mul_left _ X_sub_C_dvd_sub_C_eval

theorem relation :
    koszul ![1, 2] = (1 - X) ^ 2 * (X - C (-1)) := by
  simp [koszul, Fin.prod_univ_two]
  ring

theorem survives :
    (Ideal.Quotient.mk _ ((1 - X) ^ 2) : KTheory ![1, 2]) ≠ 0 := by
  intro hz
  have hd := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp hz
  have hu : (1 - (X : ℚ[X])) ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (by simpa using nz_factor (show 0 < 1 by decide))
  have he := natDegree_le_of_dvd hd hu
  rw [deg_koszul _ (by intro i; fin_cases i <;> decide), deg_unipotent 1] at he
  simp [Fin.sum_univ_succ] at he

theorem eigen :
    (Ideal.Quotient.mk _ (X * (1 - X) ^ 2) : KTheory ![1, 2]) =
      - Ideal.Quotient.mk _ ((1 - X) ^ 2) := by
  rw [mul_comm]
  simpa using scalar_remainder _ _ X relation

theorem kernel_one_two (φ : KTheory ![1, 2] →ₐ[ℚ] KCohomology 1)
    (hm : ∀ p, φ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p)
    (x : KTheory ![1, 2]) :
    φ x = 0 ↔ ∃ c : ℚ, x = c • (Ideal.Quotient.mk _ ((1 - X) ^ 2) : KTheory ![1, 2]) := by
  constructor
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hm, Ideal.Quotient.eq_zero_iff_dvd]
    rintro ⟨q, rfl⟩
    exact ⟨eval (-1) q, scalar_remainder _ _ q relation⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, hm, (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_refl _), smul_zero]

end WeightedStack

open WeightedStack

theorem OMA.solution : type_of% @OMA.S_mo_35771.main := by
  constructor
  · intro n a ha
    obtain ⟨φ, hm, hs, he⟩ := comparison a ha
    refine ⟨?_, ?_, ?_, φ, hm X, hs, injective_iff a ha φ hm hs, he⟩
    · exact finrank_quotient_span_eq_natDegree.trans (deg_koszul a ha)
    · exact finrank_quotient_span_eq_natDegree.trans (deg_unipotent n)
    · exact finrank_quotient_span_eq_natDegree.trans (deg_twisted a ha)
  · have ha : ∀ i, 0 < (![1, 2] : Fin 2 → ℕ) i := by
      intro i
      fin_cases i <;> decide
    obtain ⟨φ, hm, _, _⟩ := comparison ![1, 2] ha
    refine ⟨φ, hm X, ?_, ?_, survives, kernel_one_two φ hm, eigen⟩
    · refine finrank_quotient_span_eq_natDegree.trans ((deg_koszul _ ha).trans ?_)
      simp [Fin.sum_univ_succ]
    · exact finrank_quotient_span_eq_natDegree.trans (deg_unipotent 1)
