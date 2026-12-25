import OMAStatements.S_mo_474204

-- Problem: mo-474204
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_474204
open scoped TensorProduct

namespace SolidDuality

noncomputable section

theorem intJacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hi
  by_cases h : I = ⊥
  · subst I
    apply eq_bot_iff.mpr
    intro x hx
    have hu := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    change x = 0
    omega
  · haveI := hi.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem noRat (K : Type) [Field K] [CharZero K] (A : Subalgebra ℤ K)
    (hA : A.FG) (h : ∀ q : ℚ, algebraMap ℚ K q ∈ A) : False := by
  haveI := intJacobson
  haveI := A.fg_iff_finiteType.mp hA
  let f := (IsScalarTower.toAlgHom ℤ ℚ K).codRestrict A h
  haveI := finite_of_algHom_finiteType_of_isJacobsonRing f
  exact Int.not_isField (isField_of_isIntegral_of_isField
    (FaithfulSMul.algebraMap_injective ℤ ℚ) (Field.toIsField ℚ))

theorem finite_of_basis {S ι : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] [Finite ι] (b : Module.Basis ι ℤ (LocallyConstant S ℤ)) :
    Finite S := by
  have hinj : Function.Injective (LocallyConstant.unflip b) := by
    intro x y hxy
    have he : (LocallyConstant.evalₗ ℤ x : LocallyConstant S ℤ →ₗ[ℤ] ℤ) =
        LocallyConstant.evalₗ ℤ y := b.ext (fun i => congrFun hxy i)
    by_contra hne
    obtain ⟨U, hu, hx, hy⟩ := exists_isClopen_of_totally_separated hne
    have hh : LocallyConstant.charFn ℤ hu x = LocallyConstant.charFn ℤ hu y :=
      LinearMap.congr_fun he (LocallyConstant.charFn ℤ hu)
    rw [(LocallyConstant.charFn_eq_one ℤ x hu).mpr hx,
      (LocallyConstant.charFn_eq_zero ℤ y hu).mpr hy] at hh
    exact one_ne_zero hh
  exact (Set.finite_range_iff hinj).mp (LocallyConstant.unflip b).range_finite

theorem solid_finite (K S : Type) [Field K] [TopologicalSpace S] [Finite S] :
    solidMeasures K S = Set.univ := by
  haveI : Module.Finite ℤ (LocallyConstant S ℤ) :=
    Module.Finite.of_injective (LocallyConstant.coeFnₗ ℤ) LocallyConstant.coe_injective
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := LocallyConstant S ℤ)
  apply Set.eq_univ_of_forall
  intro μ
  let A := Algebra.adjoin ℤ (Set.range (μ ∘ v))
  refine ⟨A, A.fg_iff_finiteType.mpr (.adjoin_of_finite (Set.finite_range _)), ?_⟩
  have hle : Submodule.span ℤ (Set.range v) ≤ A.toSubmodule.comap μ.toIntLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin (s := Set.range (μ ∘ v)) ⟨i, rfl⟩
  rw [hv] at hle
  exact fun f => hle (Submodule.mem_top)

theorem solid_iff (K S : Type) [Field K] [CharZero K] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S] :
    solidMeasures K S = Set.univ ↔ Finite S := by
  refine ⟨fun h => ?_, fun _ => solid_finite K S⟩
  by_contra hn
  haveI : Module.Free ℤ (LocallyConstant S ℤ) :=
    LocallyConstant.freeOfProfinite (Profinite.of S)
  let ι := Module.Free.ChooseBasisIndex ℤ (LocallyConstant S ℤ)
  let b := Module.Free.chooseBasis ℤ (LocallyConstant S ℤ)
  haveI : Infinite ι := ⟨fun hf => hn (finite_of_basis b)⟩
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ℚ
  let e : ℚ → ι := (Infinite.natEmbedding ι) ∘ g
  have he : Function.Injective e := (Infinite.natEmbedding ι).injective.comp hg
  let v : ι → K := fun i => algebraMap ℚ K (Function.invFun e i)
  let μ := b.constr ℤ v
  have hm : μ.toAddMonoidHom ∈ solidMeasures K S := h.symm ▸ Set.mem_univ _
  obtain ⟨A, hA, ha⟩ := hm
  apply noRat K A hA
  intro q
  have hv := ha (b (e q))
  change b.constr ℤ v (b (e q)) ∈ A at hv
  simpa only [Module.Basis.constr_basis, v, Function.leftInverse_invFun he q] using hv

theorem descend (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] :
    ∃ (R₀ : Subalgebra ℤ R) (A₀ : Type) (_ : CommRing A₀) (_ : Algebra R₀ A₀),
      R₀.FG ∧ Algebra.FinitePresentation R₀ A₀ ∧ Nonempty (A ≃ₐ[R] R ⊗[R₀] A₀) := by
  let P := Algebra.Presentation.ofFinitePresentation R A
  have h : P.core.FG := P.core.fg_iff_finiteType.mpr (inferInstanceAs (Algebra.FiniteType ℤ P.Core))
  exact ⟨P.core, P.ModelOfHasCoeffs P.Core, inferInstance,
    inferInstanceAs (Algebra P.Core (P.ModelOfHasCoeffs P.Core)), h,
    inferInstanceAs (Algebra.FinitePresentation P.Core (P.ModelOfHasCoeffs P.Core)),
    ⟨(P.tensorModelOfHasCoeffsEquiv P.Core).symm⟩⟩

open HahnSeries
variable {R : Type} [CommRing R]

theorem const_map (a : R) :
    algebraMap R (LaurentSeries R) a = single (0 : ℤ) a := by
  simp [RingHom.algebraMap_toAlgebra, C_apply]

theorem mono (n : ℕ) (a : R) :
    polyToLaurent R (Polynomial.monomial n a) = single (-(n : ℤ)) a := by
  rw [polyToLaurent, Polynomial.aeval_monomial, single_pow]
  rw [const_map, single_mul_single]
  simp [nsmul_eq_mul]

theorem scalar_single (j : ℤ) (a : R) :
    a • (single j (1 : R) : LaurentSeries R) = single j a := by
  ext i
  simp [coeff_smul, coeff_single, mul_ite]

theorem poly_coeff (P : Polynomial R) (n : ℕ) :
    (polyToLaurent R P).coeff (-(n : ℤ)) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial k a => simp [mono, coeff_single, Polynomial.coeff_monomial, eq_comm]

theorem poly_pos (P : Polynomial R) (j : ℤ) (hj : 0 < j) :
    (polyToLaurent R P).coeff j = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, add_zero]
  | monomial k a => rw [mono, coeff_single, if_neg (by omega)]

def pairing (P : Polynomial R) : LaurentSeries R →ₗ[R] R where
  toFun f := residue (polyToLaurent R P * f)
  map_add' f g := by rw [mul_add, residue, residue, residue, coeff_add]
  map_smul' a f := by
    rw [← single_zero_mul_eq_smul, mul_left_comm, residue, coeff_single_mul, sub_zero]
    rfl

theorem cont (P : Polynomial R) : IsContinuousFunctional (pairing P) := by
  constructor
  · intro Q
    change (polyToLaurent R P * polyToLaurent R Q).coeff 1 = 0
    rw [← map_mul]
    exact poly_pos _ _ one_pos
  · change ∃ N : ℤ, ∀ f : LaurentSeries R, (∀ n < N, f.coeff n = 0) →
      (polyToLaurent R P * f).coeff 1 = 0
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨m, hm⟩ := hp
      obtain ⟨n, hn⟩ := hq
      refine ⟨max m n, fun f hf => ?_⟩
      rw [map_add, add_mul, coeff_add, hm f (fun j hj => hf j (lt_max_of_lt_left hj)),
        hn f (fun j hj => hf j (lt_max_of_lt_right hj)), add_zero]
    | monomial k a =>
      refine ⟨k + 2, fun f hf => ?_⟩
      rw [mono, coeff_single_mul, hf _ (by omega), mul_zero]

theorem test (P : Polynomial R) (n : ℕ) :
    pairing P (single (1 + (n : ℤ)) 1) = P.coeff n := by
  change (polyToLaurent R P * single (1 + (n : ℤ)) 1).coeff 1 = _
  rw [coeff_mul_single, mul_one, show (1 : ℤ) - (1 + n) = -(n : ℤ) by omega, poly_coeff]

theorem truncate (φ : LaurentSeries R →ₗ[R] R) (N : ℤ)
    (h : ∀ f : LaurentSeries R, (∀ n < N, f.coeff n = 0) → φ f = 0)
    (f : LaurentSeries R) :
    φ f = ∑ j ∈ Finset.Ico f.order N, φ (single j (f.coeff j)) := by
  rw [← map_sum, ← sub_eq_zero, ← map_sub]
  apply h
  intro n hn
  rw [coeff_sub, coeff_sum, Finset.sum_eq_single n]
  · rw [coeff_single_same, sub_self]
  · intro j _ hj
    rw [coeff_single, if_neg (Ne.symm hj)]
  · intro hnot
    rw [coeff_single_same, coeff_eq_zero_of_lt_order]
    simp only [Finset.mem_Ico] at hnot
    omega

theorem reconstruct (φ : LaurentSeries R →ₗ[R] R) (N : ℤ)
    (h : ∀ f : LaurentSeries R, (∀ n < N, f.coeff n = 0) → φ f = 0) :
    ∃ P : Polynomial R, ∀ i : ℕ, P.coeff i = φ (single (1 + (i : ℤ)) 1) := by
  let a : ℕ → R := fun i => φ (single (1 + (i : ℤ)) 1)
  refine ⟨∑ i ∈ Finset.range N.toNat, Polynomial.monomial i (a i), fun i => ?_⟩
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · symm
    apply h
    intro n hn
    rw [coeff_single, if_neg (by omega)]

theorem functional_ext {φ ψ : LaurentSeries R →ₗ[R] R}
    (hφ : IsContinuousFunctional φ) (hψ : IsContinuousFunctional ψ)
    (he : ∀ n : ℕ, φ (single (1 + (n : ℤ)) 1) = ψ (single (1 + (n : ℤ)) 1))
    (f : LaurentSeries R) : φ f = ψ f := by
  obtain ⟨hp, m, hm⟩ := hφ
  obtain ⟨hq, n, hn⟩ := hψ
  rw [truncate φ (max m n) (fun g hg => hm g fun i hi => hg i (lt_max_of_lt_left hi)),
    truncate ψ (max m n) (fun g hg => hn g fun i hi => hg i (lt_max_of_lt_right hi))]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ 0
  · have ej : j = -(((-j).toNat : ℕ) : ℤ) := by omega
    generalize f.coeff j = a
    rw [ej, ← mono, hp, hq]
  · have ej : j = 1 + (((j - 1).toNat : ℕ) : ℤ) := by omega
    rw [← scalar_single, map_smul, map_smul, ej, he]

theorem dual (R : Type) [CommRing R] :
    (∀ P : Polynomial R, ∃ φ : LaurentSeries R →ₗ[R] R, IsContinuousFunctional φ ∧
      ∀ f, φ f = residue (polyToLaurent R P * f)) ∧
    ∀ φ : LaurentSeries R →ₗ[R] R, IsContinuousFunctional φ →
      ∃! P : Polynomial R, ∀ f, φ f = residue (polyToLaurent R P * f) := by
  refine ⟨fun P => ⟨pairing P, cont P, fun _ => rfl⟩, ?_⟩
  intro φ hφ
  obtain ⟨N, hN⟩ := hφ.2
  obtain ⟨P, hP⟩ := reconstruct φ N hN
  refine ⟨P, functional_ext hφ (cont P) (fun n => (hP n).symm.trans (test P n).symm), ?_⟩
  intro Q hQ
  ext n
  rw [test Q n |>.symm, hP]
  exact (hQ _).symm

end
end SolidDuality

theorem OMA.solution : type_of% @OMA.S_mo_474204.main := by
  refine ⟨?_, SolidDuality.solid_iff, ?_, ?_, SolidDuality.dual⟩
  · intro R S _ _ _
    exact Set.eq_univ_of_forall fun μ =>
      ⟨⊤, Algebra.FiniteType.out, fun _ => Algebra.mem_top⟩
  · intro R A _ _ _ h
    exact SolidDuality.descend R A
  · intro R A _ _ _ h
    exact Algebra.Smooth.exists_subalgebra_fg ℤ R A
