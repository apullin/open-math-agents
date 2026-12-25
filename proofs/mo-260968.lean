import OMAStatements.S_mo_260968

-- Problem: mo-260968
-- Credit: @apullin

open OMA.S_mo_260968
open AdicCompletion (evalₐ ext_evalₐ evalₐ_mk mk_surjective liftAlgHom evalₐ_liftAlgHom)
noncomputable section
namespace FormalBundle
universe u

variable {R : Type u} [CommRing R]

section Transport
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (I : Ideal A) (J : Ideal B)

-- Compare the two levels on a single Cauchy representative before lifting.
theorem liftQuotients (e : A ≃ₐ[R] B)
    (q : ∀ n : ℕ, (A ⧸ I ^ n) ≃ₐ[R] (B ⧸ J ^ n))
    (hq : ∀ n a, q n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a)) :
    ∃ f : AdicCompletion I A →ₐ[R] AdicCompletion J B,
      ∀ n x, evalₐ J n (f x) = q n (evalₐ I n x) := by
  let t := fun n => (q n).toAlgHom.comp ((evalₐ I n).restrictScalars R)
  have ht (n : ℕ) (x : AdicCompletion I A) : t n x = q n (evalₐ I n x) := rfl
  have compat : ∀ {m n : ℕ} (h : m ≤ n),
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)).comp (t n) = t m := by
    intro m n h
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := mk_surjective I A x
    rw [AlgHom.comp_apply, ht, ht, evalₐ_mk, evalₐ_mk, hq,
      ← AdicCompletion.Ideal.mk_eq_mk I h a, hq]
    rfl
  exact ⟨liftAlgHom J t compat, fun n x => evalₐ_liftAlgHom J t compat n x⟩

theorem transport (e : A ≃ₐ[R] B)
    (h : ∀ n : ℕ, Ideal.map e.toRingHom (I ^ n) = J ^ n) :
    ∃ F : AdicCompletion I A ≃ₐ[R] AdicCompletion J B,
      ∀ n x a, evalₐ I n x = Ideal.Quotient.mk _ a →
        evalₐ J n (F x) = Ideal.Quotient.mk _ (e a) := by
  let q := fun n => Ideal.quotientEquivAlg (I ^ n) (J ^ n) e (h n).symm
  have hq : ∀ n a, q n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a) :=
    fun n a => Ideal.quotientEquivAlg_mk _ _ _ _
  obtain ⟨f, hf⟩ := liftQuotients I J e q hq
  obtain ⟨g, hg⟩ := liftQuotients J I e.symm (fun n => (q n).symm) (by
    intro n b
    apply (q n).injective
    rw [AlgEquiv.apply_symm_apply, hq, AlgEquiv.apply_symm_apply])
  have fg : f.comp g = AlgHom.id R _ := by
    apply AlgHom.ext
    intro x
    apply ext_evalₐ
    intro n
    rw [AlgHom.comp_apply, hf, hg, AlgEquiv.apply_symm_apply]
    rfl
  have gf : g.comp f = AlgHom.id R _ := by
    apply AlgHom.ext
    intro x
    apply ext_evalₐ
    intro n
    rw [AlgHom.comp_apply, hg, hf, AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨AlgEquiv.ofAlgHom f g fg gf, ?_⟩
  intro n x a ha
  change evalₐ J n (f x) = _
  rw [hf, ha, hq]

end Transport

section Coordinates
open SymmetricAlgebra
variable {M : Type u} [AddCommGroup M] [Module R M] {m : ℕ}

theorem aug_ker : augIdeal R M =
    RingHom.ker (algebraMapInv (R := R) (M := M)).toRingHom := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact algebraMapInv_ι x
  · let Q := SymmetricAlgebra R M ⧸ augIdeal R M
    have he : Ideal.Quotient.mkₐ R (augIdeal R M) =
        (Algebra.ofId R Q).comp algebraMapInv := by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro x
      change Ideal.Quotient.mk _ (ι R M x) = Algebra.ofId R Q (algebraMapInv (ι R M x))
      rw [algebraMapInv_ι, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨x, rfl⟩)
    intro x hx
    change algebraMapInv x = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ R (augIdeal R M) x = 0
    rw [he, AlgHom.comp_apply, hx, map_zero]

theorem map_aug (b : Module.Basis (Fin m) R M) :
    Ideal.map (equivMvPolynomial b).toRingHom (augIdeal R M) = coordIdeal R m := by
  apply le_antisymm
  · let f := (Ideal.Quotient.mkₐ R (coordIdeal R m)).comp (equivMvPolynomial b).toAlgHom
    have hf : f.toLinearMap.comp (ι R M) = 0 := by
      apply b.ext
      intro i
      change Ideal.Quotient.mk (coordIdeal R m) (equivMvPolynomial b (ι R M (b i))) = 0
      rw [equivMvPolynomial_ι_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change equivMvPolynomial b (ι R M x) ∈ coordIdeal R m
    exact Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.congr_fun hf x)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← equivMvPolynomial_ι_apply b i]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨b i, rfl⟩)

end Coordinates

section Grading
open MvPolynomial
variable {σ : Type*} [Finite σ]

-- Degree l is already visible in the polynomial truncation modulo degree l + 1.
def pieces : MvPowerSeries σ R →ₗ[R] (∀ l, homogeneousSubmodule σ R l) :=
  LinearMap.pi fun l =>
    ((homogeneousComponent l).comp (MvPowerSeries.truncTotal (l + 1))).codRestrict
      (homogeneousSubmodule σ R l) fun _ => homogeneousComponent_mem _ _

theorem coeff_pieces (p : MvPowerSeries σ R) (l : ℕ) (d : σ →₀ ℕ) :
    coeff d (pieces p l).1 = if d.degree = l then MvPowerSeries.coeff d p else 0 := by
  change coeff d (homogeneousComponent l (MvPowerSeries.truncTotal (l + 1) p)) = _
  rw [coeff_homogeneousComponent]
  split
  · exact MvPowerSeries.coeff_truncTotal p (by omega)
  · rfl

theorem pieces_bijective : Function.Bijective (pieces (σ := σ) (R := R)) := by
  constructor
  · intro p q h
    ext d
    simpa only [coeff_pieces, if_true] using
      congrArg (fun f : ∀ l, homogeneousSubmodule σ R l => coeff d (f d.degree).1) h
  · intro f
    let p : MvPowerSeries σ R := fun d => coeff d (f d.degree).1
    refine ⟨p, ?_⟩
    funext l
    apply Subtype.ext
    ext d
    rw [coeff_pieces]
    split
    · subst l
      rfl
    · exact (IsHomogeneous.coeff_eq_zero (show (f l).1.IsHomogeneous l from (f l).2)
        (by assumption)).symm

theorem pieces_mul (p q : MvPowerSeries σ R) (l : ℕ) :
    (pieces (p * q) l).1 =
      ∑ i ∈ Finset.range (l + 1), (pieces p i).1 * (pieces q (l - i)).1 := by
  classical
  ext d
  rw [coeff_pieces, MvPowerSeries.coeff_mul, coeff_sum]
  simp_rw [coeff_mul, coeff_pieces]
  -- Fix a monomial split first. Only the index equal to the first degree can survive.
  rw [Finset.sum_comm]
  by_cases h : d.degree = l
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    have he : a.degree + b.degree = l := by
      rw [← map_add, show a + b = d from Finset.HasAntidiagonal.mem_antidiagonal.mp hab, h]
    dsimp only
    rw [Finset.sum_eq_single_of_mem a.degree (Finset.mem_range.mpr (by omega))]
    · simp [show l - a.degree = b.degree by omega]
    · intro i _ hi
      simp [Ne.symm hi]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    have he : a.degree + b.degree ≠ l := by
      rw [← map_add, show a + b = d from Finset.HasAntidiagonal.mem_antidiagonal.mp hab]
      exact h
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    dsimp only
    split_ifs <;> first | omega | simp

end Grading

section Series
open MvPowerSeries
variable {σ : Type*} [Finite σ]

theorem trunc_eval (n : ℕ)
    (x : AdicCompletion (MvPolynomial.idealOfVars σ R) (MvPolynomial σ R)) :
    Ideal.Quotient.mk (MvPolynomial.idealOfVars σ R ^ n)
      (truncTotal n ((toAdicCompletionAlgEquiv σ R).symm x)) =
      evalₐ (MvPolynomial.idealOfVars σ R) n x := by
  rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _)),
    toAdicCompletionAlgEquiv_symm_apply]
  exact (congrArg (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)))
    (mk_truncTotal_toAdicCompletionInv (n := n) (f := x)))

theorem series_of (p : MvPolynomial σ R) :
    (toAdicCompletionAlgEquiv σ R).symm (AdicCompletion.of _ _ p) = p := by
  apply (toAdicCompletionAlgEquiv σ R).injective
  rw [AlgEquiv.apply_symm_apply, toAdicCompletionAlgEquiv_apply, toAdicCompletion_coe]

end Series

end FormalBundle

open FormalBundle SymmetricAlgebra MvPowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_260968.main := by
  intro R _ m M _ _ b
  let e := equivMvPolynomial b
  have h (n : ℕ) : Ideal.map e.toRingHom (augIdeal R M ^ n) = coordIdeal R m ^ n := by
    rw [Ideal.map_pow, map_aug b]
  refine ⟨aug_ker, fun n => ⟨h n, ⟨Ideal.quotientEquivAlg _ _ e (h n).symm⟩,
    fun p => MvPolynomial.mem_pow_idealOfVars_iff n p⟩, ?_⟩
  obtain ⟨F, hF⟩ := transport (augIdeal R M) (MvPolynomial.idealOfVars (Fin m) R) e h
  let ψ := F.trans ((toAdicCompletionAlgEquiv (Fin m) R).symm.restrictScalars R)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro i
    have hι : F (AdicCompletion.of _ _ (ι R M (b i))) =
        AdicCompletion.of _ _ (e (ι R M (b i))) := by
      apply ext_evalₐ
      intro n
      rw [AdicCompletion.evalₐ_of]
      exact hF n _ _ (AdicCompletion.evalₐ_of _ _ _)
    change (toAdicCompletionAlgEquiv (Fin m) R).symm (F _) = _
    rw [hι, series_of, equivMvPolynomial_ι_apply, MvPolynomial.coe_X]
  · intro n x s hs
    apply Ideal.Quotient.eq.mp
    exact (trunc_eval n (F x)).trans (hF n x s hs)
  · refine ⟨ψ.toLinearEquiv.trans (LinearEquiv.ofBijective pieces pieces_bijective), ?_, ?_⟩
    · intro x l d
      exact coeff_pieces (ψ x) l d
    · intro x y l
      change (pieces (ψ (x * y)) l).1 =
        ∑ i ∈ Finset.range (l + 1), (pieces (ψ x) i).1 * (pieces (ψ y) (l - i)).1
      rw [map_mul, pieces_mul]
