import OMAStatements.S_mo_68685

-- Problem: mo-68685
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_68685 MvPolynomial
open scoped DualNumber

namespace Severi

lemma jac_le {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) :
    jacIdeal f ≤ tjurinaIdeal f := by
  rw [tjurinaIdeal, Ideal.span_insert]
  exact le_sup_right

lemma eq_iff_mem {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) :
    tjurinaIdeal f = jacIdeal f ↔ f ∈ jacIdeal f := by
  rw [tjurinaIdeal, Ideal.span_insert, jacIdeal, sup_eq_right, Ideal.span_singleton_le_iff_mem]

lemma dim_compare {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k)
    [Module.Finite k (MvPolynomial (Fin 2) k ⧸ jacIdeal f)] :
    Module.finrank k (MvPolynomial (Fin 2) k ⧸ tjurinaIdeal f) ≤
      Module.finrank k (MvPolynomial (Fin 2) k ⧸ jacIdeal f) ∧
    (Module.finrank k (MvPolynomial (Fin 2) k ⧸ tjurinaIdeal f) =
      Module.finrank k (MvPolynomial (Fin 2) k ⧸ jacIdeal f) ↔ f ∈ jacIdeal f) := by
  let L := (Ideal.Quotient.factorₐ k (jac_le f)).toLinearMap
  have hs : Function.Surjective L := Ideal.Quotient.factor_surjective (jac_le f)
  refine ⟨LinearMap.finrank_le_finrank_of_surjective hs, ?_, ?_⟩
  · intro he
    haveI := Module.Finite.of_surjective L hs
    have hi : Function.Injective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he.symm).mpr hs
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hi
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (show f ∈ tjurinaIdeal f from Ideal.subset_span (by simp))
  · intro hf
    rw [(eq_iff_mem f).mpr hf]

lemma weights {k : Type*} [Field k] {a b d : ℕ} {f : MvPolynomial (Fin 2) k} :
    IsWeightedHomog a b d f ↔ IsWeightedHomogeneous ![a, b] f d := by
  simp only [IsWeightedHomog, IsWeightedHomogeneous, mem_support_iff, Finsupp.weight_eq_sum,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_comm]

lemma cusp_weight : IsWeightedHomog 2 3 6 cusp := by
  apply weights.mpr
  exact ((isWeightedHomogeneous_X ℚ ![2, 3] 1).pow 2).sub
    ((isWeightedHomogeneous_X ℚ ![2, 3] 0).pow 3)

lemma euler {k : Type*} [Field k] [CharZero k] {a b d : ℕ} {f : MvPolynomial (Fin 2) k}
    (h : IsWeightedHomog a b d f) :
    (a : k) • X 0 * pderiv 0 f + (b : k) • X 1 * pderiv 1 f = (d : k) • f := by
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_smul_eq_nsmul, smul_mul_assoc] using (weights.mp h).sum_weight_X_mul_pderiv

lemma weighted_mem {k : Type*} [Field k] [CharZero k] {a b d : ℕ} {f : MvPolynomial (Fin 2) k}
    (h : IsWeightedHomog a b d f) (hd : 0 < d) : f ∈ jacIdeal f := by
  have hm : (d : k) • f ∈ jacIdeal f :=
    Ideal.mem_span_pair.mpr ⟨_, _, euler h⟩
  have hn : (d : k) ≠ 0 := by exact_mod_cast hd.ne'
  simpa [smul_smul, hn] using (jacIdeal f).smul_of_tower_mem (d : k)⁻¹ hm

lemma cusp_dx : pderiv 0 cusp = (-3 : ℚ) • (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  norm_num [cusp, pderiv_pow, Pi.single_apply, ← C_mul', map_ofNat]
lemma cusp_dy : pderiv 1 cusp = (2 : ℚ) • (X 1 : MvPolynomial (Fin 2) ℚ) := by
  norm_num [cusp, pderiv_pow, Pi.single_apply, ← C_mul', map_ofNat]

lemma cusp_rel :
    jacIdeal cusp = Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) ℚ), X 1} := by
  rw [jacIdeal, cusp_dx, cusp_dy, Ideal.span_insert, ← C_mul', ← C_mul',
    Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr (by norm_num : (-3 : ℚ) ≠ 0)).map C),
    Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map C),
    ← Ideal.span_insert]

lemma square_quotient :
    Nonempty ((MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) ℚ), X 1}) ≃ₐ[ℚ] DualNumber ℚ) := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 1}
  let q := Ideal.Quotient.mkₐ ℚ I
  have hx : q (X 0) * q (X 0) = 0 := by
    rw [← map_mul, ← pow_two]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show X 0 ^ 2 ∈ I from Ideal.subset_span (by simp))
  have hy : q (X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (show X 1 ∈ I from Ideal.subset_span (by simp))
  let e := aeval (R := ℚ) ![(ε : DualNumber ℚ), 0]
  have he : ∀ z ∈ I, e z = 0 := by
    intro z hz
    obtain ⟨p, r, rfl⟩ := Ideal.mem_span_pair.mp hz
    simp [e, DualNumber.eps_pow_two]
  let F := Ideal.Quotient.liftₐ I e he
  let G : DualNumber ℚ →ₐ[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ I) :=
    DualNumber.lift ⟨(Algebra.ofId ℚ _, q (X 0)), hx, fun _ => Commute.all _ _⟩
  have hG : G ε = q (X 0) := DualNumber.lift_apply_eps _
  have hF (p) : F (q p) = e p := rfl
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩
  · apply DualNumber.algHom_ext
    rw [AlgHom.comp_apply, hG, hF]
    simp [e]
  · apply Ideal.Quotient.algHom_ext ℚ
    apply MvPolynomial.algHom_ext
    intro i
    change G (F (q (X i))) = q (X i)
    rw [hF]
    fin_cases i <;> simp [e, hG, hy]

lemma dn : Module.finrank ℚ (DualNumber ℚ) = 2 := by
  change Module.finrank ℚ (ℚ × ℚ) = 2
  simp [Module.finrank_prod]

lemma cusp_dim : Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ jacIdeal cusp) = 2 := by
  rw [cusp_rel]
  obtain ⟨e⟩ := square_quotient
  exact e.toLinearEquiv.finrank_eq.trans dn

lemma nonmem : nonQH ∉ jacIdeal nonQH := by
  intro h
  obtain ⟨p, q, he⟩ := Ideal.mem_span_pair.mp h
  have ev := congrArg (eval (fun _ : Fin 2 => (-2/5 : ℚ))) he
  norm_num [nonQH, pderiv_mul, pderiv_pow, Pi.single_apply] at ev

end Severi

open Severi

theorem OMA.solution : type_of% @OMA.S_mo_68685.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ f
    refine ⟨jac_le f, eq_iff_mem f, Ideal.Quotient.factor_surjective, ?_⟩
    intro h
    exact dim_compare f
  · intro k _ _ a b d f h
    refine ⟨euler h, fun hd => ?_⟩
    have hm := weighted_mem h hd
    exact ⟨hm, (eq_iff_mem f).mpr hm⟩
  · have he := (eq_iff_mem cusp).mpr (weighted_mem cusp_weight (by decide))
    exact ⟨cusp_weight, he, by rw [he]; exact cusp_dim, cusp_dim⟩
  · exact ⟨nonmem, lt_of_le_of_ne (jac_le nonQH)
      (fun he => nonmem ((eq_iff_mem nonQH).mp he.symm))⟩
