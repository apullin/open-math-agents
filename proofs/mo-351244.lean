import OMAStatements.S_mo_351244

-- Problem: mo-351244
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_351244

open PowerSeries in
private theorem parity_coeffs (f : PowerSeries ℚ) (k : ℕ) :
    coeff (2 * k) (evenPart f) = coeff (2 * k) f ∧
    coeff (2 * k + 1) (evenPart f) = 0 ∧
    coeff (2 * k) (oddPart f) = 0 ∧
    coeff (2 * k + 1) (oddPart f) = coeff (2 * k + 1) f := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [evenPart, oddPart, pow_succ, pow_mul, smul_eq_mul] <;> ring

open MvPolynomial in
private theorem comp_augmentation
    (p q : MvPolynomial (Option ℕ) ℚ →ₐ[ℚ] MvPolynomial (Option ℕ) ℚ)
    (h : ∀ i, p (q (X i)) = 0) (g : MvPolynomial (Option ℕ) ℚ) :
    p (q g) = algebraMap ℚ _ (constantCoeff g) := by
  have he : p.comp q = aeval (fun _ => 0) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, h, aeval_X]
  exact (DFunLike.congr_fun he g).trans (aeval_zero' g)

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_351244.main := by
  refine ⟨fun k hk => bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega), ?_, ?_⟩
  · intro f
    refine ⟨?_, ?_, fun k => (parity_coeffs f k).2.1, fun k => (parity_coeffs f k).1,
      fun k => (parity_coeffs f k).2.2.1, fun k => (parity_coeffs f k).2.2.2⟩
    · apply PowerSeries.ext
      intro n
      rw [map_add]
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [(parity_coeffs f k).1, (parity_coeffs f k).2.2.1, add_zero]
      · rw [(parity_coeffs f k).2.1, (parity_coeffs f k).2.2.2, zero_add]
    · apply PowerSeries.ext
      intro n
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · exact (parity_coeffs (evenPart f) k).1
      · rw [(parity_coeffs (evenPart f) k).2.1, (parity_coeffs f k).2.1]
  · let p : Option ℕ → MvPolynomial (Option ℕ) ℚ
      | none => X none
      | some _ => 0
    let q : Option ℕ → MvPolynomial (Option ℕ) ℚ
      | none => 0
      | some k => X (some k)
    refine ⟨aeval p, aeval q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply MvPolynomial.algHom_ext
      rintro (_ | k) <;> simp [p]
    · apply MvPolynomial.algHom_ext
      rintro (_ | k) <;> simp [q]
    · simp [p]
    · simp [p]
    · simp [q]
    · simp [q]
    · apply comp_augmentation
      rintro (_ | k) <;> simp [p, q]
    · apply comp_augmentation
      rintro (_ | k) <;> simp [p, q]
