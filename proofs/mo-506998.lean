import OMAStatements.S_mo_506998

-- Problem: mo-506998
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial OMA.S_mo_506998

namespace Tower506998

theorem constants (f : ℤ[X]) : derivative f = 0 ↔ ∃ c, f = C c := by
  constructor
  · intro h
    exact ⟨_, eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)⟩
  · rintro ⟨c, rfl⟩
    exact derivative_C

theorem boundaries (a : ℤ) (n : ℕ) :
    (∃ f : ℤ[X], derivative f = C a * X ^ n) ↔ ((n + 1 : ℕ) : ℤ) ∣ a := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.coeff (n+1), ?_⟩
    have h := coeff_derivative f n
    rw [hf, C_mul_X_pow_eq_monomial, coeff_monomial_same] at h
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h
  · rintro ⟨b, rfl⟩
    exact ⟨C b * X ^ (n + 1), by rw [derivative_C_mul_X_pow, mul_comm b, Nat.add_sub_cancel]⟩

theorem cokernel (n : ℕ) :
    Nonempty ((ℤ ⧸ (AddSubgroup.comap (monomial n : ℤ →ₗ[ℤ] ℤ[X]).toAddMonoidHom
      (derivative : ℤ[X] →ₗ[ℤ] ℤ[X]).toAddMonoidHom.range)) ≃+ ZMod (n + 1)) := by
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq ?_).trans
    (Int.quotientZMultiplesNatEquivZMod (n + 1))⟩
  ext a
  rw [Int.mem_zmultiples_iff, ← boundaries, C_mul_X_pow_eq_monomial]
  rfl

abbrev P := MvPolynomial ℕ (ZMod 2)

theorem sq_add (n : ℕ) (p q : P) : Sq n (p + q) = Sq n p + Sq n q := by
  simp [Sq]

theorem sq_zero (n : ℕ) : Sq n 0 = 0 := by simp [Sq]

theorem total_C (a : ZMod 2) : total (MvPolynomial.C a) = C (MvPolynomial.C a) := by
  rw [total, MvPolynomial.aeval_C]
  rfl

theorem sq_C (a : ZMod 2) (n : ℕ) : Sq (n + 1) (MvPolynomial.C a) = 0 := by
  simp [Sq, total_C]

theorem sq_mul (n : ℕ) (p : P) (i : ℕ) :
    Sq (n + 1) (p * MvPolynomial.X i) =
      Sq (n+1) p * MvPolynomial.X i + Sq n p * MvPolynomial.X i ^ 2 := by
  simp only [Sq, total, map_mul, MvPolynomial.aeval_X, mul_add, ← mul_assoc,
    coeff_add, coeff_mul_C, coeff_mul_X]

theorem sq_id (p : P) : Sq 0 p = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Sq, total_C]
  | add p q hp hq => rw [sq_add, hp, hq]
  | mul_X p i hp =>
    unfold Sq total at *
    rw [map_mul, MvPolynomial.aeval_X, mul_add, ← mul_assoc, coeff_add,
      coeff_mul_X_zero, add_zero, coeff_mul_C, hp]

-- Expanding a final variable twice also handles the squared variable
-- in the second summand of sq_mul. The repeated terms cancel over F₂.
theorem relations (p : P) :
    Sq 1 (Sq 1 p) = 0 ∧ Sq 1 (Sq 2 p) = Sq 3 p ∧
      Sq 2 (Sq 2 p) = Sq 3 (Sq 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [sq_C, sq_zero, and_self]
  | add p q hp hq =>
    simp only [sq_add, hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2, add_zero, and_self]
  | mul_X p i hp =>
    simp only [sq_mul, sq_add, sq_id, ← mul_assoc, pow_two, hp.1, hp.2.1, hp.2.2,
      zero_mul, zero_add, add_zero]
    grind

theorem sq_X_one (i : ℕ) : Sq 1 (MvPolynomial.X i) = MvPolynomial.X i ^ 2 := by
  simp only [Sq, total, MvPolynomial.aeval_X, coeff_add, coeff_mul_X, coeff_C_zero,
    coeff_C_succ, zero_add]

theorem sq_X_high (i n : ℕ) : Sq (n + 2) (MvPolynomial.X i) = 0 := by
  simp only [Sq, total, MvPolynomial.aeval_X, coeff_add, coeff_mul_X, coeff_C_zero,
    coeff_C_succ, zero_add]

theorem y_formula :
    y = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [y, sq_mul, sq_X_one, sq_id]

theorem y_sq_two :
    Sq 2 y = MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 := by
  simp only [y_formula, sq_add, pow_two, ← mul_assoc, sq_mul, sq_id, sq_X_high]
  grind [sq_X_one]

theorem y_sq_three : Sq 3 y = y ^ 2 := by
  simp only [y_formula, sq_add, pow_two, ← mul_assoc, sq_mul, sq_id, sq_X_high]
  grind [sq_X_one]

theorem y_nonzero : Sq 2 y ≠ 0 := by
  rw [y_sq_two]
  intro h
  -- Keep one variable indeterminate to distinguish the two monomials.
  let ev := MvPolynomial.aeval (R := ZMod 2)
    (fun i : ℕ => if i = 0 then (X : (ZMod 2)[X]) else 1)
  have e := congrArg ev h
  simp [ev] at e
  have h4 := congrArg (fun p : (ZMod 2)[X] => p.coeff 4) e
  simp [coeff_X_pow, coeff_X] at h4

section Fibres

variable {A F E B D : Type} [AddCommGroup A] [AddAction A F]
  [AddCommGroup B] [AddCommGroup D] {p : F → E} {k : E → B}
  {l : F → D} {t : A →+ D}

theorem fibre_coset (hp : Stage (A := A) p k)
    (hl : ∀ a f, l (a +ᵥ f) = t a + l f) (f : F) :
    {b | ∃ g, p g = p f ∧ l g = b} = {b | b - l f ∈ t.range} := by
  ext b
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, rfl⟩ := (hp.2 f g).mp hg.symm
    exact ⟨a, by rw [hl, add_sub_cancel_right]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a +ᵥ f, ((hp.2 f _).mpr ⟨a, rfl⟩).symm,
      (hl a f).trans (eq_sub_iff_add_eq.mp ha)⟩

theorem fibre_zero (hp : Stage (A := A) p k)
    (hl : ∀ a f, l (a +ᵥ f) = t a + l f) (f : F) :
    (∃ g, p g = p f ∧ l g = 0) ↔ l f ∈ t.range := by
  change 0 ∈ {b | ∃ g, p g = p f ∧ l g = b} ↔ _
  rw [fibre_coset hp hl]
  simp only [Set.mem_setOf_eq, zero_sub, AddSubgroup.neg_mem_iff]

end Fibres

end Tower506998

open Tower506998

theorem OMA.solution : type_of% @OMA.S_mo_506998.main := by
  refine ⟨⟨constants, boundaries, cokernel⟩, ⟨fun p => ⟨sq_id p, relations p⟩, ?_⟩,
    ⟨y_formula, (relations _).1, y_sq_two, y_nonzero, y_sq_three⟩, ?_⟩
  · intro p h
    rw [(relations p).2.2, h, sq_zero]
  intro A4 A5 F3 F4 F5 B5 B6 B7 _ _ _ _ _ _ _
    p4 p5 k4 k5 k6 theta psi h4 h5 ht hs
  refine ⟨?_, fibre_coset h5 hs, ?_⟩
  · intro f
    refine ⟨fibre_coset h4 ht f, ?_⟩
    rw [← fibre_zero h4 ht]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨p5 g, hg, (h5.1 _).mp ⟨g, rfl⟩⟩
    · rintro ⟨f', hf', hk⟩
      obtain ⟨g, rfl⟩ := (h5.1 _).mpr hk
      exact ⟨g, hf'⟩
  · intro g
    have hz (u : F5) : k5 (p5 u) = 0 := (h5.1 _).mp ⟨u, rfl⟩
    constructor
    · rintro ⟨u, hu, hk⟩
      obtain ⟨a, ha⟩ := (h4.2 _ _).mp hu.symm
      refine ⟨a, ?_, u, ha.symm, (fibre_zero h5 hs u).mp ⟨u, rfl, hk⟩⟩
      have he := ht a (p5 g)
      rw [ha, hz, hz, add_zero] at he
      exact he.symm
    · rintro ⟨a, _, u, hu, hk⟩
      obtain ⟨v, hv, hzero⟩ := (fibre_zero h5 hs u).mpr hk
      refine ⟨v, ?_, hzero⟩
      rw [hv]
      exact ((h4.2 _ _).mpr ⟨a, hu.symm⟩).symm

