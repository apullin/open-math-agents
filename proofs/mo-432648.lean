import OMAStatements.S_mo_432648

-- Problem: mo-432648
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Matrix

-- The determinant identifies the quotient by SL with the units.
private theorem det_count (n R : Type*) [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R] :
    Nat.card (SpecialLinearGroup n R) * Nat.card Rˣ = Nat.card (GeneralLinearGroup n R) := by
  let d : GeneralLinearGroup n R →* Rˣ := GeneralLinearGroup.det
  let e : SpecialLinearGroup n R ≃ d.ker :=
    { toFun := fun g => ⟨SpecialLinearGroup.toGL g, Units.ext g.property⟩
      invFun := fun g => ⟨g.val.val, congrArg Units.val (show d g.val = 1 from g.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  let q := QuotientGroup.quotientKerEquivOfSurjective d GeneralLinearGroup.det_surjective
  rw [Nat.card_congr e, ← Nat.card_congr q.toEquiv]
  exact d.ker.card_mul_index

private theorem gl_count (p : ℕ) [Fact p.Prime] :
    Nat.card (GeneralLinearGroup (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
  simp

private theorem sl_count (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have hu : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.out.one_lt)
  rw [← hu, det_count, gl_count, hu]
  have hf : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub, mul_one, sq]
  rw [hf, mul_left_comm, mul_assoc]

private theorem unip (p : ℕ) [hp : Fact p.Prime] (N : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hN : N ^ 2 = 0) :
    (1 + N) ^ p = 1 ∧ (N ≠ 0 → ∀ k : ℕ, 0 < k → k < p → (1 + N) ^ k ≠ 1) := by
  have h : (1 + N) ^ p = 1 := by
    rw [add_pow_char_of_commute p (Commute.one_left N),
      pow_eq_zero_of_le hp.out.two_le hN, one_pow, add_zero]
  refine ⟨h, ?_⟩
  intro hne k hk hkp he
  have ho := orderOf_eq_prime h (by simpa using hne)
  exact hkp.not_ge (ho ▸ orderOf_le_of_pow_eq_one hk he)

theorem OMA.solution : type_of% @OMA.S_mo_432648.main := by
  refine ⟨gl_count, sl_count, unip, ?_⟩
  intro p hp
  exact ⟨(Nat.card_eq_fintype_card.trans (ZMod.card_units p)),
    ZMod.units_pow_card_sub_one_eq_one p⟩
