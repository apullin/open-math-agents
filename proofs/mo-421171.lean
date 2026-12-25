import OMAStatements.S_mo_421171

-- Problem: mo-421171
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_421171

section

variable {B M N P : Type} [CommRing B] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module B M] [Module B N] {g : M →+ N →+ P} {a b : B}

private lemma balanced_add (ha : Balanced g a) (hb : Balanced g b) : Balanced g (a + b) := by
  intro m n
  rw [add_smul, map_add, AddMonoidHom.add_apply, ha, hb, add_smul, map_add]

private lemma balanced_mul (ha : Balanced g a) (hb : Balanced g b) : Balanced g (a * b) := by
  intro m n
  rw [mul_smul, ha, hb, ← mul_smul, mul_comm b a]

end

theorem OMA.solution : type_of% @OMA.S_mo_421171.main := by
  intro R B M N P _ _ _ _ _ _ _ f t g
  constructor
  · intro h
    exact ⟨fun r => by simpa using h (Polynomial.C r), by simpa using h Polynomial.X⟩
  · rintro ⟨hf, ht⟩ p
    induction p using Polynomial.induction_on with
    | C r => simpa using hf r
    | add p q hp hq =>
      rw [map_add]
      exact balanced_add hp hq
    | monomial n r ih =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact balanced_mul ih (by simpa using ht)
