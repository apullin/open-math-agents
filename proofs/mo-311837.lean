import OMAStatements.S_mo_311837

-- Problem: mo-311837
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace ArfSum

def ε (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma pair : ∀ a b c : ZMod 2, ε (a + b + c) * ε b = ε (a + c) := by
  decide

lemma flip : ∀ a b : ZMod 2, b ≠ 0 → ε (a + b) = -ε a := by
  decide

variable {V : Type} [AddCommGroup V] [Fintype V]

lemma sum_flip (f : V → ℤ) (z : V) (h : ∀ y, f (y + z) = -f y) :
    ∑ y, f y = 0 := by
  have hsum := Equiv.sum_comp (Equiv.addRight z) f
  change (∑ y, f (y + z)) = ∑ y, f y at hsum
  simp only [h, Finset.sum_neg_distrib] at hsum
  omega

-- Translating the second argument flips each term of the correlation.
lemma cancel [Module (ZMod 2) V] (q : QuadraticForm (ZMod 2) V) (x z : V)
    (hz : QuadraticMap.polar q x z ≠ 0) :
    ∑ y : V, ε (q (x + y)) * ε (q y) = 0 := by
  simp_rw [QuadraticMap.map_add q x, pair]
  apply sum_flip _ z
  intro y
  rw [QuadraticMap.polar_add_right, ← add_assoc, flip _ _ hz]

-- Group ordered pairs by the difference of their coordinates.
lemma square (f : V → ℤ) :
    (∑ x, f x) ^ 2 = ∑ x, ∑ y, f (x + y) * f y := by
  rw [sq, Finset.mul_sum, Finset.sum_comm (f := fun x y => f (x + y) * f y)]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul]
  exact congrArg (· * f y) (Equiv.sum_comp (Equiv.addRight y) f).symm

end ArfSum

open ArfSum in
theorem OMA.solution : type_of% @OMA.S_mo_311837.main := by
  intro V _ _ _ _ q hnd
  change (∑ x, ε (q x)) ^ 2 = _
  rw [square (fun x => ε (q x)), Finset.sum_eq_single (0 : V)]
  · have unit : ∀ a : ZMod 2, ε a * ε a = 1 := by decide
    simp [unit]
  · intro x _ hx
    obtain ⟨z, hz⟩ := hnd x hx
    exact cancel q x z hz
  · simp
