import OMAStatements.S_mo_360738

-- Problem: mo-360738
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_360738

namespace UnaryFamily

-- Each finite support occurs infinitely often. The true-bit indices at none store x.
def family (x : ℕ → Bool) : Str
  | none, i => if i.2 then x i.1 else true
  | some (s, _), i => decide (i ∈ s)

theorem continuous_family : Continuous family := by
  apply continuous_pi
  intro a
  apply continuous_pi
  rintro ⟨n, b⟩
  cases a with
  | none =>
    cases b
    · exact continuous_const
    · exact continuous_apply n
  | some p => exact continuous_const

theorem model_family (x : ℕ → Bool) : Model (family x) := by
  intro pos neg hd
  refine ⟨fun n => some (pos, n), ?_, ?_⟩
  · intro m n h
    exact (Prod.mk.inj (Option.some.inj h)).2
  · intro n
    constructor
    · intro i hi
      exact decide_eq_true hi
    · intro i hi
      exact decide_eq_false (Finset.disjoint_left.mp hd.symm hi)

-- Only the distinguished row is true at every false-bit index.
theorem marker {x : ℕ → Bool} {a : Dom}
    (h : ∀ n, family x a (n, false) = true) : a = none := by
  rcases a with _ | ⟨s, k⟩
  · rfl
  · have hm : (s.sup Prod.fst + 1, false) ∈ s :=
      of_decide_eq_true (h (s.sup Prod.fst + 1))
    exact False.elim (Nat.not_succ_le_self (s.sup Prod.fst)
      (Finset.le_sup (f := Prod.fst) hm))

theorem orbit_family (x y : ℕ → Bool) :
    SameOrbit (family x) (family y) ↔ x = y := by
  constructor
  · rintro ⟨e, he⟩
    have hfix : e none = none := marker (x := y) fun n => (he none (n, false)).symm
    funext n
    have h := he none (n, true)
    rw [hfix] at h
    exact h
  · rintro rfl
    exact ⟨Equiv.refl Dom, fun _ _ => rfl⟩

end UnaryFamily

open UnaryFamily

theorem OMA.solution : type_of% @OMA.S_mo_360738.main := by
  exact ⟨family, continuous_family, model_family, orbit_family⟩
