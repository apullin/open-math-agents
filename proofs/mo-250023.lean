import OMAStatements.S_mo_250023

-- Problem: mo-250023
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_250023.main := by
  constructor
  · intro BrK BrP1 BrL BrP1L BrX _ _ _ _ _ fK fL p2 r i g s hK hL hi hr hip hsf hsi
    -- Generic fiber argument from MathOverflow 250023, comments 1 and 7.
    have hpr : Function.RightInverse r p2 := by
      intro a
      obtain ⟨c, hc⟩ := hL.2 (i a)
      apply hi
      rw [hip, ← hsi, ← hc, hsf]
    have hp : Function.Bijective p2 :=
      ⟨Function.LeftInverse.injective hr, hpr.surjective⟩
    have hcomp : Function.Bijective (p2.comp fK) := hp.comp hK
    refine ⟨hp, ⟨AddEquiv.ofBijective _ hcomp, fun _ => rfl⟩, ?_⟩
    intro h
    exact hcomp.surjective.subsingleton
  · intro K D _ _ _ _ _ hc
    haveI : Finite D := Module.finite_of_finite K
    exact ⟨(algebraMap K D).injective, fun x => hc x (mul_comm x)⟩
