import OMAStatements.S_mo_191940

-- Problem: mo-191940
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MulAction OMA.S_mo_191940

namespace OrbitDescent

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

theorem transport {x y : X}
    (h : (Quotient.mk'' x : orbitRel.Quotient G X) = Quotient.mk'' y) :
    ∃ g : G, g • y = x :=
  Quotient.exact h

theorem unit_surjective (f : Y →[G] X) : Function.Surjective (unit f) := by
  rintro ⟨⟨x, c⟩, h⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep c
  obtain ⟨g, hg⟩ := transport (G := G) (y := f y) h
  refine ⟨g • y, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (map_smul f g y).trans hg
  · exact orbitRel.Quotient.quotient_smul_eq (g := g) (a := y)

theorem unit_injective (free : ∀ (g : G) (x : X), g • x = x → g = 1)
    (f : Y →[G] X) : Function.Injective (unit f) := by
  intro a b h
  have hf : f a = f b := congrArg (fun p => p.val.1) h
  have ho : (Quotient.mk'' a : orbitRel.Quotient G Y) = Quotient.mk'' b :=
    congrArg (fun p => p.val.2) h
  obtain ⟨g, rfl⟩ := transport ho
  have hg := free g (f b) ((map_smul f g b).symm.trans hf)
  rw [hg, one_smul]

end OrbitDescent

theorem OMA.solution : type_of% @OMA.S_mo_191940.main := by
  intro G X _ _
  refine ⟨fun _ _ f => OrbitDescent.unit_surjective f, ⟨?_, ?_⟩, ?_⟩
  · intro bij g x hg
    -- Test injectivity on the orbit map from the regular action.
    let f : G →[G] X := ⟨fun t => t • x, fun a b => mul_smul a b x⟩
    apply (bij G f).1
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact hg.trans (one_smul G x).symm
    · exact Quotient.sound (s := orbitRel G G) ⟨g, mul_one g⟩
  · intro free Y _ f
    exact ⟨OrbitDescent.unit_injective free f, OrbitDescent.unit_surjective f⟩
  · intro Z q
    refine ⟨fun z => Quotient.exists_rep (q z), ?_⟩
    intro z x x' hx hx'
    exact OrbitDescent.transport (hx'.trans hx.symm)
