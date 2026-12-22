import OMAStatements.S_mo_238868

-- Problem: mo-238868
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_238868

namespace OMA.S_mo_238868.HasBoundedCommutator

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {dom : Submodule ℂ H} {D : dom →ₗ[ℂ] H} {a b : H →L[ℂ] H}

theorem add (ha : HasBoundedCommutator dom D a) (hb : HasBoundedCommutator dom D b) :
    HasBoundedCommutator dom D (a + b) := by
  obtain ⟨ha, T, hT⟩ := ha
  obtain ⟨hb, U, hU⟩ := hb
  refine ⟨fun x => dom.add_mem (ha x) (hb x), T + U, fun x => ?_⟩
  change T x.val + U x.val =
    D (⟨a x.val, ha x⟩ + ⟨b x.val, hb x⟩) - (a (D x) + b (D x))
  rw [hT, hU, map_add]
  abel

theorem mul (ha : HasBoundedCommutator dom D a) (hb : HasBoundedCommutator dom D b) :
    HasBoundedCommutator dom D (a * b) := by
  obtain ⟨ha, T, hT⟩ := ha
  obtain ⟨hb, U, hU⟩ := hb
  refine ⟨fun x => ha ⟨b x.val, hb x⟩, T * b + a * U, fun x => ?_⟩
  let y : dom := ⟨b x.val, hb x⟩
  change T y.val + a (U x.val) = D ⟨a y.val, ha y⟩ - a (b (D x))
  rw [hT y, hU, map_sub, sub_add_sub_cancel]

theorem scalar (dom : Submodule ℂ H) (D : dom →ₗ[ℂ] H) (z : ℂ) :
    HasBoundedCommutator dom D (algebraMap ℂ (H →L[ℂ] H) z) := by
  refine ⟨fun x => dom.smul_mem z x.property, 0, fun x => ?_⟩
  change 0 = D (z • x) - z • D x
  rw [map_smul, sub_self]

end OMA.S_mo_238868.HasBoundedCommutator

theorem OMA.solution : type_of% @OMA.S_mo_238868.main := by
  intro H _ _ _ dom D
  let M : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {a | HasBoundedCommutator dom D a ∧ HasBoundedCommutator dom D (star a)}
      add_mem' := by
        intro a b ha hb
        exact ⟨ha.1.add hb.1, by rw [star_add]; exact ha.2.add hb.2⟩
      mul_mem' := by
        intro a b ha hb
        exact ⟨ha.1.mul hb.1, by rw [star_mul]; exact hb.2.mul ha.2⟩
      algebraMap_mem' := by
        intro z
        exact ⟨HasBoundedCommutator.scalar dom D z, by
          rw [← algebraMap_star_comm]
          exact HasBoundedCommutator.scalar dom D (star z)⟩
      star_mem' := by
        intro a ha
        exact ⟨ha.2, by rw [star_star]; exact ha.1⟩ }
  refine ⟨M, fun _ => Iff.rfl, ?_⟩
  intro A hA
  exact ⟨fun a ha => ⟨hA a ha, hA (star a) (star_mem ha)⟩,
    fun B hB b hb => hA b (hB hb)⟩
