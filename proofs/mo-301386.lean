import OMAStatements.S_mo_301386

-- Problem: mo-301386
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace TriangleCoefficients

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

lemma finite_middle {f : A →+ B} {g : B →+ C}
    (h : f.range = g.ker) (ha : Finite A) (hc : Finite C) : Finite B := by
  rw [g.finite_iff_finite_ker_range, ← h]
  exact ⟨Set.finite_range f, inferInstance⟩

lemma bijective_middle {f : A →+ B} {g : B →+ C} {k : C →+ D}
    (h : f.range = g.ker) (h' : g.range = k.ker)
    (ha : Subsingleton A) (hd : Subsingleton D) : Function.Bijective g := by
  constructor
  · rw [← AddMonoidHom.ker_eq_bot_iff, ← h]
    have hf : f = 0 := by
      ext x
      rw [ha.elim x 0, map_zero]
      rfl
    simp [hf]
  · intro y
    change y ∈ g.range
    rw [h']
    exact hd.elim _ _

end TriangleCoefficients

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TriangleCoefficients

theorem OMA.solution : type_of% @OMA.S_mo_301386.main := by
  intro C _ _ _ _ _ _ T hT W
  let F := preadditiveCoyoneda.obj (Opposite.op W)
  let α (n : ℤ) := ((F.shift n).map T.mor₁).hom
  let β (n : ℤ) := ((F.shift n).map T.mor₂).hom
  let δ (n : ℤ) := (F.homologySequenceδ T n (n + 1) rfl).hom
  have ab (n : ℤ) : (α n).range = (β n).ker :=
    (F.homologySequence_exact₂ T hT n).ab_range_eq_ker
  have bd (n : ℤ) : (β n).range = (δ n).ker :=
    (F.homologySequence_exact₃ T hT n (n + 1) rfl).ab_range_eq_ker
  have da (n : ℤ) : (δ n).range = (α (n + 1)).ker :=
    (F.homologySequence_exact₁ T hT n (n + 1) rfl).ab_range_eq_ker
  refine ⟨α, β, δ, fun _ _ => rfl, fun _ _ => rfl, ?_, ab, bd, da, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f
    exact preadditiveCoyoneda_homologySequenceδ_apply T n (n + 1) rfl
      (A := Opposite.op W) f
  · intro h n
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by simp⟩
    exact bijective_middle (da m) (ab (m + 1)) (h m) (h (m + 1))
  · intro h n
    exact bijective_middle (bd n) (da n) (h n) (h (n + 1))
  · intro h n
    exact bijective_middle (ab n) (bd n) (h n) (h (n + 1))
  · intro hy hz n
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by simp⟩
    exact finite_middle (da m) (hz m) (hy (m + 1))
  · intro hx hz n
    exact finite_middle (ab n) (hx n) (hz n)
  · intro hx hy n
    exact finite_middle (bd n) (hy n) (hx (n + 1))
