import OMAStatements.S_mo_433382

-- Problem: mo-433382
-- Credit: @apullin

open CategoryTheory CategoryTheory.Limits SimplexCategory Simplicial

-- Compare vertex i to vertex zero along the edge joining them.
private lemma vertex_eq (X : SimplexCategory ⥤ Type) (x : X.obj ⦋0⦌)
    (hx : X.map (δ (n := 0) 0) x = X.map (δ (n := 0) 1) x)
    (n : SimplexCategory) (i : Fin (n.len + 1)) :
    X.map (const ⦋0⦌ n i) x = X.map (const ⦋0⦌ n 0) x := by
  let e : ⦋1⦌ ⟶ n := mkOfLe 0 i (Fin.zero_le i)
  have h₀ : δ 0 ≫ e = const ⦋0⦌ n i := Hom.ext_zero_left _ _
  have h₁ : δ 1 ≫ e = const ⦋0⦌ n 0 := Hom.ext_zero_left _ _
  rw [← h₀, ← h₁, X.map_comp_apply, X.map_comp_apply, hx]

theorem OMA.solution : type_of% @OMA.S_mo_433382.main := by
  intro X
  refine ⟨(Types.limitEquivSections X).trans
    { toFun := fun s => ⟨s.val ⦋0⦌, (s.property (δ 0)).trans (s.property (δ 1)).symm⟩
      invFun := fun x => ⟨fun n => X.map (const ⦋0⦌ n 0) x.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }⟩
  · intro m n f
    rw [← X.map_comp_apply, const_comp]
    exact vertex_eq X _ x.property n _
  · intro s
    exact Functor.sections_ext_iff.mpr fun n => s.property (const ⦋0⦌ n 0)
  · intro x
    apply Subtype.ext
    change X.map (const ⦋0⦌ ⦋0⦌ 0) x.val = x.val
    rw [const_eq_id, X.map_id_apply]
