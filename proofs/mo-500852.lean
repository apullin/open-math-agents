import OMAStatements.S_mo_500852

-- Problem: mo-500852
-- Credit: @apullin

open CategoryTheory CategoryTheory.Limits

-- Shear argument from the final comment at https://mathoverflow.net/q/500852
private theorem shear_factorization {C : Type*} [Category C] [Preadditive C]
    {A B : C} (b : BinaryBicone A B) (f : A ⟶ B) :
    ∃ e : b.pt ≅ b.pt, b.inl ≫ e.hom ≫ b.snd = f := by
  let n := b.fst ≫ f ≫ b.inr
  have hn : n ≫ n = 0 := by simp [n]
  let e : b.pt ≅ b.pt :=
    { hom := 𝟙 b.pt + n
      inv := 𝟙 b.pt - n
      hom_inv_id := by
        rw [Preadditive.comp_sub, Category.comp_id, Preadditive.add_comp,
          Category.id_comp, hn, add_zero, add_sub_cancel_right]
      inv_hom_id := by
        rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_add,
          Category.comp_id, hn, add_zero, add_sub_cancel_right] }
  exact ⟨e, by simp [e, n, Preadditive.add_comp, Preadditive.comp_add]⟩

theorem OMA.solution : type_of% @OMA.S_mo_500852.main := by
  intro C _ _ T _ hiso hb A B f
  obtain ⟨b, _, hinl, _, _, hsnd⟩ := hb A B
  obtain ⟨e, he⟩ := shear_factorization b f
  rw [← he]
  exact T.comp_mem _ _ hinl (T.comp_mem _ _ (hiso e) hsnd)
