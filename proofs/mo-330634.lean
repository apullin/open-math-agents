import OMAStatements.S_mo_330634

-- Problem: mo-330634
-- Credit: @apullin

open OMA.S_mo_330634

private theorem class_identities {K : Type*} [CommRing K] (L : K) (n : ℕ) :
    (L - 1) * projClass L n = L ^ (n + 1) - 1 ∧
    projClass L (n + 1) = L ^ (n + 1) + projClass L n ∧
    gl2Class L = (L - 1) * sl2Class L := by
  refine ⟨mul_geom_sum L (n + 1), ?_, ?_⟩
  · unfold projClass
    rw [Finset.sum_range_succ, add_comm]
  · unfold gl2Class sl2Class
    ring

private theorem curve_data :
    ellDisc 1 ≠ 0 ∧ ellDisc 2 ≠ 0 ∧ ellF5Count 1 = 4 ∧
    ellF5Count 2 = 2 ∧ ellF5Count 1 ≠ ellF5Count 2 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_330634.main := by
  refine ⟨fun _ _ L n => class_identities L n, ?_, curve_data, ?_⟩
  · intro n
    simp [projClass, gl2Class, sl2Class]
  · intro K _ pts c₁ c₂ h₁ h₂ heq
    apply curve_data.2.2.2.2
    exact Int.ofNat_inj.mp (h₁.symm.trans ((congrArg pts heq).trans h₂))
