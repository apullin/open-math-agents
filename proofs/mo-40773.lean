import OMAStatements.S_mo_40773

-- Problem: mo-40773
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Finset

private theorem card_fin_rectangle {n : ℕ} (a b : Fin n) :
    (univ.filter (fun x : Fin n × Fin n ↦ x.1.val ≤ a.val ∧ x.2.val ≤ b.val)).card =
      (a.val + 1) * (b.val + 1) := by
  rw [← Fin.card_Iic a, ← Fin.card_Iic b, ← card_product]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_product, mem_Iic, Fin.le_def]

theorem OMA.solution : type_of% @OMA.S_mo_40773.main := by
  intro d₁ d₂ E h
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq
    apply h
    omega
  · intro p q hpq hne
    apply h
    simp only [ne_eq, Prod.mk.injEq] at hne
    omega
  · exact card_fin_rectangle (n := d₁ + d₂ + 1) ⟨d₂, by omega⟩ ⟨d₁, by omega⟩
