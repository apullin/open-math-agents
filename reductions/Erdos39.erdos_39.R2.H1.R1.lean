import OMAReductions.R_Erdos39_erdos_39_R2

namespace OMA.R_Erdos39_erdos_39_R2_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, ∃ B : ℕ → Finset ℕ,
    (∀ j, B j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1))) ∧
    (∀ j, IsSidon (B j : Set ℕ)) ∧
    (∀ j, 10 ≤ j → j ≤ N → 2 ^ j ≤ (B j).card ^ 2 * (j + 1) ^ 2) ∧
    ∀ i j, i < j → 2 ^ j ≤ (2 ^ i * (4 * (j + 1))) ^ 2 →
      ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j, b < a → v < u → a - b ≠ u - v

def H2 : Prop :=
  (∀ j, 1 ≤ j + 1) ∧ ∀ r ≥ 1, ∃ J, ∀ j ≥ J, (j + 1) ^ r ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R2.H1 := by
  intro hB hG
  exact ⟨fun j => j + 1, 10, hG.1, hG.2, hB⟩

end OMA.R_Erdos39_erdos_39_R2_H1_R1
