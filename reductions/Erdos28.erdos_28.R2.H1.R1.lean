import OMAReductions.R_Erdos28_erdos_28_R2

-- Reduction Erdos28.erdos_28.R2.H1.R1: parity split of the thin-prefix regime.
-- At a doubling n = 2 * a the ordered representation count is odd, elsewhere
-- it is even (both facts are verified in the parent file). Infinitely many
-- n with six or more representations therefore fall infinitely often into
-- one of the two regimes. The parent file already shows the six premise,
-- the sandwich, the energy bound and aperiodicity all follow from exact
-- coverage plus the cap, so the two new hypotheses keep only the core.

open Filter Set AdditiveCombinatorics Finset
open scoped Classical Pointwise BigOperators

namespace OMA.R_Erdos28_erdos_28_R2_H1_R1

def H1 : Prop :=
  ∀ (B : Set ℕ) (M : ℕ), 6 ≤ M → (0 : ℕ) ∈ B →
    (∀ n, 1 ≤ sumRep B n ∧ sumRep B n ≤ M) →
    (∀ K, ∃ N ≥ K, ((Finset.Iic N).filter (· ∈ B)).card ^ 2 < 4 * N) →
    (∀ K, ∃ n ≥ K, 6 ≤ sumRep B n ∧ ∃ a ∈ B, n = 2 * a) →
    False

def H2 : Prop :=
  ∀ (B : Set ℕ) (M : ℕ), 6 ≤ M → (0 : ℕ) ∈ B →
    (∀ n, 1 ≤ sumRep B n ∧ sumRep B n ≤ M) →
    (∀ K, ∃ N ≥ K, ((Finset.Iic N).filter (· ∈ B)).card ^ 2 < 4 * N) →
    (∀ K, ∃ n ≥ K, 6 ≤ sumRep B n ∧ ¬ ∃ a ∈ B, n = 2 * a) →
    False

lemma cov_cofinite (B : Set ℕ) (hcov : ∀ n, 1 ≤ sumRep B n) :
    (B + B)ᶜ.Finite := by
  have hmem : ∀ n, n ∈ B + B := fun n =>
    (OMA.R_Erdos28_erdos_28_R2.sumRep_pos_iff B n).mp (hcov n)
  have huniv : B + B = Set.univ := Set.eq_univ_of_forall hmem
  rw [huniv, Set.compl_univ]
  exact Set.finite_empty

lemma six_split (B : Set ℕ) (hsix : ∀ K, ∃ n ≥ K, 6 ≤ sumRep B n) :
    (∀ K, ∃ n ≥ K, 6 ≤ sumRep B n ∧ ∃ a ∈ B, n = 2 * a) ∨
      (∀ K, ∃ n ≥ K, 6 ≤ sumRep B n ∧ ¬ ∃ a ∈ B, n = 2 * a) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨K1, hK1⟩ := not_forall.mp h1
  obtain ⟨K2, hK2⟩ := not_forall.mp h2
  obtain ⟨n, hnK, hn6⟩ := hsix (max K1 K2)
  by_cases hd : ∃ a ∈ B, n = 2 * a
  · apply hK1
    exact ⟨n, le_trans (Nat.le_max_left _ _) hnK, hn6, hd⟩
  · apply hK2
    exact ⟨n, le_trans (Nat.le_max_right _ _) hnK, hn6, hd⟩

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R2.H1 := by
  intro h1 h2 B M hM h0 hcc _hsix _hsand _henergy _hnoAP hthin
  have hcov : ∀ n, 1 ≤ sumRep B n := fun n => (hcc n).1
  have hfin : (B + B)ᶜ.Finite := cov_cofinite B hcov
  have hsix2 : ∀ K, ∃ n ≥ K, 6 ≤ sumRep B n :=
    OMA.R_Erdos28_erdos_28_R2.six_frequently_of_cofinite B hfin
  have hsplit := six_split B hsix2
  rcases hsplit with hD | hN
  · exact h1 B M hM h0 hcc hthin hD
  · exact h2 B M hM h0 hcc hthin hN

end OMA.R_Erdos28_erdos_28_R2_H1_R1
