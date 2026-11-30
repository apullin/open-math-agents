import FormalConjectures.ErdosProblems.«661»

/-!
Reduction of Erdős 661 to integer grids at dyadic thresholds of the ordinary distance count.
Credit: @apullin

At each threshold, it suffices to construct a configuration at the last size below it.
The arithmetic certificates are bounded grids with a fixed separation after normalization
and a labeling of the cross pairs whose squared-distance error vanishes after normalization.
-/

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2

open Erdos661 EuclideanGeometry Filter Asymptotics

/-- At the last population before each sufficiently large dyadic threshold in the ordinary
distance count, give a coloring using a vanishing fraction of that threshold. For the same
coloring, give separated integer-grid approximations at arbitrarily fine meshes. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ n : ℕ, minimalDistinctDistances ℝ² (2 * n) < 2 ^ (k + 1) →
      2 ^ (k + 1) ≤ minimalDistinctDistances ℝ² (2 * (n + 1)) →
      ∃ r : ℕ, (r : ℝ) ≤ ε * ((2 ^ k : ℕ) : ℝ) ∧
        ∃ c : Fin n → Fin n → Fin r, ∃ g : ℕ, 0 < g ∧
          ∀ t : ℕ, ∃ q : ℕ, t < q ∧
            ∃ z : (Fin n ⊕ Fin n) → Fin 2 → Fin (q + 1),
              let Q (i j : Fin n ⊕ Fin n) : ℤ :=
                ∑ a : Fin 2, ((z i a).val - ((z j a).val : ℤ)) ^ 2
              (∀ i j, i ≠ j → (q : ℤ) ^ 2 ≤ (g : ℤ) * Q i j) ∧
              ∀ i i' j j', c i j = c i' j' →
                |Q (.inl i) (.inr j) - Q (.inl i') (.inr j')| ≤ 16 * (q : ℤ)

/-- Compactness bridge: separated integer grids of unbounded mesh with increasingly
accurate equalities for the fixed coloring realize at most one exact distance per color. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (c : Fin n → Fin n → Fin r) (g : ℕ), 0 < g →
    (∀ t : ℕ, ∃ q : ℕ, t < q ∧
      ∃ z : (Fin n ⊕ Fin n) → Fin 2 → Fin (q + 1),
        let Q (i j : Fin n ⊕ Fin n) : ℤ :=
          ∑ a : Fin 2, ((z i a).val - ((z j a).val : ℤ)) ^ 2
        (∀ i j, i ≠ j → (q : ℤ) ^ 2 ≤ (g : ℤ) * Q i j) ∧
        ∀ i i' j j', c i j = c i' j' →
          |Q (.inl i) (.inr j) - Q (.inl i') (.inr j')| ≤ 16 * (q : ℤ)) →
    minimalCrossDistances ℝ² n ≤ r

/-- Two anchors give at most two possible planar points for each pair of distances.
Consequently each bounded range of ordinary distance counts has bounded population. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 2 * minimalDistinctDistances ℝ² (2 * n) ^ 2

private lemma cross_mono : Monotone (minimalCrossDistances ℝ²) := by
  classical
  intro m n hmn
  let S (k : ℕ) : Set ℕ := {r | ∃ A B : Finset ℝ², A.card = k ∧ B.card = k ∧
    Disjoint A B ∧ (crossDistanceSet A B).card = r}
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² (2 * n)
  obtain ⟨U, hUP, hU⟩ := Finset.exists_subset_card_eq (show n ≤ P.card by omega)
  have hV : (P \ U).card = n := by rw [Finset.card_sdiff_of_subset hUP]; omega
  obtain ⟨A, B, hA, hB, hd, hmin⟩ := Nat.sInf_mem (s := S n)
    ⟨_, U, P \ U, hU, hV, Finset.disjoint_sdiff, rfl⟩
  obtain ⟨A', hA'A, hA'⟩ := Finset.exists_subset_card_eq (show m ≤ A.card by omega)
  obtain ⟨B', hB'B, hB'⟩ := Finset.exists_subset_card_eq (show m ≤ B.card by omega)
  have hle : minimalCrossDistances ℝ² m ≤ (crossDistanceSet A' B').card :=
    Nat.sInf_le ⟨A', B', hA', hB', hd.mono hA'A hB'B, rfl⟩
  change (crossDistanceSet A B).card = minimalCrossDistances ℝ² n at hmin
  exact hle.trans (hmin ▸ Finset.card_le_card
    (Finset.image_subset_image (Finset.product_subset_product hA'A hB'B)))

theorem main : H1 → H2 → H3 → type_of% @Erdos661.erdos_661.variants.little_o_distinct_distances := by
  intro grids compact growth
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (grids ε hε)
  filter_upwards [eventually_ge_atTop (2 * (2 ^ K : ℕ) ^ 2 + 2)] with n hn
  let f (j : ℕ) := minimalDistinctDistances ℝ² (2 * j)
  have bounded (Q j : ℕ) (hj : f j < Q) : j ≤ 2 * Q ^ 2 + 1 := by
    by_cases h : 2 ≤ j
    · have hj' : j ≤ 2 * (f j) ^ 2 := growth j h
      have hQ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hj.le 2)
      omega
    · omega
  have hpowK : 2 ^ K ≤ f n := by
    by_contra! h
    have := bounded (2 ^ K) n h
    omega
  have hf : f n ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hpowK).ne'
  let k := Nat.log 2 (f n)
  have hKk : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hpowK
  have hbase : 2 ^ k ≤ f n := Nat.pow_log_le_self 2 hf
  let Q := 2 ^ (k + 1)
  have hband : f n < Q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (f n)
  let B := 2 * Q ^ 2 + 1
  let m := Nat.findGreatest (fun j => f j < Q) B
  have hm : f m < Q := Nat.findGreatest_spec (P := fun j => f j < Q) (bounded Q n hband) hband
  have hnm : n ≤ m := Nat.le_findGreatest (P := fun j => f j < Q) (bounded Q n hband) hband
  have hnext : Q ≤ f (m + 1) := by
    by_contra! h
    exact (Nat.findGreatest_is_greatest (P := fun j => f j < Q)
      (show m < m + 1 by omega) (bounded Q (m + 1) h)) h
  obtain ⟨r, hr, c, g, hg, happ⟩ := hK k hKk m hm hnext
  have hcross : minimalCrossDistances ℝ² n ≤ r := (cross_mono hnm).trans (compact m r c g hg happ)
  have hcross' : (minimalCrossDistances ℝ² n : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcross
  have hbase' : ((2 ^ k : ℕ) : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hbase
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact hcross'.trans (hr.trans (mul_le_mul_of_nonneg_left hbase' hε.le))

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2
