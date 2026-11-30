import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1

-- Reduction HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R1 of step HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.
-- Credit: @apullin
--
-- The double-limit statement H2 (integral-normalized prime-tuple counts eventually close to
-- every large finite partial product) splits into its two one-sided halves against the full
-- singular series: an upper bound H1 and a lower bound H2. The remaining ingredient,
-- convergence of the partial products themselves, is already proved unconditionally in the
-- parent reduction (euler_product), so the assembly below needs nothing else.

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1

open HardyLittlewood Filter Asymptotics
open scoped Topology

/-- Upper half of H2: the integral-normalized prime-tuple count is eventually below the full
singular series plus any positive tolerance. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Nat.primeTupleCounting m n : ℝ) / (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) <
        2 ^ k * ∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
          (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ + ε

/-- Lower half of H2: the integral-normalized prime-tuple count is eventually above the full
singular series minus any positive tolerance. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      2 ^ k * ∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ - ε <
        (Nat.primeTupleCounting m n : ℝ) / (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ)

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1.H2 := by
  intro hUpper hLower k m hm0 hme hinj hadm ε hε
  obtain ⟨L, _, hL⟩ := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1.euler_product
    m hinj hadm
  have hC : (∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
      (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) = L := hL.tprod_eq
  have hP : Tendsto (fun s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} => ∏ q ∈ s,
      (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) atTop (𝓝 L) := hL
  have hLim : Tendsto (fun s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} => 2 ^ k * ∏ q ∈ s,
      (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) atTop
      (𝓝 (2 ^ k * L)) := hP.const_mul ((2 : ℝ) ^ k)
  have hS : ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
      dist (2 ^ k * ∏ q ∈ s,
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) (2 ^ k * L) <
        ε / 2 :=
    Metric.tendsto_nhds.mp hLim (ε / 2) (half_pos hε)
  have hUp := hUpper m hm0 hme hinj hadm (ε / 2) (half_pos hε)
  have hLo := hLower m hm0 hme hinj hadm (ε / 2) (half_pos hε)
  rw [hC] at hUp hLo
  filter_upwards [hS] with s hs
  filter_upwards [hUp, hLo] with n hnUp hnLo
  have hmid : dist ((Nat.primeTupleCounting m n : ℝ) /
      (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ)) (2 ^ k * L) < ε / 2 := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  calc dist ((Nat.primeTupleCounting m n : ℝ) /
        (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ))
        (2 ^ k * ∏ q ∈ s, (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ)
      ≤ dist ((Nat.primeTupleCounting m n : ℝ) /
          (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ)) (2 ^ k * L) +
        dist (2 ^ k * L) (2 ^ k * ∏ q ∈ s,
          (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add hmid
        rw [dist_comm]
        exact hs
    _ = ε := add_halves ε

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1
