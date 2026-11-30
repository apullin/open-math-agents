import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2

/-!
Reduction of step H2 of `Erdos687.erdos_687.parts.iii.R2`.

The localization claim is vacuous for exponents at least one: a cover of
`[1, 2 ^ (12 * j)]` by residues mod primes up to `x` with `x ^ (1 + eps) ≤
2 ^ (12 * j)` and `1 ≤ eps` would give `Y x ≥ x ^ 2`, against the little-o
upper bound of parts.ii. The proof below discharges that regime. What
remains is the same claim restricted to exponents below one, isolated here
as the analytic core H2.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

open Filter

/-- Little-o upper bound: contents of `Erdos687.erdos_687.parts.ii`,
proved externally. -/
def H1 : Prop :=
  (fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =o[atTop] (fun x : ℕ ↦ (x : ℝ) ^ 2)

/-- Analytic core: the localization claim for exponents below one. -/
def H2 : Prop :=
  ∀ eps > (0 : ℝ), eps < 1 → ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ,
    (x : ℝ) ^ (1 + eps) ≤ (2 : ℝ) ^ (12 * j) → ∀ a : ℕ → ℕ,
    (∀ m ∈ Finset.Icc 1 (2 ^ (12 * j)),
      ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]) →
    let K : ℕ := 2 ^ (6 * j)
    let z : ℕ := 2 ^ (4 * j)
    ∃ b : ℕ, b + K ≤ 2 ^ (12 * j) ∧
      ((Finset.Icc 1 K).filter fun m ↦
        ¬ ∃ p ≤ z, p.Prime ∧ (b + m) ≡ a p [MOD p]).card ≤
      ((Finset.Ioc z (2 * z)).filter Nat.Prime).card

lemma aux {eps : ℝ}
    (hLittle : (fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =o[atTop]
      (fun x : ℕ ↦ (x : ℝ) ^ 2))
    (heps : 1 ≤ eps) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ,
      (x : ℝ) ^ (1 + eps) ≤ (2 : ℝ) ^ (12 * j) → ∀ a : ℕ → ℕ,
      (∀ m ∈ Finset.Icc 1 (2 ^ (12 * j)),
        ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]) →
      let K : ℕ := 2 ^ (6 * j)
      let z : ℕ := 2 ^ (4 * j)
      ∃ b : ℕ, b + K ≤ 2 ^ (12 * j) ∧
        ((Finset.Icc 1 K).filter fun m ↦
          ¬ ∃ p ≤ z, p.Prime ∧ (b + m) ≡ a p [MOD p]).card ≤
        ((Finset.Ioc z (2 * z)).filter Nat.Prime).card := by
  have hEv : ∀ᶠ x in atTop,
      ‖(Erdos687.Y x : ℝ)‖ ≤ (1 / 2) * ‖(x : ℝ) ^ 2‖ :=
    Asymptotics.isLittleO_iff.mp hLittle (by norm_num)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨X₀, hX₀⟩ := hEv
  have hY : ∀ x : ℕ, X₀ ≤ x →
      (Erdos687.Y x : ℝ) ≤ (1 / 2) * (x : ℝ) ^ 2 := by
    intro x hx
    have h := hX₀ x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at h
  obtain ⟨N, hN⟩ := exists_nat_gt ((Finset.range X₀).sup Erdos687.Y)
  refine ⟨N, fun j hj x hx a hcov => ?_⟩
  have hH1 : 1 ≤ 2 ^ (12 * j) := Nat.one_le_pow _ _ (by norm_num)
  have hH : 2 ^ (12 * j) ≤ Erdos687.Y x :=
    OMA.R_Erdos687_erdos_687_parts_iii_R2.covered_le_max ⟨a, hcov⟩
  have hFalse : False := by
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨p, hp0, hpP, -⟩ :=
        hcov 1 (Finset.mem_Icc.mpr ⟨le_rfl, hH1⟩)
      exact hpP.ne_zero (Nat.le_zero.mp hp0)
    · have hx1N : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1N
      have h2le : ((2 : ℕ) : ℝ) ≤ 1 + eps := by
        have hcc : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [hcc]
        linarith
      have hsq : (x : ℝ) ^ 2 ≤ (x : ℝ) ^ (1 + eps) := by
        have h := Real.rpow_le_rpow_of_exponent_le hx1 h2le
        rwa [Real.rpow_natCast] at h
      have hHreal : ((2 ^ (12 * j) : ℕ) : ℝ) ≤ (Erdos687.Y x : ℝ) := by
        exact_mod_cast hH
      have hcast : ((2 ^ (12 * j) : ℕ) : ℝ) = (2 : ℝ) ^ (12 * j) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      by_cases hxX : X₀ ≤ x
      · have hle := hY x hxX
        have hchain : (x : ℝ) ^ 2 ≤ (1 / 2) * (x : ℝ) ^ 2 :=
          hsq.trans (hx.trans (hcast ▸ hHreal.trans hle))
        have h0 : (x : ℝ) ^ 2 ≤ 0 := by linarith
        have h00 : (x : ℝ) ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
        have hxz : (x : ℝ) = 0 := (pow_eq_zero_iff two_ne_zero).mp h00
        have hxx : x = 0 := Nat.cast_eq_zero.mp hxz
        exact hx0 hxx
      · have hxX : x < X₀ := lt_of_not_ge hxX
        have hYle : Erdos687.Y x ≤ (Finset.range X₀).sup Erdos687.Y :=
          Finset.le_sup (Finset.mem_range.mpr hxX)
        have hpow : (2 : ℕ) ^ N ≤ 2 ^ (12 * j) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hlt : 2 ^ (12 * j) < 2 ^ (12 * j) :=
          lt_of_le_of_lt hH
            (lt_of_le_of_lt hYle
              (lt_of_le_of_lt (le_of_lt hN)
                (lt_of_lt_of_le Nat.lt_two_pow_self hpow)))
        exact absurd hlt (lt_irrefl _)
  exact hFalse.elim

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2.H2 := by
  intro hL hC eps heps
  by_cases h1 : eps < 1
  · exact hC eps heps h1
  · have h1le : 1 ≤ eps := le_of_not_gt h1
    exact aux hL h1le

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
