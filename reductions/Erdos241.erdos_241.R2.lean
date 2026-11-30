import FormalConjectures.ErdosProblems.«241»
import Mathlib

/-! Reduction R2 for Erdős Problem 241: isolate the open constant gap.

The conjecture f(N) ~ N^(1/3) is the conjunction of a lower bound and a sharp
upper bound. The lower bound with constant 1 is the theorem of Bose and Chowla,
and the upper bound with the best known constant is due to White (building on
Green). Both are already proved in this repository as the catalogue variants
lower_bound and upper_bound_white. What remains open is exactly the improvement
of the constant from its known value to 1.

This reduction records that state as three hypotheses:
- H1 is the Bose-Chowla lower bound (proved upstream),
- H2 is White best-known upper bound (proved upstream),
- H3 is the gap-closing implication from the known constant to constant 1.
Proving all three closes the problem. H1 and H2 are already available, so the
whole problem is reduced to the single open implication H3.
-/

namespace OMA.R_Erdos241_erdos_241_R2

open Filter Asymptotics

/-- Bose and Chowla lower bound: f(N) is at least (1 + o(1)) N^(1/3). -/
def H1 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (Erdos241.f N 3 : ℝ)

/-- White best-known upper bound: f(N) is at most (Cw + o(1)) N^(1/3). -/
def H2 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (Erdos241.f N 3 : ℝ) ≤
      ((2 / 0.574636066 : ℝ) ^ ((1 : ℝ) / 3) + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)

/-- Gap-closing step: the known constant implies the sharp constant 1. -/
def H3 : Prop :=
  (∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (Erdos241.f N 3 : ℝ) ≤
      ((2 / 0.574636066 : ℝ) ^ ((1 : ℝ) / 3) + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)) →
  (∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (Erdos241.f N 3 : ℝ) ≤
      (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3))

theorem main : H1 → H2 → H3 → type_of% @Erdos241.erdos_241 := by
  intro h1 h2 h3
  obtain ⟨e1, h1o, hlow⟩ := h1
  obtain ⟨e2, h2o, hupp⟩ := h3 h2
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp h1o hc,
    Asymptotics.isLittleO_iff.mp h2o hc, hlow, hupp] with N b1 b2 l u
  have hP : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [norm_one, mul_one, Real.norm_eq_abs] at b1 b2
  have e1ab := abs_le.mp b1
  have e2ab := abs_le.mp b2
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hP, abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e1 N + c) hP]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c - e2 N) hP]

end OMA.R_Erdos241_erdos_241_R2
