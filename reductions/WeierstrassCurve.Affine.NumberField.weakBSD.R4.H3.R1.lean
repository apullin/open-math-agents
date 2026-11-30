import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3 (the central order is finite
-- and within one of the Mordell-Weil rank).
--
-- The two-sided bound is split into its analytic and arithmetic halves, mirroring
-- the even/odd split of the sibling reduction ...R4.H2.R1:
-- H1 is finiteness of the central order (a purely analytic statement: the
-- meromorphic continuation is not locally zero at s = 1, so its order there is an
-- integer rather than top; it follows in principle from nonvanishing of the Euler
-- product on Re s > 3/2 plus the identity theorem for meromorphic functions).
-- H2 is the lower half rank - 1 <= m and H3 the upper half m <= rank + 1
-- (the arithmetic core: Gross-Zagier-type lower bounds and Kolyvagin-type upper
-- bounds). Every finite central order satisfying both halves is within one of
-- the rank, so H1, H2 and H3 jointly recover H3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      (Module.finrank ℤ E.Point : ℤ) - 1 ≤ m

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H3 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  obtain ⟨m, hm⟩ := h1 K E L hL
  exact ⟨m, hm, h2 K E L hL m hm, h3 K E L hL m hm⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1
