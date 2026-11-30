import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1

-- Reduction JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1 of step
-- JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.
-- Credit: @apullin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is the two-variable Jacobian conjecture over a characteristic-zero field.
-- It splits along the classical injectivity axis. H1 says that a Keller map in two
-- variables, that is a regular map whose Jacobian determinant is a nonzero constant,
-- is injective as a function on points; this is the open core of the conjecture.
-- H2 says that an injective Keller map in two variables has a regular two-sided
-- inverse; this is the known direction, since over a characteristic-zero field an
-- injective map with everywhere invertible Jacobian is an automorphism of affine
-- space. Together they yield the step.

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1

open MvPolynomial RegularFunction

/-- Injectivity core: a two-variable Keller map over a characteristic-zero field is
    injective on points. -/
def H1 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∃ c : k, c ≠ 0 ∧ F.Jacobian.det = .C c) →
      Function.Injective (F.aeval (S₁ := k))

/-- Inversion of injective Keller maps: an injective two-variable Keller map over a
    characteristic-zero field has a regular two-sided inverse. -/
def H2 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∃ c : k, c ≠ 0 ∧ F.Jacobian.det = .C c) →
      Function.Injective (F.aeval (S₁ := k)) →
        ∃ (G : RegularFunction k (Fin 2) (Fin 2)),
          G.comp F = id k (Fin 2) ∧ F.comp G = id k (Fin 2)

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1.H1 := by
  intro h1 h2 k instF instCZ F hF
  exact h2 F hF (h1 F hF)

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1
