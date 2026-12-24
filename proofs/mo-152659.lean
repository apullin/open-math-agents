import OMAStatements.S_mo_152659

-- Problem: mo-152659
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152659.main) := by ...). No sorry, no axiom, no native_decide.

-- Idea (matches the degree-2 answer on MO 152659): `Equiv.Perm Bool` has exactly one
-- non-identity element (the swap), so `f x ≠ 1` and `g x ≠ 1` force `f x = g x` on every
-- generator `x ∈ S`; two monoid homs agreeing on a generating set coincide.
theorem OMA.solution : type_of% @OMA.S_mo_152659.main := by
  intro G _ S hS f g hf hg
  have key : ∀ σ τ : Equiv.Perm Bool, σ ≠ 1 → τ ≠ 1 → σ = τ := by decide
  exact MonoidHom.eq_of_eqOn_dense hS fun x hx => key _ _ (hf x hx) (hg x hx)
