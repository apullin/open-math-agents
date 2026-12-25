import OMAStatements.S_mo_97701

-- Problem: mo-97701
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_97701

namespace BarResolution

universe u

variable {M : TypeMonad.{u}} {X : Type u} {A B C : MAlg M}

theorem on_generators (f : MAlgHom (freeAlg M X) A) (x : M.T X) :
    f.toFun x = A.act (M.map (fun t : X => f.toFun (M.η t)) x) := by
  have h := f.map_act (M.map M.η x)
  change f.toFun (M.μ (M.map M.η x)) = _ at h
  rw [M.μ_map_η] at h
  exact h.trans (congrArg A.act (M.map_comp M.η f.toFun x).symm)

def extend (f : X → A.carrier) : MAlgHom (freeAlg M X) A where
  toFun x := A.act (M.map f x)
  map_act x := by
    change M.T (M.T X) at x
    change A.act (M.map f (M.μ x)) = A.act (M.map (A.act ∘ M.map f) x)
    rw [M.μ_nat, A.act_μ, M.map_comp]

theorem free_bijective (M : TypeMonad.{u}) (X : Type u) (A : MAlg M) :
    Function.Bijective (fun f : MAlgHom (freeAlg M X) A => fun x : X => f.toFun (M.η x)) := by
  constructor
  · intro f g h
    have he : f.toFun = g.toFun := by
      funext x
      exact (on_generators f x).trans ((congrArg (fun k => A.act (M.map k x)) h).trans
        (on_generators g x).symm)
    cases f
    cases g
    congr
  · intro k
    refine ⟨extend k, ?_⟩
    funext x
    change A.act (M.map k (M.η x)) = k x
    rw [M.η_nat, A.act_η]

def comp (g : MAlgHom B C) (f : MAlgHom A B) : MAlgHom A C where
  toFun := g.toFun ∘ f.toFun
  map_act x := by
    rw [Function.comp_apply, f.map_act, g.map_act, M.map_comp]

theorem module_laws (G : Type u) [Monoid G] (A : MAlg (rightModMonad G))
    (a : A.carrier) (g₁ g₂ : G) :
    A.act (a, 1) = a ∧ A.act (A.act (a, g₁), g₂) = A.act (a, g₁ * g₂) :=
  ⟨A.act_η a, (A.act_μ ((a, g₁), g₂)).symm⟩

theorem free_lift (M : TypeMonad.{u}) (X : Type u) {A B : MAlg M}
    (p : MAlgHom A B) (hp : Function.Surjective p.toFun) (u : MAlgHom (freeAlg M X) B) :
    ∃ l : MAlgHom (freeAlg M X) A, ∀ x, p.toFun (l.toFun x) = u.toFun x := by
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  obtain ⟨l, hl⟩ := (free_bijective M X A).2 (fun x => s (u.toFun (M.η x)))
  have h : comp p l = u := by
    apply (free_bijective M X B).1
    funext x
    exact (congrArg p.toFun (congrFun hl x)).trans (hs _)
  exact ⟨l, fun x => congrArg (fun f => f.toFun x) h⟩

theorem bar_zero (A : MAlg M) {n : ℕ} (x : barObj A n) :
    barFace A 0 (barExtra A x) = x := by
  cases n <;> exact M.μ_η x

theorem bar_face (A : MAlg M) {n : ℕ} (i : Fin (n + 2)) (x : barObj A (n + 1)) :
    barFace A i.succ (barExtra A x) = barExtra A (barFace A i x) := by
  exact M.η_nat (barFace A i) x

theorem bar_degen (A : MAlg M) {n : ℕ} (j : Fin (n + 1)) (x : barObj A n) :
    barDegen A j.succ (barExtra A x) = barExtra A (barDegen A j x) := by
  exact M.η_nat (barDegen A j) x

end BarResolution

open BarResolution

theorem OMA.solution : type_of% @OMA.S_mo_97701.main := by
  refine ⟨free_bijective, free_lift, ?_, ?_, module_laws⟩
  · intro M R X i r hr A B p hp u
    obtain ⟨l, hl⟩ := free_lift M X p hp (comp u r)
    exact ⟨comp l i, fun x => (hl (i.toFun x)).trans (congrArg u.toFun (hr x))⟩
  · intro M A
    exact ⟨A.act_η, fun x => ⟨rfl, rfl, A.act_μ x⟩, bar_zero A, bar_face A, bar_degen A⟩
