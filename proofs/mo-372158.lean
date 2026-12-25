import OMAStatements.S_mo_372158

-- Problem: mo-372158
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory OMA.S_mo_372158

namespace OrbitFamily

-- Send each single object to the chosen representative of its orbit.
theorem orbit_decomposition (C : Type) [Groupoid.{0} C] :
    Nonempty ((Σ o : Quotient (isIsomorphicSetoid C), SingleObj (Aut o.out)) ≌ C) := by
  let F : ∀ o : Quotient (isIsomorphicSetoid C), SingleObj (Aut o.out) ⥤ C :=
    fun o => {
      obj := fun _ => o.out
      map := fun f => (show Aut o.out from f).hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let G := CategoryTheory.Sigma.desc F
  haveI : G.Faithful := by
    constructor
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨f⟩ ⟨g⟩ h
    have e : (f : Aut i.out) = (g : Aut i.out) := Aut.ext h
    cases e
    rfl
  -- An arrow between representatives identifies their orbits, since every arrow is invertible.
  haveI : G.Full := by
    constructor
    rintro ⟨i, x⟩ ⟨j, y⟩ f
    change i.out ⟶ j.out at f
    have e : i = j := i.out_eq.symm.trans
      ((Quotient.sound (s := isIsomorphicSetoid C) ⟨asIso f⟩).trans j.out_eq)
    subst j
    exact ⟨CategoryTheory.Sigma.SigmaHom.mk
      (C := fun o : Quotient (isIsomorphicSetoid C) => SingleObj (Aut o.out))
      (i := i) (X := x) (Y := y) (asIso f), rfl⟩
  haveI : G.EssSurj := by
    constructor
    intro X
    let i := Quotient.mk (isIsomorphicSetoid C) X
    exact ⟨⟨i, SingleObj.star _⟩, Quotient.exact i.out_eq⟩
  haveI : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

theorem smooth_family :
    IsOpen {q : ℝ × ℝ | 1 + q.1 * q.2 ≠ 0} ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ => q.2.1 + q.2.2 + q.1 * q.2.1 * q.2.2) Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => -q.2 / (1 + q.1 * q.2))
      {q : ℝ × ℝ | 1 + q.1 * q.2 ≠ 0} := by
  refine ⟨isOpen_ne_fun (by fun_prop) (by fun_prop), by fun_prop, ?_⟩
  exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun _ h => h)

theorem zero_fibre : Nonempty (Aut (Pt.mk 0) ≃* Multiplicative ℝ) := by
  refine ⟨{
    toFun := fun f => Multiplicative.ofAdd f.hom.val
    invFun := fun a => asIso (X := Pt.mk 0) (Y := Pt.mk 0) ⟨a.toAdd, rfl, by simp⟩
    left_inv := fun f => Aut.ext rfl
    right_inv := fun _ => rfl
    map_mul' := ?_ }⟩
  intro f g
  apply Multiplicative.toAdd.injective
  change g.hom.val + f.hom.val + 0 * g.hom.val * f.hom.val = f.hom.val + g.hom.val
  ring

theorem unit_fibre (t : ℝ) (ht : t ≠ 0) : Nonempty (Aut (Pt.mk t) ≃* ℝˣ) := by
  have cancel (u : ℝˣ) : 1 + t * (((u : ℝ) - 1) / t) = (u : ℝ) := by
    field_simp
    ring
  refine ⟨{
    toFun := fun f => Units.mk0 (1 + t * f.hom.val) f.hom.property.2
    invFun := fun u => asIso (X := Pt.mk t) (Y := Pt.mk t)
      ⟨((u : ℝ) - 1) / t, rfl, by change 1 + t * _ ≠ 0; rw [cancel]; exact u.ne_zero⟩
    left_inv := ?_
    right_inv := fun u => Units.ext (cancel u)
    map_mul' := ?_ }⟩
  · intro f
    apply Aut.ext
    apply Subtype.ext
    change ((1 + t * f.hom.val) - 1) / t = f.hom.val
    field_simp
    ring
  · intro f g
    apply Units.ext
    change 1 + t * (g.hom.val + f.hom.val + t * g.hom.val * f.hom.val) =
      (1 + t * f.hom.val) * (1 + t * g.hom.val)
    ring

-- The image of minus one would be a nonzero real whose double vanishes.
theorem no_units_equiv (e : ℝˣ ≃* Multiplicative ℝ) : False := by
  have h : e (-1) * e (-1) = 1 := by rw [← map_mul]; simp
  have k : (e (-1)).toAdd + (e (-1)).toAdd = 0 := congrArg Multiplicative.toAdd h
  have he : e (-1) = 1 := Multiplicative.toAdd.injective (show (e (-1)).toAdd = 0 by linarith)
  have hu : (-1 : ℝˣ) = 1 := e.injective (he.trans (map_one e).symm)
  have := congrArg (fun x : ℝˣ => (x : ℝ)) hu
  norm_num at this

end OrbitFamily

open OrbitFamily

theorem OMA.solution : type_of% @OMA.S_mo_372158.main := by
  refine ⟨orbit_decomposition, ?_, smooth_family, zero_fibre, unit_fibre, ?_⟩
  · intro C D _ _ e X
    exact ⟨e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful X⟩
  · intro D _ h
    refine ⟨fun e => ?_⟩
    let liftAut := e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful
    obtain ⟨a⟩ := zero_fibre
    obtain ⟨b⟩ := unit_fibre 1 one_ne_zero
    obtain ⟨c⟩ := h (e.functor.obj (Pt.mk 1)) (e.functor.obj (Pt.mk 0))
    exact no_units_equiv
      ((((b.symm.trans (liftAut (Pt.mk 1))).trans c).trans (liftAut (Pt.mk 0)).symm).trans a)

