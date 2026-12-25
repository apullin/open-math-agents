import OMAStatements.S_mo_353546

-- Problem: mo-353546
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory

variable {G : Type} [Group G]

-- The two axes commute before mapping. Composition in SingleObj reverses factors.
private theorem axes_commute (μ : SingleObj G × SingleObj G ⥤ SingleObj G) (x y : G) :
    let p := (SingleObj.star G, SingleObj.star G)
    Commute (μ.map ((x, 1) : p ⟶ p) : G) (μ.map ((1, y) : p ⟶ p) : G) := by
  intro p
  let f : p ⟶ p := (x, 1)
  let g : p ⟶ p := (1, y)
  have h : g ≫ f = f ≫ g := by
    change (x * 1, 1 * y) = (1 * x, y * 1)
    simp
  change μ.map g ≫ μ.map f = μ.map f ≫ μ.map g
  rw [← μ.map_comp, ← μ.map_comp, h]

private def arrowMul (comm : ∀ x y : G, x * y = y * x) :
    SingleObj G × SingleObj G ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map f := (f.1 : G) * (f.2 : G)
  map_id _ := one_mul (1 : G)
  map_comp f g := by
    change ((g.1 : G) * f.1) * (g.2 * f.2) = (g.1 * g.2) * (f.1 * f.2)
    rw [mul_assoc, ← mul_assoc (f.1 : G), comm f.1 g.2, mul_assoc, mul_assoc]

private def objectMul (G : Type) [Group G] : Discrete G × Discrete G ⥤ Discrete G where
  obj p := ⟨p.1.as * p.2.as⟩
  map f := Discrete.eqToHom (congrArg₂ (· * ·) (Discrete.eq_of_hom f.1) (Discrete.eq_of_hom f.2))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem OMA.solution : type_of% @OMA.S_mo_353546.main := by
  intro G _
  refine ⟨⟨?_, ?_⟩, objectMul G, fun _ _ => rfl⟩
  · rintro ⟨μ, a, b, h⟩ x y
    obtain ⟨u, rfl⟩ := (MulAut.conj a).surjective x
    obtain ⟨v, rfl⟩ := (MulAut.conj b).surjective y
    change Commute (a * u * a⁻¹) (b * v * b⁻¹)
    rw [← (h u).1, ← (h v).2]
    exact axes_commute μ u v
  · intro comm
    refine ⟨arrowMul comm, 1, 1, fun g => ?_⟩
    change g * 1 = 1 * g * 1⁻¹ ∧ 1 * g = 1 * g * 1⁻¹
    simp
