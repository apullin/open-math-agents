import OMAStatements.S_mo_343931

-- Problem: mo-343931
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem commonLevel_equivalence {I : Type} [Preorder I]
    (lower : ∀ i j : I, ∃ k, k ≤ i ∧ k ≤ j)
    (F : I → Type) (pull : ∀ {i j : I}, j ≤ i → F i → F j)
    (comp : ∀ {i j k : I} (a : k ≤ j) (b : j ≤ i) (x : F i),
      pull a (pull b x) = pull (a.trans b) x)
    (R : ∀ i, F i → F i → Prop) (eqv : ∀ i, Equivalence (R i))
    (pres : ∀ {i j : I} (h : j ≤ i) {x y : F i}, R i x y → R j (pull h x) (pull h y)) :
    Equivalence (fun p q : Σ i, F i =>
      ∃ (k : I) (a : k ≤ p.1) (b : k ≤ q.1), R k (pull a p.2) (pull b q.2)) where
  refl p := ⟨p.1, le_rfl, le_rfl, (eqv _).refl _⟩
  symm := by
    rintro p q ⟨k, a, b, h⟩
    exact ⟨k, b, a, (eqv k).symm h⟩
  trans := by
    rintro p q r ⟨i, a, b, h⟩ ⟨j, c, d, h'⟩
    obtain ⟨k, u, v⟩ := lower i j
    refine ⟨k, u.trans a, v.trans d, ?_⟩
    have left := pres u h
    have right := pres v h'
    simp only [comp] at left right
    exact (eqv k).trans left right

theorem OMA.solution : type_of% @OMA.S_mo_343931.main := by
  constructor
  · intro I _ _ lower F pull _ comp R reflR symmR transR pres rel
    refine ⟨commonLevel_equivalence lower F pull comp R
      (fun i => ⟨reflR i, symmR i, transR i⟩) pres, ?_, ?_⟩
    · intro Y g respect compat
      refine ⟨Quotient.lift (fun p : Σ i, F i => g p.1 p.2) ?_, fun _ _ => rfl, ?_⟩
      · rintro p q ⟨k, a, b, h⟩
        exact (compat a p.2).symm.trans ((respect k h).trans (compat b q.2))
      · intro f hf
        funext q
        exact Quotient.inductionOn q fun p => hf p.1 p.2
    · intro reflect i x y
      constructor
      · rintro ⟨k, a, b, h⟩
        exact reflect a (x := x) (y := y) h
      · exact fun h => ⟨i, le_rfl, le_rfl, pres le_rfl h⟩
  · intro G A _ _ I K _ lower
    letI : Preorder I := Preorder.lift K
    exact commonLevel_equivalence (I := I) lower (fun i => K i →* A)
      (fun h χ => χ.comp (Subgroup.inclusion h))
      (by intros; rfl) (fun _ => Eq) (fun _ => ⟨Eq.refl, Eq.symm, Eq.trans⟩)
      (by intro i j h x y e; cases e; rfl)
