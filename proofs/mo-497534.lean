import OMAStatements.S_mo_497534

-- Problem: mo-497534
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory OMA.S_mo_497534

private theorem perm_end {n : ℕ} {l r : List (Fin n)} (p : l.Perm r) (S : Finset (Fin n)) :
    pathEnd S l = pathEnd S r := by
  induction p generalizing S with
  | nil => rfl
  | cons i _ ih => exact ih (insert i S)
  | swap j i t => exact congrArg (fun T => pathEnd T t) (Finset.insert_comm j i S)
  | trans _ _ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)

private theorem swap_suffix {C : Type} [Category.{0} C] {n : ℕ} (X : Finset (Fin n) → C)
    (f : ∀ (S : Finset (Fin n)) (i : Fin n), X S ⟶ X (insert i S))
    (S : Finset (Fin n)) (i j : Fin n) (t : List (Fin n))
    (sq : f S i ≫ f (insert i S) j ≫ eqToHom (congrArg X (Finset.insert_comm j i S)) =
      f S j ≫ f (insert j S) i)
    (h : pathEnd S (i :: j :: t) = pathEnd S (j :: i :: t)) :
    pathComp X f S (i :: j :: t) ≫ eqToHom (congrArg X h) =
      pathComp X f S (j :: i :: t) := by
  -- Move the endpoint identification across the suffix, then use the square.
  have nat := eqToHom_naturality (f := X) (g := fun T => X (pathEnd T t))
    (fun T => pathComp X f T t) (Finset.insert_comm j i S)
  have post := congrArg (fun u => u ≫ pathComp X f (insert i (insert j S)) t) sq
  simpa only [pathComp, pathEnd, Category.assoc, ← nat] using post

theorem OMA.solution : type_of% @OMA.S_mo_497534.main := by
  intro C inst n X f
  constructor
  · intro squares S l r h p
    induction p generalizing S with
    | nil => simp
    | @cons i l r p ih =>
      intro nd fresh
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
      have tail := ih (insert i S) h ht (by
        intro j hj
        rw [Finset.mem_insert]
        exact not_or.mpr ⟨fun e => hi (e ▸ hj), fresh j (List.mem_cons_of_mem i hj)⟩)
      simpa only [pathComp, pathEnd, Category.assoc] using
        congrArg (fun u => f S i ≫ u) tail
    | swap j i t =>
      intro nd fresh
      apply swap_suffix X f S i j t _ h
      apply squares
      · exact fresh i (by simp)
      · exact fresh j (by simp)
      · exact fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    | trans p q ih₁ ih₂ =>
      intro nd fresh
      have first := ih₁ S (perm_end p S) nd fresh
      have second := ih₂ S (perm_end q S) (p.nodup nd)
        (fun i hi => fresh i (p.mem_iff.mpr hi))
      rw [← first, Category.assoc, eqToHom_trans] at second
      exact second
  · intro paths S i j hi hj hij
    have face := paths S [i, j] [j, i] (Finset.insert_comm j i S)
      (List.Perm.swap j i []) (by simp [hij]) (by simp [hi, hj])
    simpa [pathComp, pathEnd] using face
