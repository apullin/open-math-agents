import OMAStatements.S_mo_360304

-- Problem: mo-360304
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_360304 CategoryTheory

namespace SimplexProof

universe u v
variable (R : Type u) [CommRing R] {l m n : ℕ}

lemma simplex_ext {A : Type v} [CommRing A] {f g : AlgSimplex R n →+* A}
    (hC : ∀ r, f (constMap R n r) = g (constMap R n r))
    (hX : ∀ j, f (coord R n j) = g (coord R n j)) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext hC hX)

lemma sum_coord (n : ℕ) : ∑ j, coord R n j = 1 := by
  unfold coord
  rw [← map_sum, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (simplexIdeal R n)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

lemma map_const (φ : Fin (m + 1) → Fin (n + 1)) (r : R) :
    simplexMap R φ (constMap R n r) = constMap R m r := by
  simp [simplexMap, constMap]

lemma map_coord (φ : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    simplexMap R φ (coord R n j) = ∑ i with φ i = j, coord R m i := by
  simp [simplexMap, coord]

lemma simplex_id (n : ℕ) :
    simplexMap R (id : Fin (n + 1) → Fin (n + 1)) = RingHom.id (AlgSimplex R n) := by
  apply simplex_ext R
  · intro r; exact map_const R id r
  · intro j; simp [map_coord, Finset.sum_filter]

lemma simplex_comp (φ : Fin (l + 1) → Fin (m + 1)) (ψ : Fin (m + 1) → Fin (n + 1)) :
    simplexMap R (ψ ∘ φ) = (simplexMap R φ).comp (simplexMap R ψ) := by
  apply simplex_ext R
  · intro r; simp only [RingHom.comp_apply, map_const]
  · intro j
    simp only [RingHom.comp_apply, map_coord, map_sum, Finset.sum_fiberwise_eq_sum_filter]
    simp [Function.comp_def]

lemma sections (k : Fin (n + 1)) :
    (faceMap R k.castSucc).comp (degenMap R k) = RingHom.id (AlgSimplex R n) ∧
    (faceMap R k.succ).comp (degenMap R k) = RingHom.id (AlgSimplex R n) := by
  have h : k.predAbove ∘ k.succ.succAbove = id := by
    funext i
    rcases le_or_gt i k with hi | hi
    · exact (congrArg k.predAbove (Fin.succAbove_succ_of_le k i hi)).trans
        (Fin.predAbove_castSucc_of_le k i hi)
    · exact (congrArg k.predAbove (Fin.succAbove_succ_of_lt k i hi)).trans
        (Fin.predAbove_succ_of_le k i hi.le)
  unfold faceMap degenMap
  rw [← simplex_comp, ← simplex_comp, h, show k.predAbove ∘ k.castSucc.succAbove = id
    from funext (Fin.predAbove_succAbove k), simplex_id]
  exact ⟨rfl, rfl⟩

lemma vertex_const (n : ℕ) (r : R) : vertex0 R n (constMap R n r) = r := by
  simp [vertex0, constMap]

lemma vertex_coord (j : Fin (n + 1)) :
    vertex0 R n (coord R n j) = if j = 0 then 1 else 0 := by
  simp [vertex0, coord]

lemma retract (n : ℕ) : (vertex0 R n).comp (constMap R n) = RingHom.id R :=
  RingHom.ext (vertex_const R n)

lemma endpoints (n : ℕ) :
    (Polynomial.evalRingHom 0).comp (contractH R n) = (constMap R n).comp (vertex0 R n) ∧
    (Polynomial.evalRingHom 1).comp (contractH R n) = RingHom.id (AlgSimplex R n) ∧
    (vertex0 R n).comp (constMap R n) = RingHom.id R := by
  refine ⟨simplex_ext R ?_ ?_, simplex_ext R ?_ ?_, retract R n⟩
  · intro r; simp [contractH, vertex0, constMap]
  · intro j; rw [RingHom.comp_apply, RingHom.comp_apply, vertex_coord]
    by_cases h : j = 0 <;> simp [contractH, coord, h]
  · intro r; simp [contractH, constMap]
  · intro j; by_cases h : j = 0 <;> simp [contractH, coord, h]

lemma invariance (n : ℕ) (E : CommRingCat.{u} ⥤ Type v)
    (h : ∀ S : CommRingCat.{u}, E.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : S))) =
      E.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : S)))) :
    E.map (CommRingCat.ofHom (constMap R n)) ≫ E.map (CommRingCat.ofHom (vertex0 R n)) =
      𝟙 (E.obj (CommRingCat.of R)) ∧
    E.map (CommRingCat.ofHom (vertex0 R n)) ≫ E.map (CommRingCat.ofHom (constMap R n)) =
      𝟙 (E.obj (CommRingCat.of (AlgSimplex R n))) := by
  obtain ⟨h0, h1, hv⟩ := endpoints R n
  constructor
  · rw [← E.map_comp, ← CommRingCat.ofHom_comp, hv, CommRingCat.ofHom_id, E.map_id]
  · have aux (S : CommRingCat.{u}) (f : S →+* Polynomial S) :
        E.map (CommRingCat.ofHom ((Polynomial.evalRingHom (0 : S)).comp f)) =
        E.map (CommRingCat.ofHom ((Polynomial.evalRingHom (1 : S)).comp f)) := by
      let F : S ⟶ CommRingCat.of (Polynomial S) := CommRingCat.ofHom f
      exact (E.map_comp F (CommRingCat.ofHom (Polynomial.evalRingHom (0 : S)))).trans
        ((congrArg (fun g => E.map F ≫ g) (h S)).trans
          (E.map_comp F (CommRingCat.ofHom (Polynomial.evalRingHom (1 : S)))).symm)
    rw [← E.map_comp, ← CommRingCat.ofHom_comp, ← h0]
    refine (aux (CommRingCat.of (AlgSimplex R n)) (contractH R n)).trans ?_
    rw [h1, CommRingCat.ofHom_id, E.map_id]

lemma point : coord R 0 0 = 1 := by
  simpa using sum_coord R 0

lemma interval : coord R 1 0 + coord R 1 1 = 1 := by
  simpa [Fin.sum_univ_two] using sum_coord R 1

noncomputable def param : AlgSimplex R 1 →+* Polynomial R :=
  Ideal.Quotient.lift (simplexIdeal R 1)
    (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 =>
      if i = 0 then 1 - Polynomial.X else Polynomial.X)) (by
        intro p hp
        unfold simplexIdeal at hp
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        rw [map_mul, map_sub, map_sum, map_one]
        simp [Fin.sum_univ_two])

lemma param_const (r : R) : param R (constMap R 1 r) = Polynomial.C r := by
  simp [param, constMap]

lemma param_coord (j : Fin 2) : param R (coord R 1 j) =
    if j = 0 then 1 - Polynomial.X else Polynomial.X := by
  simp [param, coord]

noncomputable def invParam : Polynomial R →+* AlgSimplex R 1 :=
  Polynomial.eval₂RingHom (constMap R 1) (coord R 1 1)

lemma inv_C (r : R) : invParam R (Polynomial.C r) = constMap R 1 r := by
  simp [invParam]

lemma inv_X : invParam R Polynomial.X = coord R 1 1 := by
  simp [invParam]

lemma param_inv : (param R).comp (invParam R) = RingHom.id (Polynomial R) := by
  apply Polynomial.ringHom_ext
  · intro r; simp [inv_C, param_const]
  · simp [inv_X, param_coord]

lemma inv_param : (invParam R).comp (param R) = RingHom.id (AlgSimplex R 1) := by
  apply simplex_ext R
  · intro r; simp [param_const, inv_C]
  · intro i
    fin_cases i <;> simp [param_coord, inv_X, sub_eq_iff_eq_add, interval R]

lemma face_zero :
    (vertex0 R 0).comp (faceMap R 0) = (Polynomial.evalRingHom 1).comp (param R) := by
  apply simplex_ext R
  · intro r; simp [faceMap, map_const, vertex_const, param_const]
  · intro j
    fin_cases j <;> simp [faceMap, map_coord, Finset.sum_filter, param_coord, vertex_coord,
      show (0 : Fin 2).succAbove 0 = 1 by decide]

lemma face_one :
    (vertex0 R 0).comp (faceMap R 1) = (Polynomial.evalRingHom 0).comp (param R) := by
  apply simplex_ext R
  · intro r; simp [faceMap, map_const, vertex_const, param_const]
  · intro j
    fin_cases j <;> simp [faceMap, map_coord, Finset.sum_filter, param_coord, vertex_coord,
      show (1 : Fin 2).succAbove 0 = 0 by decide]

lemma lowDim :
    ∃ (e0 : AlgSimplex R 0 ≃+* R) (e1 : AlgSimplex R 1 ≃+* Polynomial R),
      e0 (coord R 0 0) = 1 ∧ e1 (coord R 1 0) = 1 - Polynomial.X ∧
      e1 (coord R 1 1) = Polynomial.X ∧
      (∀ x : AlgSimplex R 1, e0 (faceMap R 0 x) = (e1 x).eval 1) ∧
      (∀ x : AlgSimplex R 1, e0 (faceMap R 1 x) = (e1 x).eval 0) := by
  have hv : (constMap R 0).comp (vertex0 R 0) = RingHom.id (AlgSimplex R 0) := by
    apply simplex_ext R
    · intro r; simp [vertex_const]
    · intro i; rw [Fin.eq_zero i, point R]; simp
  refine ⟨RingEquiv.ofRingHom _ _ (retract R 0) hv,
    RingEquiv.ofRingHom _ _ (param_inv R) (inv_param R), ?_, ?_, ?_,
    DFunLike.congr_fun (face_zero R), DFunLike.congr_fun (face_one R)⟩
  · rw [point R, map_one]
  · change param R (coord R 1 0) = _
    simp [param_coord]
  · change param R (coord R 1 1) = _
    simp [param_coord]

end SimplexProof

open SimplexProof

theorem OMA.solution : type_of% @OMA.S_mo_360304.main := by
  exact ⟨simplex_id, fun R _ _ _ _ φ ψ => simplex_comp R φ ψ,
    fun R _ _ k => sections R k, lowDim, endpoints, invariance⟩
