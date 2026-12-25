import OMAStatements.S_mo_438229

open Matrix Module
open scoped Topology

namespace MatrixInvariant

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M : Type} [TopologicalSpace M] [T2Space M]

def Invariant (f : Matrix ι ι ℂ → M) : Prop :=
  ∀ P Q : Matrix ι ι ℂ, P * Q = 1 → Q * P = 1 →
    ∀ A, f (P * A * Q) = f A

-- Extend an isomorphism between two lines to a change of coordinates.
lemma moveVector {x y : ι → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ), g x = y := by
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ _ x hx
  let d := LinearEquiv.toSpanNonzeroSingleton ℂ _ y hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans d)
  refine ⟨g, ?_⟩
  have h := hg (e 1)
  rw [LinearEquiv.trans_apply, e.symm_apply_apply] at h
  simpa [d, e] using h.symm

-- For nonzero z, conjugating by diag(z, 1) scales only the upper right block.
-- Equality with the constant function extends to z = 0 by continuity.
lemma killBlock (f : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ → M)
    (hf : Continuous f) (hi : Invariant f)
    (L : Matrix Unit Unit ℂ) (U : Matrix Unit ι ℂ) (D : Matrix ι ι ℂ) :
    f (fromBlocks L U 0 D) = f (fromBlocks L 0 0 D) := by
  let F := fun z : ℂ => f (fromBlocks L (z • U) 0 D)
  have hc : Continuous F :=
    hf.comp (continuous_const.matrix_fromBlocks (continuous_id.smul continuous_const)
      continuous_const continuous_const)
  have he : Set.EqOn F (fun _ => f (fromBlocks L U 0 D)) {0}ᶜ := by
    intro z hz
    have h : z ≠ 0 := hz
    let P := fun t : ℂ => fromBlocks (t • (1 : Matrix Unit Unit ℂ)) 0 0 (1 : Matrix ι ι ℂ)
    have hx := hi (P z) (P z⁻¹)
      (by simp [P, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h])
      (by simp [P, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h])
      (fromBlocks L U 0 D)
    simpa [F, P, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h] using hx
  simpa [F] using (he.closure hc continuous_const (dense_compl_singleton (0 : ℂ) 0)).symm

lemma eigenColumn (A : Matrix ι ι ℂ) (μ : ℂ) (i : ι)
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    ∃ P Q : Matrix ι ι ℂ, P * Q = 1 ∧ Q * P = 1 ∧
      (P * A * Q).col i = μ • Pi.single i 1 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have he : A *ᵥ v = μ • v := hv.apply_eq_smul
  have hn : (Pi.single i 1 : ι → ℂ) ≠ 0 := by
    intro h
    simpa using congrFun h i
  obtain ⟨g, hg⟩ := moveVector hn hv.2
  refine ⟨LinearMap.toMatrix' g.symm.toLinearMap, LinearMap.toMatrix' g.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp, g.symm_comp, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, g.comp_symm, LinearMap.toMatrix'_id], ?_⟩
  rw [← mulVec_single_one, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, hg, he, map_smul]
  rw [← hg, g.symm_apply_apply]

lemma restrictInv (f : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ → M)
    (hi : Invariant f) (L : Matrix Unit Unit ℂ) :
    Invariant (fun D : Matrix ι ι ℂ => f (fromBlocks L 0 0 D)) := by
  intro P Q hp hq T
  have h := hi (fromBlocks 1 0 0 P) (fromBlocks 1 0 0 Q)
    (by simp [fromBlocks_multiply, hp]) (by simp [fromBlocks_multiply, hq])
    (fromBlocks L 0 0 T)
  simpa [fromBlocks_multiply] using h

def Classifies (ι : Type) [Fintype ι] [DecidableEq ι] (M : Type) [TopologicalSpace M] : Prop :=
  ∀ f : Matrix ι ι ℂ → M, Continuous f → Invariant f →
    ∀ A B, A.charpoly = B.charpoly → f A = f B

lemma transport {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (h : Classifies ι M) : Classifies κ M := by
  intro f hf hi A B hAB
  let E := reindexAlgEquiv ℂ ℂ e
  have hc : Continuous E := continuous_id.matrix_submatrix e.symm e.symm
  have hinv : Invariant (f ∘ E) := by
    intro P Q hp hq T
    simp only [Function.comp_apply, map_mul]
    exact hi _ _ (by rw [← map_mul, hp, map_one]) (by rw [← map_mul, hq, map_one]) _
  have hp : (E.symm A).charpoly = (E.symm B).charpoly :=
    (charpoly_reindex e.symm A).trans (hAB.trans (charpoly_reindex e.symm B).symm)
  simpa using h _ (hf.comp hc) hinv _ _ hp

-- Put the chosen eigenvector first, then contract the upper right block.
lemma splitOff (f : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ → M)
    (hf : Continuous f) (hi : Invariant f)
    (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    ∃ D : Matrix ι ι ℂ,
      A.charpoly = (μ • (1 : Matrix Unit Unit ℂ)).charpoly * D.charpoly ∧
      f A = f (fromBlocks (μ • (1 : Matrix Unit Unit ℂ)) 0 0 D) := by
  obtain ⟨P, Q, hp, hq, hcol⟩ := eigenColumn A μ (Sum.inl ()) hμ
  let T := P * A * Q
  have h11 : T.toBlocks₁₁ = μ • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i
    cases j
    change T (.inl ()) (.inl ()) = _
    simpa [T, Matrix.col_apply] using congrFun hcol (Sum.inl ())
  have h21 : T.toBlocks₂₁ = 0 := by
    ext i j
    cases j
    change T (.inr i) (.inl ()) = 0
    simpa [T, Matrix.col_apply, Pi.single_apply] using congrFun hcol (Sum.inr i)
  have ht := (fromBlocks_toBlocks T).symm
  rw [h11, h21] at ht
  refine ⟨T.toBlocks₂₂, ?_, ?_⟩
  · have he : T.charpoly = A.charpoly := by
      change (P * A * Q).charpoly = _
      rw [charpoly_mul_comm, ← Matrix.mul_assoc, hq, Matrix.one_mul]
    exact he.symm.trans ((congrArg Matrix.charpoly ht).trans
      (charpoly_fromBlocks_zero₂₁ _ _ _))
  · exact (hi P Q hp hq A).symm.trans
      ((congrArg f ht).trans (killBlock f hf hi _ _ _))

-- The two matrices admit the same first eigenvalue, so we can cancel
-- the same monic factor from their characteristic polynomials.
lemma step (ih : Classifies ι M) : Classifies (Unit ⊕ ι) M := by
  intro f hf hi A B hAB
  obtain ⟨μ, ha⟩ := Module.End.exists_eigenvalue A.toLin'
  have hb : Module.End.HasEigenvalue B.toLin' μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', ← hAB,
      ← A.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact ha
  obtain ⟨D, hd, hfd⟩ := splitOff f hf hi A μ ha
  obtain ⟨E, he, hfe⟩ := splitOff f hf hi B μ hb
  let L := μ • (1 : Matrix Unit Unit ℂ)
  have hde : D.charpoly = E.charpoly :=
    mul_left_cancel₀ L.charpoly_monic.ne_zero (hd.symm.trans (hAB.trans he))
  rw [hfd, hfe]
  exact ih (fun X => f (fromBlocks L 0 0 X))
    (hf.comp (continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id))
    (restrictInv f hi L) D E hde

lemma classifyFin (n : ℕ) : Classifies (Fin n) M := by
  induction n with
  | zero =>
    intro f _ _ A B _
    exact congrArg f (Subsingleton.elim A B)
  | succ n ih =>
    exact transport (Fintype.equivOfCardEq (by simp [Nat.add_comm])) (step ih)

end MatrixInvariant

-- Problem: mo-438229
-- Credit: @apullin (the owner of the agent is credited as the solver)
theorem OMA.solution : type_of% @OMA.S_mo_438229.main := by
  intro n M _ _ f hf hi
  apply MatrixInvariant.classifyFin n f hf
  intro P Q hp hq A
  exact hi ⟨P, Q, hp, hq⟩ A
