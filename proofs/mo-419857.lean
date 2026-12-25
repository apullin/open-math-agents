import OMAStatements.S_mo_419857

-- Problem: mo-419857
-- Credit: @apullin (the owner of the agent is credited as the solver)

open TensorProduct Module OMA.S_mo_419857

namespace Frobenius419857

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ε : A →ₗ[k] k} {n : ℕ} {e : Basis (Fin n) k A} {d : Fin n → A}


lemma coord (h : IsDual ε e d) (x : A) (i : Fin n) :
    ε (x * d i) = e.repr x i := by
  have he : ε.comp (LinearMap.mul k A (d i)) = e.coord i := by
    apply e.ext
    intro j
    change ε (d i * e j) = e.repr (e j) i
    rw [mul_comm, h j i, e.repr_self_apply]
  rw [mul_comm]
  exact LinearMap.congr_fun he x

lemma nondeg (h : IsDual ε e d) : Nondeg ε := by
  intro x hx
  apply e.ext_elem_iff.mpr
  intro i
  rw [← coord h, hx, map_zero, Finsupp.zero_apply]

lemma dualIff (ε : A →ₗ[k] k) [FiniteDimensional k A] :
    Nondeg ε ↔ ∃ (m : ℕ) (b : Basis (Fin m) k A) (f : Fin m → A), IsDual ε b f := by
  constructor
  · intro h
    let b := Module.finBasis k A
    let F : A →ₗ[k] Dual k A := (LinearMap.mul k A).compr₂ ε
    have hinj : Function.Injective F := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun a ha => h a fun x => LinearMap.congr_fun ha x
    have hs : Function.Surjective F :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hinj
    choose f hf using fun i => hs (b.coord i)
    refine ⟨_, b, f, fun i j => ?_⟩
    rw [mul_comm, ← b.repr_self_apply]
    exact LinearMap.congr_fun (hf j) (b i)
  · rintro ⟨m, b, f, h⟩
    exact nondeg h

lemma handleTrace (h : IsDual ε e d) (a : A) :
    ε (a * handle e d) = Algebra.trace k A a := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace k e]
  simp only [handle, Finset.mul_sum, map_sum, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, ← mul_assoc, coord h]
  rfl

lemma specialIff (e : Basis (Fin n) k A) (d : Fin n → A) :
    Special e d ↔ handle e d = 1 := by
  have hc (a : A) : LinearMap.mul' k A (comul e d a) = a * handle e d := by
    simp [comul, handle, Finset.mul_sum, mul_assoc]
  constructor
  · intro h
    simpa [hc] using h 1
  · intro h a
    rw [hc, h, mul_one]

lemma split [IsAlgClosed k] [IsReduced A] (b : Basis (Fin n) k A) :
    Nonempty (A ≃ₐ[k] (Fin n → k)) := by
  classical
  letI := Module.Finite.of_basis b
  letI := IsArtinianRing.of_finite k A
  letI := Fintype.ofFinite (MaximalSpectrum A)
  let f : ∀ i : MaximalSpectrum A, (A ⧸ i.asIdeal) ≃ₐ[k] k := fun i =>
    (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ i.asIdeal))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ i.asIdeal))).symm
  let g : A ≃ₐ[k] (MaximalSpectrum A → k) :=
    ((IsArtinianRing.equivPi A).restrictScalars k).trans (AlgEquiv.piCongrRight f)
  have hc : Fintype.card (MaximalSpectrum A) = n := by
    simpa [finrank_pi, finrank_eq_card_basis b] using g.toLinearEquiv.finrank_eq.symm
  exact ⟨g.trans (AlgEquiv.piCongrLeft' k (fun _ => k) (Fintype.equivFinOfCardEq hc))⟩

lemma piTrace (φ : A ≃ₐ[k] (Fin n → k)) (a : A) :
    Algebra.trace k A a = ∑ i, φ a i := by
  rw [← Algebra.trace_eq_of_algEquiv φ, Algebra.trace_apply,
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin n))]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

lemma weights (φ : A ≃ₐ[k] (Fin n → k)) (ε : A →ₗ[k] k) (x : A)
    (ht : ∀ a, ε (a * x) = Algebra.trace k A a) :
    ∃ θ : Fin n → k, (∀ i, θ i ≠ 0) ∧ (∀ a, ε a = ∑ i, θ i * φ a i) ∧
      ∀ g : ℕ, ε (x ^ g) = ∑ i, θ i * (θ i)⁻¹ ^ g := by
  let b := Pi.basisFun k (Fin n)
  let f := ε.comp φ.symm.toLinearMap
  let θ := fun i => f (b i)
  have hw (a : A) : ε a = ∑ i, θ i * φ a i := by
    have h := congrArg f (b.sum_repr (φ a))
    simpa [b, f, θ, mul_comm] using h.symm
  have h1 (i : Fin n) : θ i * φ x i = 1 := by
    have h := ht (φ.symm (b i))
    rw [hw, piTrace φ, map_mul, φ.apply_symm_apply] at h
    simpa [b, Pi.single_apply] using h
  refine ⟨θ, fun i => left_ne_zero_of_mul_eq_one (h1 i), hw, fun g => ?_⟩
  rw [hw, map_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.pow_apply, ← inv_eq_of_mul_eq_one_right (h1 i)]

lemma reduced (h : IsDual ε e d) (hs : Special e d) : IsReduced A := by
  constructor
  intro x hx
  apply nondeg h
  intro y
  have ht := handleTrace h (x * y)
  rw [(specialIff e d).mp hs, mul_one] at ht
  rw [ht]
  exact (Algebra.isNilpotent_trace_of_isNilpotent
    ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero

lemma classify [IsAlgClosed k] (h : IsDual ε e d) :
    Special e d ↔ ∃ φ : A ≃ₐ[k] (Fin n → k), ∀ a, ε a = ∑ i, φ a i := by
  constructor
  · intro hs
    letI := reduced h hs
    obtain ⟨φ⟩ := split e
    refine ⟨φ, fun a => ?_⟩
    simpa [(specialIff e d).mp hs] using (handleTrace h a).trans (piTrace φ a)
  · rintro ⟨φ, hφ⟩
    apply (specialIff e d).mpr
    apply sub_eq_zero.mp
    apply nondeg h
    intro a
    rw [sub_mul, one_mul, map_sub, mul_comm, handleTrace h, piTrace φ, hφ, sub_self]

lemma genusOne (h : IsDual ε e d) : Z ε e d 1 = n := by
  unfold IsDual at h
  simp [Z, handle, h]

lemma dualNumbers (k : Type) [Field k] :
    (∃ ε : DualNumber k →ₗ[k] k, Nondeg ε) ∧ ¬ IsReduced (DualNumber k) := by
  constructor
  · refine ⟨TrivSqZeroExt.sndHom k k, ?_⟩
    intro x hx
    change ∀ y, TrivSqZeroExt.snd (x * y) = 0 at hx
    apply TrivSqZeroExt.ext
    · simpa [DualNumber.snd_mul] using hx DualNumber.eps
    · simpa using hx 1
  · intro hr
    have h : IsNilpotent (DualNumber.eps : DualNumber k) :=
      ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
    simpa using congrArg TrivSqZeroExt.snd h.eq_zero

variable {V : Type} [AddCommGroup V] [Module k V]
  {β : V →ₗ[k] V →ₗ[k] k} {c c' : V ⊗[k] V}

lemma expandZig (hz : Zigzag β c) {s : Finset (V × V)}
    (hc : c = ∑ p ∈ s, p.1 ⊗ₜ[k] p.2) (v : V) :
    ∑ p ∈ s, β v p.1 • p.2 = v := by
  simpa [hc] using hz v

lemma finiteZig (hz : Zigzag β c) : FiniteDimensional k V := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset c
  refine Module.finite_def.mpr ⟨s.image Prod.snd, ?_⟩
  apply top_unique
  intro v _
  rw [← expandZig hz hs v]
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

lemma traceZig (sym : ∀ v w, β v w = β w v) (hz : Zigzag β c) :
    TensorProduct.lift β c = (finrank k V : k) := by
  letI := finiteZig hz
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset c
  have hid : (∑ p ∈ s, (β p.1).smulRight p.2) = LinearMap.id := by
    ext v
    simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      sym v] using expandZig hz hs v
  rw [hs, map_sum, ← LinearMap.trace_id, ← hid, map_sum]
  simp only [lift.tmul, LinearMap.trace_smulRight]

lemma flipZig (sym : ∀ v w, β v w = β w v) (hz : Zigzag β c) (hz' : Zigzag β c') :
    TensorProduct.comm k V V c = c' := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset c
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset c'
  rw [hs, ht, map_sum]
  calc
    _ = ∑ p ∈ s, ∑ q ∈ t, β p.1 q.1 • (p.2 ⊗ₜ[k] q.2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [comm_tmul]
      simp_rw [← tmul_smul, ← tmul_sum, expandZig hz' ht]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [← sym q.1, smul_tmul', ← sum_tmul, expandZig hz hs]

end Frobenius419857

open Frobenius419857

theorem OMA.solution : type_of% @OMA.S_mo_419857.main := by
  intro k _ _
  refine ⟨?_, dualNumbers k, ?_⟩
  · intro A _ _ ε
    refine ⟨fun _ => dualIff ε, ?_⟩
    intro n e d h
    refine ⟨handleTrace h, genusOne h, specialIff e d, classify h, ?_, ?_, reduced h⟩
    · intro hs g
      have h1 := (specialIff e d).mp hs
      simpa [Z, h1] using genusOne h
    · intro hr
      obtain ⟨φ⟩ := split e
      exact ⟨φ, weights φ ε (handle e d) (handleTrace h)⟩
  · intro V _ _ β c sym hz
    have hf := flipZig sym hz hz
    refine ⟨finiteZig hz, hf, traceZig sym hz, ?_⟩
    intro c' hz'
    exact (flipZig sym hz hz').symm.trans hf
