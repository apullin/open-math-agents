import OMAStatements.S_arxiv_2103_06223

-- Problem: arxiv-2103.06223
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2103_06223

namespace ResolutionLemmas

variable {R M N W : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]

lemma pullback_eq (Q : Submodule R N) (S : Submodule R W)
    (τ : M →ₗ[R] N) (π : N →ₗ[R] W)
    (h : Q.map π = S ⊓ LinearMap.range π) (hinj : Function.Injective π) :
    Q.comap τ = S.comap (π.comp τ) := by
  ext x
  change τ x ∈ Q ↔ π (τ x) ∈ S
  constructor
  · intro hx
    have hm : π (τ x) ∈ Q.map π := ⟨τ x, hx, rfl⟩
    rw [h] at hm
    exact hm.1
  · intro hx
    have hm : π (τ x) ∈ Q.map π := by
      rw [h]
      exact ⟨hx, τ x, rfl⟩
    obtain ⟨y, hy, he⟩ := hm
    exact hinj he ▸ hy

lemma quotient_of_comap (p : M →ₗ[R] N) (hp : Function.Surjective p)
    (D : Submodule R N) (C : Submodule R M) (h : C = D.comap p) :
    Nonempty ((M ⧸ C) ≃ₗ[R] N ⧸ D) := by
  have hk : C = LinearMap.ker (D.mkQ.comp p) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, h]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    ((D.mkQ.comp p).quotKerEquivOfSurjective (D.mkQ_surjective.comp hp))⟩

end ResolutionLemmas

open ResolutionLemmas

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06223.main := by
  unfold MainClaim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R M ι _ _ _ N₁ N₂ W _ _ _ _ _ _ Q₁ Q₂ QW τ₁ τ₂ π₁ π₂ hc h₁ i₁ h₂ i₂
    have eq₁ := fun j => pullback_eq (Q₁ j) (QW j) (τ₁ j) (π₁ j) (h₁ j) (i₁ j)
    have eq₂ := fun j => pullback_eq (Q₂ j) (QW j) (τ₂ j) (π₂ j) (h₂ j) (i₂ j)
    refine ⟨iInf_congr fun j => ?_, iInf_congr eq₁⟩
    rw [eq₁ j, eq₂ j, hc j]
  · intro i j d t s
    omega
  · intro R A Corr V _ _ _ _ _ deg d t w Φ i j a e act hmul he ht hw hact y hy
    refine ⟨hmul e y he hy.1, ?_⟩
    -- Check left multiplication on each eligible range before taking the supremum.
    let S (k : ℤ) := ⨆ (θ : Corr) (_ : d - w θ ≤ (k + d - t θ) / 2),
      LinearMap.range (Φ θ)
    have h : S i ≤ (S (i + 2 * j)).comap (LinearMap.mulLeft R e) := by
      refine iSup_le fun θ => iSup_le fun hθ => ?_
      rintro _ ⟨x, rfl⟩
      change e * Φ θ x ∈ S (i + 2 * j)
      rw [hact]
      have hshift : d - w (act θ) ≤ (i + 2 * j + d - t (act θ)) / 2 := by
        rw [ht, hw]
        omega
      exact Submodule.mem_iSup_of_mem (act θ)
        (Submodule.mem_iSup_of_mem hshift (LinearMap.mem_range_self (Φ (act θ)) x))
    exact h hy.2
  · intro R M N E _ _ _ _ _ _ _ f P T E₀
    let p : ↥(P.prod E₀) →ₗ[R] ↥P :=
      ((LinearMap.fst R M E).comp (P.prod E₀).subtype).codRestrict P fun x => x.property.1
    have hp : Function.Surjective p := fun x =>
      ⟨⟨(x.val, 0), x.property, E₀.zero_mem⟩, rfl⟩
    unfold ikQuot
    refine quotient_of_comap p hp _ _ ?_
    ext x
    change ((x.val.1 ∈ T ∧ x.val.2 ∈ E₀) ∧ f x.val.1 = 0) ↔
      x.val.1 ∈ T ∧ f x.val.1 = 0
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, x.property.2⟩, h.2⟩⟩
  · intro ι _ _ d c s
    constructor
    · intro k
      have hk : 2 * d k - c k ≤ s :=
        Finset.le_sup' (fun l => 2 * d l - c l) (Finset.mem_univ k)
      omega
    · simp [s, Finset.sup'_le_iff, sub_nonpos]
