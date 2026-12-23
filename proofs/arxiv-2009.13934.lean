import OMAStatements.S_arxiv_2009_13934

-- Problem: arxiv-2009.13934
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2009_13934
open MvPolynomial hiding C

namespace SignQuotient
noncomputable section

abbrev x₀ : B := X 0
abbrev x₁ : B := X 1

abbrev Q : Subalgebra ℂ B :=
  Algebra.adjoin ℂ ({x₀ ^ 2, x₀ * x₁, x₁ ^ 2} : Set B)

lemma quad_le : Q ≤ C := by
  apply Algebra.adjoin_le
  rintro p hp g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;>
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [act, x₀, x₁]

lemma decompose (p : B) :
    ∃ a b c : B, a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧ p = a + (b * x₀ + c * x₁) := by
  have h₀ : x₀ ^ 2 ∈ Q := Algebra.subset_adjoin (by simp)
  have h₁ : x₀ * x₁ ∈ Q := Algebra.subset_adjoin (by simp)
  have h₂ : x₁ ^ 2 ∈ Q := Algebra.subset_adjoin (by simp)
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨_, 0, 0, Q.algebraMap_mem z, Q.zero_mem, Q.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hp
    obtain ⟨d,e,f,hd,he,hf,rfl⟩ := hq
    exact ⟨_, _, _, Q.add_mem ha hd, Q.add_mem hb he, Q.add_mem hc hf, by ring⟩
  | mul_X p i hp =>
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hp
    fin_cases i
    · refine ⟨_, a, 0, Q.add_mem (Q.mul_mem hb h₀) (Q.mul_mem hc h₁), ha, Q.zero_mem, ?_⟩
      simp [x₀]
      ring
    · refine ⟨_, 0, a, Q.add_mem (Q.mul_mem hb h₁) (Q.mul_mem hc h₂), Q.zero_mem, ha, ?_⟩
      simp [x₁]
      ring

lemma invariants : C = Q := by
  refine le_antisymm ?_ quad_le
  intro p hp
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := decompose p
  have h := hp (-1)
  rw [map_add, map_add, map_mul, map_mul, quad_le ha, quad_le hb, quad_le hc] at h
  have hn : -(b * x₀ + c * x₁) = b * x₀ + c * x₁ := by
    simpa [act, x₀, x₁, add_comm] using add_left_cancel h
  rwa [neg_eq_self.mp hn, add_zero]

lemma finite : Module.Finite C B := by
  let S : Set B := {1, x₀, x₁}
  apply Module.Finite.of_fg_top
  refine Submodule.fg_def.mpr ⟨S, by simp [S], eq_top_iff.mpr ?_⟩
  intro p _
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := decompose p
  have hm {u v : B} (hu : u ∈ Q) (hv : v ∈ S) : u * v ∈ Submodule.span C S :=
    (Submodule.span C S).smul_mem (⟨u, quad_le hu⟩ : C) (Submodule.subset_span hv)
  exact add_mem (by simpa using hm ha (show (1 : B) ∈ S by simp [S]))
    (add_mem (hm hb (by simp [S])) (hm hc (by simp [S])))

lemma normal : IsIntegrallyClosed C := by
  let f : FractionRing C →ₐ[C] FractionRing B :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId C (FractionRing B))
      (FaithfulSMul.algebraMap_injective C (FractionRing B))
  apply (isIntegrallyClosed_iff (FractionRing C)).mpr
  intro z hz
  obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp
    (inferInstance : IsIntegrallyClosed B) ((hz.map f).tower_top : IsIntegral B (f z))
  obtain ⟨⟨a,d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors C) z
  have he : b * (d.val : B) = (a : B) := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, hb]
    have h := congrArg f hd
    rw [map_mul, f.commutes, f.commutes] at h
    exact h
  have hmem : b ∈ C := by
    intro g
    have hn : (d.val : B) ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero d.property (Subtype.ext h)
    apply mul_right_cancel₀ hn
    conv_lhs => rhs; rw [← d.val.property g]
    rw [← map_mul, he, a.property g]
  refine ⟨⟨b,hmem⟩, f.injective ?_⟩
  exact (f.commutes ⟨b, hmem⟩).trans hb

lemma reflect_constant (p : B) : constantCoeff (act (-1) p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on <;> simp_all [act]

lemma syzygy (a b : C) (h : x₀ * x₁ * (a : B) + -(x₀ ^ 2) * (b : B) = 0) :
    ∃ t : B, (a : B) = x₀ * t ∧ constantCoeff t = 0 := by
  have h₀ : x₀ ≠ 0 := X_ne_zero _
  have he : x₁ * (a : B) = x₀ * (b : B) := by
    apply mul_left_cancel₀ h₀
    linear_combination h
  have hd : x₀ ∣ x₁ * (a : B) := ⟨_, he⟩
  obtain ⟨t, ht⟩ := (X_prime.dvd_or_dvd hd).resolve_left (by simp [x₁, X_dvd_X])
  refine ⟨t, ht, ?_⟩
  have hh := a.property (-1)
  rw [ht, map_mul, show act (-1) x₀ = -x₀ by simp [act, x₀], neg_mul, ← mul_neg] at hh
  have hh' := congrArg constantCoeff (mul_left_cancel₀ h₀ hh)
  rw [map_neg, reflect_constant] at hh'
  exact neg_eq_self.mp hh'

-- The equational criterion for flatness applied to (xy)·x + (-x²)·y = 0.
lemma not_flat : ¬ Module.Flat C B := by
  intro hf
  let u : C := ⟨x₀ * x₁, quad_le (Algebra.subset_adjoin (by simp))⟩
  let v : C := ⟨x₀ ^ 2, quad_le (Algebra.subset_adjoin (by simp))⟩
  let r : Fin 2 → C := ![u, -v]
  let s : Fin 2 → B := ![x₀, x₁]
  have hrel : ∑ i, r i • s i = 0 := by
    rw [Fin.sum_univ_two]
    change x₀ * x₁ * x₀ + -(x₀ ^ 2) * x₁ = 0
    ring
  obtain ⟨k, a, w, ha, hr⟩ := Module.Flat.iff_forall_isTrivialRelation.mp hf (f := r) (x := s) hrel
  have ht (j : Fin k) : ∃ t : B, (a 0 j : B) = x₀ * t ∧ constantCoeff t = 0 := by
    apply syzygy (a 0 j) (a 1 j)
    have h := hr j
    rw [Fin.sum_univ_two] at h
    exact congrArg (fun z : C => (z : B)) h
  choose t ht hz using ht
  have he : x₀ = ∑ j, (a 0 j : B) * w j := ha 0
  simp_rw [ht, mul_assoc, ← Finset.mul_sum] at he
  have ho : (1 : B) = ∑ j, t j * w j := by
    apply mul_left_cancel₀ (show x₀ ≠ 0 from X_ne_zero _)
    rwa [mul_one]
  have hc := congrArg constantCoeff ho
  simp [map_sum, hz] at hc

end
end SignQuotient

open SignQuotient

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_13934.main := by
  haveI : Module.Finite C B := SignQuotient.finite
  exact ⟨invariants, inferInstance, normal, inferInstance,
    Algebra.IsIntegral.comap_surjective C B, not_flat⟩
