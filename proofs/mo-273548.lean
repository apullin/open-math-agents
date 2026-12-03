import OMAStatements.S_mo_273548

-- Problem: mo-273548
-- Credit: @apullin
--
-- Two nonzero radical squares give a linear relation on modules over the tensor
-- product. A finite list of indecomposables bounds the length needed to reach
-- zero in that relation. Quotients of sums of two principal left ideals
-- realize nilpotent shifts of arbitrary length, contradicting this bound.

open CategoryTheory CategoryTheory.Limits OMA.S_mo_273548
open scoped ModuleCat.Algebra

namespace Mo273548

universe u v

section Reach
variable {R : Type*} [Ring R] (p s q t : R)
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Reach zero in n steps through the linear relation given by p, s, q, t. -/
def Reach : ℕ → M → Prop
  | 0, z => z = 0
  | n + 1, z => ∃ x y : M, t • x = z ∧ p • x = s • y ∧ Reach n (q • y)

theorem reach_zero (n : ℕ) : Reach p s q t n (0 : M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ⟨0, 0, smul_zero _, (smul_zero _).trans (smul_zero _).symm,
      by simpa only [smul_zero] using ih⟩

theorem reach_mono_step (n : ℕ) : ∀ z : M, Reach p s q t n z → Reach p s q t (n+1) z := by
  induction n with
  | zero => rintro z (rfl : z = 0); exact reach_zero _ _ _ _ _
  | succ n ih =>
    rintro z ⟨x, y, hx, hy, hz⟩
    exact ⟨x, y, hx, hy, ih _ hz⟩

theorem reach_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (n : ℕ)
    {z : M} (h : Reach p s q t n z) : Reach p s q t n (f z) := by
  induction n generalizing z with
  | zero =>
    change z = 0 at h
    simp only [Reach, h, map_zero]
  | succ n ih =>
    obtain ⟨x, y, hx, hy, hz⟩ := h
    refine ⟨f x, f y, ?_, ?_, ?_⟩
    · simpa only [map_smul] using congrArg f hx
    · simpa only [map_smul] using congrArg f hy
    · simpa only [map_smul] using ih hz

theorem reach_pair {N : Type*} [AddCommGroup N] [Module R N] (n : ℕ) {z : M} {w : N}
    (hz : Reach p s q t n z) (hw : Reach p s q t n w) : Reach p s q t n (z,w) := by
  induction n generalizing z w with
  | zero => exact Prod.ext hz hw
  | succ n ih =>
    obtain ⟨x, y, hx, hy, h⟩ := hz
    obtain ⟨x', y', hx', hy', h'⟩ := hw
    exact ⟨(x,x'), (y,y'), Prod.ext hx hx', Prod.ext hy hy', ih h h'⟩

def Stable (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∀ z : M, Reach p s q t (n+1) z → Reach p s q t n z

theorem stable_mono {n m : ℕ} (h : n ≤ m) (hs : Stable p s q t M n) : Stable p s q t M m := by
  induction m, h using Nat.le_induction with
  | base => exact hs
  | succ m _ ih =>
    rintro z ⟨x, y, hx, hy, hz⟩
    exact ⟨x, y, hx, hy, ih _ hz⟩

theorem stable_prod {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (hM : Stable p s q t M n) (hN : Stable p s q t N n) : Stable p s q t (M × N) n := by
  intro z hz
  exact reach_pair p s q t n
    (hM z.1 (reach_map p s q t (LinearMap.fst R M N) _ hz))
    (hN z.2 (reach_map p s q t (LinearMap.snd R M N) _ hz))

theorem stable_of_equiv {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ)
    (hN : Stable p s q t N n) : Stable p s q t M n := by
  intro z hz
  simpa using reach_map p s q t e.symm.toLinearMap n
    (hN (e z) (reach_map p s q t e.toLinearMap _ hz))

variable {K : Type*} [Field K] [Module K M] [SMulCommClass R K M]

def reachSpace : ℕ → Submodule K M
  | 0 => ⊥
  | n + 1 =>
    { carrier := {z | ∃ x y : M, t • x = z ∧ p • x = s • y ∧ q • y ∈ reachSpace n}
      zero_mem' := ⟨0, 0, smul_zero _, by simp, by simp⟩
      add_mem' := by
        rintro z w ⟨x, y, hx, hy, hz⟩ ⟨x', y', hx', hy', hw⟩
        exact ⟨x+x', y+y', by simp [smul_add, hx, hx'], by simp [smul_add, hy, hy'],
          by rw [smul_add]; exact (reachSpace n).add_mem hz hw⟩
      smul_mem' := by
        rintro k z ⟨x, y, hx, hy, hz⟩
        exact ⟨k • x, k • y, by rw [smul_comm, hx], by rw [smul_comm, hy, smul_comm s],
          by rw [smul_comm]; exact (reachSpace n).smul_mem k hz⟩ }

@[simp] theorem mem_reachSpace (n : ℕ) (z : M) :
    z ∈ reachSpace (K := K) p s q t n ↔ Reach p s q t n z := by
  induction n generalizing z with
  | zero => exact Submodule.mem_bot K
  | succ n ih =>
    change (∃ x y : M, t • x = z ∧ p • x = s • y ∧ q • y ∈ reachSpace p s q t n)
      ↔ (∃ x y : M, t • x = z ∧ p • x = s • y ∧ Reach p s q t n (q • y))
    simp only [ih]

theorem exists_stable [Module.Finite K M] : ∃ n, Stable p s q t M n := by
  let f : ℕ →o Submodule K M :=
    ⟨reachSpace p s q t, monotone_nat_of_le_succ fun n z hz =>
      (mem_reachSpace (K := K) p s q t _ _).2
        (reach_mono_step p s q t n z ((mem_reachSpace (K := K) p s q t _ _).1 hz))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian K M) f
  refine ⟨n, fun z hz => (mem_reachSpace (K := K) p s q t n z).1 ?_⟩
  change z ∈ f n
  rw [hn (n+1) (Nat.le_succ _)]
  exact (mem_reachSpace (K := K) p s q t _ _).2 hz

end Reach

section Uniform
variable {K : Type u} {R : Type v} [Field K] [Ring R]
variable [alg : Algebra K R] [rFin : Module.Finite K R]
include alg rFin
variable (p s q t : R)

theorem stable_of_indecomposable {n : ℕ}
    (h : ∀ M : ModuleCat.{v} R, Module.Finite R M → Indecomposable M → Stable p s q t M n)
    (M : ModuleCat.{v} R) (hM : Module.Finite R M) : Stable p s q t M n := by
  classical
  let f (M : ModuleCat.{v} R) := Module.finrank K M
  suffices aux : ∀ d (M : ModuleCat.{v} R), f M = d → Module.Finite R M → Stable p s q t M n
    from aux (f M) M rfl hM
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro X hd hX
    by_cases hZ : IsZero X
    · intro z _
      have : Subsingleton X := ModuleCat.isZero_iff_subsingleton.mp hZ
      rw [Subsingleton.elim z 0]
      exact reach_zero p s q t n
    by_cases hi : Indecomposable X
    · exact h X hX hi
    have hdecomp : ¬ ∀ Y Z : ModuleCat.{v} R, (X ≅ Y ⊞ Z) → IsZero Y ∨ IsZero Z :=
      fun hc => hi ⟨hZ, hc⟩
    push Not at hdecomp
    obtain ⟨Y, Z, e, hY, hZ'⟩ := hdecomp
    let E : X ≃ₗ[R] (Y × Z) := (e.trans (ModuleCat.biprodIsoProd Y Z)).toLinearEquiv
    have : Module.Finite R (Y × Z) := Module.Finite.of_surjective E.toLinearMap E.surjective
    have : Module.Finite R Y :=
      Module.Finite.of_surjective (LinearMap.fst R Y Z) (fun y => ⟨(y,0), rfl⟩)
    have : Module.Finite R Z :=
      Module.Finite.of_surjective (LinearMap.snd R Y Z) (fun z => ⟨(0,z), rfl⟩)
    have : Module.Finite K Y := Module.Finite.trans R Y
    have : Module.Finite K Z := Module.Finite.trans R Z
    have eq : d = f Y + f Z := by
      rw [← hd]
      exact (E.restrictScalars K).finrank_eq.trans Module.finrank_prod
    have hp (S : ModuleCat.{v} R) [Module.Finite K S] (hs : ¬ IsZero S) : 0 < f S :=
      Module.finrank_pos_iff.mpr (not_subsingleton_iff_nontrivial.mp
        (fun H => hs (ModuleCat.isZero_iff_subsingleton.mpr H)))
    have a := hp Y hY
    have b := hp Z hZ'
    exact stable_of_equiv p s q t E n
      (stable_prod p s q t (ih (f Y) (by omega) Y rfl inferInstance)
        (ih (f Z) (by omega) Z rfl inferInstance))

theorem uniform_stable (h : HasFiniteRepresentationType R) :
    ∃ n, ∀ (M : ModuleCat.{v} R), Module.Finite R M → Stable p s q t M n := by
  classical
  obtain ⟨n, reps, hf, hr⟩ := h
  have hs (i : Fin n) : ∃ d, Stable p s q t (reps i) d := by
    have : Module.Finite R (reps i) := (hf i).1
    have : Module.Finite K (reps i) := Module.Finite.trans R _
    exact exists_stable (K := K) p s q t
  choose d hd using hs
  refine ⟨Finset.univ.sup d, stable_of_indecomposable (K := K) p s q t ?_⟩
  intro M hM hI
  obtain ⟨i, ⟨e⟩⟩ := hr M hM hI
  exact stable_of_equiv p s q t e.toLinearEquiv _ <|
    stable_mono p s q t (Finset.le_sup (f := d) (Finset.mem_univ i)) (hd i)

end Uniform
end Mo273548

open OMA.S_mo_273548
open scoped TensorProduct

namespace Mo273548

/-- Algebraic data for a linear relation with arbitrarily long chains. -/
structure RelationData (K R : Type*) [Field K] [Ring R] [Algebra K R] where
  x : R
  y : R
  p : R
  s : R
  q : R
  t : R
  U : R →ₗ[K] K
  W : R →ₗ[K] K
  joinU : p * x = s * y
  joinW : t * x = q * y
  detect : W (t * x) = 1
  zeroU (r : R) : U (r * (t * x)) = 0
  zeroW (r : R) : W (r * (p * x)) = 0
  left (r : R) : U (p * (r * x)) = W (t * (r * x)) ∧
    U (s * (r * x)) = 0 ∧ W (q * (r * x)) = 0
  right (r : R) : U (p * (r * y)) = 0 ∧ W (t * (r * y)) = 0 ∧
    U (s * (r * y)) = W (q * (r * y))

theorem radical_product_dual {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (h : ¬ RadicalSquareZero A) :
    ∃ a ∈ Ring.jacobson A, ∃ c ∈ Ring.jacobson A, ∃ f : A →ₗ[K] K,
      f (a * c) = 1 ∧ ∀ z ∈ (Ring.jacobson A * (Ring.jacobson A * Ring.jacobson A)), f z = 0 := by
  let J := Ring.jacobson A
  have : IsNoetherian A A := isNoetherian_of_tower K (inferInstance : IsNoetherian K A)
  have hn : ¬ ∀ a ∈ J, ∀ c ∈ J, a * c ∈ (J * (J * J)) := by
    intro H
    have hle : J * J ≤ J * (J * J) := Ideal.mul_le.mpr H
    have hz : J * J = ⊥ := by
      apply Submodule.FG.eq_bot_of_le_jacobson_smul (IsNoetherian.noetherian (J * J))
      exact hle
    apply h
    intro a ha c hc
    have : a * c ∈ J * J := Ideal.mul_mem_mul ha hc
    rwa [hz, Submodule.mem_bot] at this
  push Not at hn
  obtain ⟨a, ha, c, hc, hac⟩ := hn
  let N := ((J * (J * J))).restrictScalars K
  have hp : N.mkQ (a * c) ≠ 0 := by
    intro hq
    exact hac ((Submodule.Quotient.mk_eq_zero (p := N)).mp hq)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hp
  exact ⟨a, ha, c, hc, f.comp N.mkQ, hf, fun z hz => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (p := N)).mpr hz, map_zero]⟩

theorem radical_triples {A : Type*} [Ring A] {a c : A}
    (ha : a ∈ Ring.jacobson A) (hc : c ∈ Ring.jacobson A) (r : A) :
    a * (r * (a * c)) ∈ (Ring.jacobson A * (Ring.jacobson A * Ring.jacobson A)) ∧
    a * (c * (r * c)) ∈ (Ring.jacobson A * (Ring.jacobson A * Ring.jacobson A)) := by
  let J := Ring.jacobson A
  have hac : a * c ∈ J * J := Ideal.mul_mem_mul ha hc
  have hrc : r * c ∈ J := J.mul_mem_left r hc
  refine ⟨?_, ?_⟩
  · exact Ideal.mul_mem_mul ha ((J * J).mul_mem_left r hac)
  · exact Ideal.mul_mem_mul ha (Ideal.mul_mem_mul hc hrc)

section Tensor
variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

def tensorForm (f : A →ₗ[K] K) (g : B →ₗ[K] K) : A ⊗[K] B →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map f g)

@[simp] theorem tensorForm_tmul (f : A →ₗ[K] K) (g : B →ₗ[K] K) (a : A) (b : B) :
    tensorForm f g (a ⊗ₜ[K] b) = f a * g b := by simp [tensorForm, smul_eq_mul]

theorem tensor_relation_data [FiniteDimensional K A] [FiniteDimensional K B]
    (hA : ¬ RadicalSquareZero A) (hB : ¬ RadicalSquareZero B) :
    Nonempty (RelationData K (A ⊗[K] B)) := by
  obtain ⟨a, ha, c, hc, α, αac, α0⟩ := radical_product_dual (K := K) hA
  obtain ⟨b, hb, d, hd, β, βbd, β0⟩ := radical_product_dual (K := K) hB
  let α' : A →ₗ[K] K := α.comp (LinearMap.mulLeft K a)
  let β' : B →ₗ[K] K := β.comp (LinearMap.mulLeft K b)
  have av (z : A) : α' z = α (a * z) := rfl
  have bv (z : B) : β' z = β (b * z) := rfl
  have az (r : A) := radical_triples ha hc r
  have bz (r : B) := radical_triples hb hd r
  have ac2 (r : A) := α0 _ (az r).1
  have ac3 (r : A) : α (a*c*r*c) = 0 := by
    simpa only [← mul_assoc] using α0 _ (az r).2
  have bd2 (r : B) := β0 _ (bz r).1
  have bd3 (r : B) : β (b*d*r*d) = 0 := by
    simpa only [← mul_assoc] using β0 _ (bz r).2
  let U := tensorForm α β'
  let W := tensorForm α' β
  let x : A ⊗[K] B := c ⊗ₜ 1
  let y : A ⊗[K] B := 1 ⊗ₜ d
  let p : A ⊗[K] B := a ⊗ₜ d
  let s : A ⊗[K] B := (a*c) ⊗ₜ 1
  let q : A ⊗[K] B := c ⊗ₜ b
  let t : A ⊗[K] B := 1 ⊗ₜ (b*d)
  have tt : t*x = c ⊗ₜ (b*d) := by simp [t, x, Algebra.TensorProduct.tmul_mul_tmul]
  have pp : p*x = (a*c) ⊗ₜ d := by simp [p, x, Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨⟨x,y,p,s,q,t,U,W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [pp]; simp [s, y, Algebra.TensorProduct.tmul_mul_tmul]
  · rw [tt]; simp [q, y, Algebra.TensorProduct.tmul_mul_tmul]
  · simp [tt, W, av, αac, βbd]
  · intro r
    rw [tt]
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul r l =>
      simp [U, Algebra.TensorProduct.tmul_mul_tmul, bv, bd2]
    | add r l hr hl => simp [add_mul, hr, hl]
  · intro r
    rw [pp]
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul r l =>
      simp [W, Algebra.TensorProduct.tmul_mul_tmul, av, ac2]
    | add r l hr hl => simp [add_mul, hr, hl]
  · intro r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul r l =>
      simp [U,W,p,s,q,t,x, Algebra.TensorProduct.tmul_mul_tmul, av,bv, ← mul_assoc,
        ac3]
    | add r l hr hl => simp [mul_add, add_mul, hr.1, hr.2.1, hr.2.2, hl.1, hl.2.1, hl.2.2]
  · intro r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul r l =>
      simp [U,W,p,s,q,t,y, Algebra.TensorProduct.tmul_mul_tmul, av,bv, ← mul_assoc,
        bd3]
    | add r l hr hl => simp [mul_add, add_mul, hr.1, hr.2.1, hr.2.2, hl.1, hl.2.1, hl.2.2]
end Tensor

end Mo273548

namespace Mo273548

section Glue
universe w
variable {K : Type*} {R : Type w} [Field K] [Ring R] [Algebra K R] [Module.Finite K R]

/-- In the quotient of two families of principal left ideals, the two identifications
encode a chosen endomorphism T in a relation which is intrinsic to the R-module. -/
theorem realize_relation (D : RelationData K R) (m : ℕ)
    (T : (Fin m → K) →ₗ[K] (Fin m → K)) :
    ∃ M : ModuleCat.{w} R, Module.Finite R M ∧
      ∃ (E : (Fin m → K) → M) (W : M → (Fin m → K)),
        E 0 = 0 ∧ W 0 = 0 ∧ (∀ v, W (E v) = v) ∧
        (∀ v, ∃ x y : M, D.t • x = E v ∧ D.p • x = D.s • y ∧ D.q • y = E (T v)) ∧
        (∀ x y : M, D.p • x = D.s • y → W (D.q • y) = T (W (D.t • x))) := by
  let V := Fin m → K
  let I : Ideal R := Ideal.span {D.x}
  let J : Ideal R := Ideal.span {D.y}
  let P := (Fin m → I) × (Fin m → J)
  let x₀ : I := ⟨D.x, Ideal.mem_span_singleton_self _⟩
  let y₀ : J := ⟨D.y, Ideal.mem_span_singleton_self _⟩
  let X (v : V) : P := (fun i => algebraMap K R (v i) • x₀, 0)
  let Y (v : V) : P := (0, fun i => algebraMap K R (v i) • y₀)
  let l (i : Fin m) : P →ₗ[R] R :=
    I.subtype.comp ((LinearMap.proj i).comp (LinearMap.fst R (Fin m → I) (Fin m → J)))
  let r (i : Fin m) : P →ₗ[R] R :=
    J.subtype.comp ((LinearMap.proj i).comp (LinearMap.snd R (Fin m → I) (Fin m → J)))
  let L (H : R →ₗ[K] K) : P →ₗ[K] V :=
    LinearMap.pi fun i => H.comp ((l i).restrictScalars K)
  let G (H : R →ₗ[K] K) : P →ₗ[K] V :=
    LinearMap.pi fun i => H.comp ((r i).restrictScalars K)
  let UP := L D.U + G D.U
  let WP := L D.W + T.comp (G D.W)
  have calcSmul (F : R →ₗ[K] K) (r a x : R) (k : K) :
      F (r * (a * (algebraMap K R k * x))) = F (r * (a * x)) * k := by
    rw [← Algebra.smul_def, Algebra.mul_smul_comm, Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_comm k]
  have uX (r a : R) (v : V) : UP (r • (a • X v)) = D.U (r * (a * D.x)) • v := by
    funext i
    change D.U (r * (a * (algebraMap K R (v i) * D.x))) + D.U (r * (a * 0)) = _
    simp only [calcSmul, mul_zero, map_zero, add_zero]
    rfl
  have uY (r a : R) (v : V) : UP (r • (a • Y v)) = D.U (r * (a * D.y)) • v := by
    funext i
    change D.U (r * (a * 0)) + D.U (r * (a * (algebraMap K R (v i) * D.y))) = _
    simp only [calcSmul, mul_zero, map_zero, zero_add]
    rfl
  have wX (r a : R) (v : V) : WP (r • (a • X v)) = D.W (r * (a * D.x)) • v := by
    change (fun i => D.W (r * (a * (algebraMap K R (v i) * D.x)))) +
      T (fun _ => D.W (r * (a * 0))) = _
    simp only [calcSmul, mul_zero, map_zero]
    change _ + T (0 : V) = _
    rw [map_zero, add_zero]
    rfl
  have wY (r a : R) (v : V) : WP (r • (a • Y v)) =
      T (D.W (r * (a * D.y)) • v) := by
    change (fun _ => D.W (r * (a * 0))) +
      T (fun i => D.W (r * (a * (algebraMap K R (v i) * D.y)))) = _
    simp only [calcSmul, mul_zero, map_zero]
    exact zero_add _
  let g (v : V) := D.p • X v - D.s • Y v
  let h (v : V) := D.t • X (T v) - D.q • Y v
  let S : Set P := Set.range g ∪ Set.range h
  let N : Submodule R P := Submodule.span R S
  have descend (F : P →ₗ[K] V) (hg : ∀ (r : R) (v : V), F (r • g v) = 0)
      (hh : ∀ (r : R) (v : V), F (r • h v) = 0) : N.restrictScalars K ≤ LinearMap.ker F := by
    intro z hz
    change F z = 0
    suffices z0 : ∀ r : R, F (r • z) = 0 by simpa using z0 1
    change z ∈ Submodule.span R S at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · exact fun r => hg r v
      · exact fun r => hh r v
    | zero => simp
    | add x y hx hy ix iy => intro r; simp [smul_add, ix, iy]
    | smul a x hx ix => intro r; simpa only [mul_smul] using ix (r * a)
  have hu : N.restrictScalars K ≤ LinearMap.ker UP := by
    apply descend
    · intro r v
      simp only [g, smul_sub, map_sub, uX, uY, D.joinU, sub_self]
    · intro r v
      simp only [h, smul_sub, map_sub, uX, uY, ← D.joinW, D.zeroU, zero_smul, sub_self]
  have hw : N.restrictScalars K ≤ LinearMap.ker WP := by
    apply descend
    · intro r v
      simp [g, smul_sub, wX, wY, ← D.joinU, D.zeroW]
    · intro r v
      simp [h, smul_sub, wX, wY, ← D.joinW]
  let UQ := (N.restrictScalars K).liftQ UP hu
  let WQ := (N.restrictScalars K).liftQ WP hw
  have left (u : I) : D.U (D.p * (u : R)) = D.W (D.t * (u : R)) ∧
      D.U (D.s * (u : R)) = 0 ∧ D.W (D.q * (u : R)) = 0 := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp u.property
    rw [← hr]
    exact D.left r
  have right (u : J) : D.U (D.p * (u : R)) = 0 ∧ D.W (D.t * (u : R)) = 0 ∧
      D.U (D.s * (u : R)) = D.W (D.q * (u : R)) := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp u.property
    rw [← hr]
    exact D.right r
  have readX (z : P) : UP (D.p • z) = WP (D.t • z) := by
    change (fun i => D.U (D.p * (z.1 i : R)) + D.U (D.p * (z.2 i : R))) =
      (fun i => D.W (D.t * (z.1 i : R))) + T (fun i => D.W (D.t * (z.2 i : R)))
    rw [show (fun i => D.W (D.t * (z.2 i : R))) = (0 : V) from
      funext fun i => (right (z.2 i)).2.1, map_zero, add_zero]
    exact funext fun i => by rw [(right (z.2 i)).1, add_zero, (left (z.1 i)).1]
  have readY (z : P) : WP (D.q • z) = T (UP (D.s • z)) := by
    change (fun i => D.W (D.q * (z.1 i : R))) + T (fun i => D.W (D.q * (z.2 i : R))) =
      T (fun i => D.U (D.s * (z.1 i : R)) + D.U (D.s * (z.2 i : R)))
    rw [show (fun i => D.W (D.q * (z.1 i : R))) = (0 : V) from
      funext fun i => (left (z.1 i)).2.2, zero_add]
    exact congrArg T (funext fun i => by
      rw [(left (z.1 i)).2.1, zero_add, (right (z.2 i)).2.2])
  have fg : IsNoetherian R R := isNoetherian_of_tower K (inferInstance : IsNoetherian K R)
  have : Module.Finite R I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  have : Module.Finite R J := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
  let E (v : V) := N.mkQ (D.t • X v)
  refine ⟨ModuleCat.of R (P ⧸ N), inferInstance, E, WQ, ?_, WQ.map_zero, ?_, ?_, ?_⟩
  · have h0 : X 0 = 0 := by
      apply Prod.ext
      · funext i
        change algebraMap K R 0 • x₀ = (0 : I)
        rw [map_zero, zero_smul]
      · rfl
    simp [E, h0]
  · intro v
    change WP (D.t • X v) = v
    simpa only [one_smul, one_mul, D.detect, one_smul] using wX 1 D.t v
  · intro v
    refine ⟨N.mkQ (X v), N.mkQ (Y v), ?_, ?_, ?_⟩
    · exact (N.mkQ.map_smul D.t (X v)).symm
    · change D.p • N.mkQ (X v) = D.s • N.mkQ (Y v)
      simp only [← map_smul]
      apply sub_eq_zero.mp
      rw [← map_sub, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero (p := N)).mpr (Submodule.subset_span (Or.inl ⟨v,rfl⟩))
    · change D.q • N.mkQ (Y v) = N.mkQ (D.t • X (T v))
      simp only [← map_smul]
      symm
      apply sub_eq_zero.mp
      rw [← map_sub, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero (p := N)).mpr (Submodule.subset_span (Or.inr ⟨v,rfl⟩))
  · change ∀ x y : P ⧸ N, D.p • x = D.s • y → WQ (D.q • y) = T (WQ (D.t • x))
    intro z z' heq
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    obtain ⟨y,rfl⟩ := N.mkQ_surjective z'
    simp only [← map_smul] at heq ⊢
    have e := congrArg UQ heq
    change UP (D.p • x) = UP (D.s • y) at e
    change WP (D.q • y) = T (WP (D.t • x))
    rw [readY, ← e, readX]

end Glue
end Mo273548

namespace Mo273548

open Function
section Shift
variable {K : Type*} [Field K]

def shift (m : ℕ) : (Fin m → K) →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun i =>
    if h : i.val + 1 < m then LinearMap.proj (⟨i.val + 1, h⟩ : Fin m) else 0

def unitAt (m k : ℕ) : Fin m → K :=
  fun i => if i.val = k then 1 else 0

theorem shift_zero (m : ℕ) : shift m (unitAt m 0 : Fin m → K) = 0 := by
  funext i
  by_cases hi : i.val+1 < m <;> simp [shift, unitAt, hi]

theorem shift_succ {m k : ℕ} (hk : k+1 < m) :
    shift m (unitAt m (k+1) : Fin m → K) = unitAt m k := by
  funext i
  by_cases hi : i.val+1 < m
  · simp [shift, unitAt, hi]
  · have h : i.val ≠ k := by omega
    simp [shift, unitAt, hi, h]

theorem shift_iterate {m k n : ℕ} (h : k+n < m) :
    ((shift m : (Fin m → K) →ₗ[K] (Fin m → K)) : (Fin m → K) → Fin m → K)^[n]
      (unitAt m (k+n)) = unitAt m k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← Nat.add_assoc, shift_succ (K := K) (k := k+n) h]
    exact ih (by omega)

end Shift

theorem infinite_type_of_relation {K : Type*} {R : Type*}
    [Field K] [Ring R] [Algebra K R] [Module.Finite K R]
    (D : RelationData K R) : ¬ HasFiniteRepresentationType R := by
  intro hf
  obtain ⟨n, hn⟩ := uniform_stable (K := K) D.p D.s D.q D.t hf
  let m := n+1
  let T : (Fin m → K) →ₗ[K] (Fin m → K) := shift m
  obtain ⟨M, hM, E, W, hE0, hW0, hWE, hstep, hdet⟩ := realize_relation D m T
  have liftReach (l : ℕ) (v : Fin m → K) (hh : (⇑T)^[l] v = 0) :
      Reach D.p D.s D.q D.t l (E v) := by
    induction l generalizing v with
    | zero => exact (congrArg E hh).trans hE0
    | succ l ih =>
      obtain ⟨x, y, hx, hy, hz⟩ := hstep v
      exact ⟨x, y, hx, hy, hz ▸ ih (T v) hh⟩
  have detectReach (l : ℕ) (z : M) (hh : Reach D.p D.s D.q D.t l z) :
      (⇑T)^[l] (W z) = 0 := by
    induction l generalizing z with
    | zero => exact (congrArg W hh).trans hW0
    | succ l ih =>
      obtain ⟨x, y, hx, hy, hz⟩ := hh
      rw [Function.iterate_succ_apply, ← hx, ← hdet x y hy]
      exact ih _ hz
  have short : (⇑T)^[n] (unitAt m n) = unitAt m 0 := by
    simpa only [Nat.zero_add] using
      (shift_iterate (K := K) (m := m) (k := 0) (n := n) (by simp [m]))
  have long : (⇑T)^[n+1] (unitAt m n) = 0 := by
    rw [Function.iterate_succ_apply', short]
    exact shift_zero m
  have h0 := detectReach n _ (hn M hM _ (liftReach (n+1) _ long))
  rw [hWE, short] at h0
  have h1 := congrFun h0 (⟨0, Nat.zero_lt_succ n⟩ : Fin m)
  simp [unitAt] at h1

end Mo273548

theorem OMA.solution : type_of% @OMA.S_mo_273548.main := by
  intro K _ A B _ _ _ _ _ _ h
  by_contra hc
  obtain ⟨ha, hb⟩ := not_or.mp hc
  let ⟨D⟩ := Mo273548.tensor_relation_data (K := K) ha hb
  exact Mo273548.infinite_type_of_relation D h
