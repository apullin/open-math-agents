import OMAStatements.S_mo_254560

-- Problem: mo-254560
-- Credit: @apullin

open OMA.S_mo_254560
open Filter Topology
namespace Transversality

variable {X Z Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- Lift only the finite-dimensional error of a quasi-inverse.
lemma splitSurjection (D : X × Z →L[ℝ] Y)
    (hA : (D.comp (ContinuousLinearMap.inl ℝ X Z)).IsFredholm)
    (hD : Function.Surjective D) : D.HasRightInverse := by
  obtain ⟨v, hv⟩ := hA.exists_isQuasiInverse
  let B := (ContinuousLinearMap.inl ℝ X Z).comp v
  let R := D.comp B - ContinuousLinearMap.id ℝ Y
  have hR : R.range.FG :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hv.2.equiv
  letI : FiniteDimensional ℝ R.range := Module.Finite.iff_fg.mpr hR
  obtain ⟨s, hs⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hD)
  let L := LinearMap.toContinuousLinearMap (s.comp R.range.subtype)
  refine ⟨B - L.comp R.rangeRestrict, fun y => ?_⟩
  change D (B y - s (R y)) = y
  have he : D (s (R y)) = R y := DFunLike.congr_fun hs (R y)
  rw [map_sub, he]
  exact sub_sub_cancel _ _

lemma inverseChart [CompleteSpace X] {n : WithTop ℕ∞} {U : Set X} {p : X}
    {f : X → Y} {e : X ≃L[ℝ] Y} (hn : n ≠ 0) (ho : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hp : p ∈ U) (he : HasFDerivAt f (e : X →L[ℝ] Y) p) :
    ∃ g : OpenPartialHomeomorph X Y, p ∈ g.source ∧ g.source ⊆ U ∧
      (⇑g = f) ∧ ContDiffOn ℝ n g.symm g.target := by
  have ha := hf.contDiffAt (ho.mem_nhds hp)
  have h := e.nhds
  rw [← he.fderiv] at h
  obtain ⟨s, hs, hso, hps⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hp) ((ha.continuousAt_fderiv hn).preimage_mem_nhds h))
  let g := (ha.toOpenPartialHomeomorph f he hn).restrOpen s hso
  refine ⟨g, ⟨ha.mem_toOpenPartialHomeomorph_source he hn, hps⟩,
    fun x hx => (hs hx.2).1, rfl, ?_⟩
  intro y hy
  have hxy := hs (show g.symm y ∈ s from (g.map_target hy).2)
  obtain ⟨a, ha'⟩ := hxy.2
  have hc := hf.contDiffAt (ho.mem_nhds hxy.1)
  apply ContDiffAt.contDiffWithinAt
  apply g.contDiffAt_symm (f₀' := a) hy _ hc
  rw [ha']
  exact (hc.differentiableAt hn).hasFDerivAt

lemma straighten [CompleteSpace X] [CompleteSpace Z]
    {n : WithTop ℕ∞} {U : Set (X × Z)} {F : X × Z → Y} {p : X × Z}
    (hn : 1 ≤ n) (ho : IsOpen U) (hf : ContDiffOn ℝ n F U)
    (hp : p ∈ U) (hz : F p = 0) (hA : (derivX F p).IsFredholm)
    (hD : Function.Surjective (fderiv ℝ F p)) :
    ∃ Φ : OpenPartialHomeomorph (X × Z) (Y × (fderiv ℝ F p).ker),
      p ∈ Φ.source ∧ Φ.source ⊆ U ∧ Φ p = 0 ∧
      ContDiffOn ℝ n Φ Φ.source ∧ ContDiffOn ℝ n Φ.symm Φ.target ∧
      (∀ q ∈ Φ.source, (Φ q).1 = F q) := by
  let D := fderiv ℝ F p
  obtain ⟨s, hs⟩ := splitSurjection D hA hD
  let P := D.projKerOfRightInverse s hs
  let e := ContinuousLinearEquiv.equivOfRightInverse D s hs
  let f := fun q => (F q, P q - P p)
  have hc : ContDiffOn ℝ n f U :=
    hf.prodMk (P.contDiff.contDiffOn.sub contDiffOn_const)
  have hn' : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  have he : HasFDerivAt f (e : X × Z →L[ℝ] Y × D.ker) p :=
    ((hf.contDiffAt (ho.mem_nhds hp)).differentiableAt hn').hasFDerivAt.prodMk
      (P.hasFDerivAt.sub_const (P p))
  obtain ⟨g, hg, hsub, heq, hi⟩ := inverseChart hn' ho hc hp he
  refine ⟨g, hg, hsub, ?_, ?_, hi, ?_⟩
  · rw [heq]
    exact Prod.ext hz (sub_self _)
  · rw [heq]
    exact hc.mono hsub
  · rw [heq]
    exact fun _ _ => rfl

lemma parameterKernel (F : X × Z → Y) (p : X × Z) :
    Nonempty ((LinearMap.ker (paramProj F p)) ≃ₗ[ℝ] (derivX F p).ker) := by
  refine ⟨{
    toFun := fun q => ⟨q.val.val.1, ?_⟩
    invFun := fun x => ⟨⟨(x.val, 0), x.property⟩, rfl⟩
    left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    right_inv := fun x => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }⟩
  · have hz : q.val.val.2 = 0 := q.property
    change fderiv ℝ F p (q.val.val.1, 0) = 0
    rw [← hz]
    exact q.val.property
  · exact (show q.val.val.2 = 0 from q.property).symm

lemma parameterCokernel (F : X × Z → Y) (p : X × Z)
    (hD : Function.Surjective (fderiv ℝ F p)) :
    Nonempty ((Z ⧸ LinearMap.range (paramProj F p)) ≃ₗ[ℝ]
      (Y ⧸ (derivX F p).range)) := by
  let D := fderiv ℝ F p
  let A := derivX F p
  let Q := A.range.mkQ
  let T := Q.comp (D.toLinearMap.comp (LinearMap.inr ℝ X Z))
  have hx (x : X) : Q (D (x, 0)) = 0 :=
    (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨x, rfl⟩
  have ht (x : X) (z : Z) : Q (D (x, z)) = T z := by
    rw [show (x, z) = (x, 0) + (0, z) by simp, map_add, map_add, hx, zero_add]
    rfl
  have hs : Function.Surjective T := by
    intro b
    obtain ⟨y, rfl⟩ := A.range.mkQ_surjective b
    obtain ⟨⟨x, z⟩, rfl⟩ := hD y
    exact ⟨z, (ht x z).symm⟩
  have hk : LinearMap.range (paramProj F p) = T.ker := by
    ext z
    constructor
    · rintro ⟨⟨⟨x, w⟩, hw⟩, rfl⟩
      change T w = 0
      rw [← ht x, show D (x, w) = 0 from hw, map_zero]
    · intro hz
      obtain ⟨x, hx'⟩ := (Submodule.Quotient.mk_eq_zero A.range).mp
        (show Q (D (0, z)) = 0 from hz)
      refine ⟨⟨(-x, z), ?_⟩, rfl⟩
      change D (-x, z) = 0
      rw [show (-x, z) = (0, z) - (x, 0) by simp, map_sub]
      exact sub_eq_zero.mpr hx'.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (T.quotKerEquivOfSurjective hs)⟩

lemma variation {f : ℝ → Y} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t : ℝ => t • f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [inv_smul_smul₀ (show t ≠ 0 from ht)]

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (j : E →L[ℝ] E)
  (J W : V → V →L[ℝ] V) (u : E → V)

lemma linearization (ξ : E → V) (z : E)
    (hu : DifferentiableAt ℝ u z) (hξ : DifferentiableAt ℝ ξ z)
    (hJ : DifferentiableAt ℝ J (u z)) (hW : ContinuousAt W (u z)) :
    HasDerivAt (fun t : ℝ => dbar j (fun v => J v + t • W v) (fun w => u w + t • ξ w) z)
      (linD j J u ξ z + (1 / 2 : ℝ) • (W (u z)).comp ((fderiv ℝ u z).comp j)) 0 := by
  let a := fun t : ℝ => u z + t • ξ z
  have ha : HasDerivAt a (ξ z) 0 := by
    simpa [a] using ((hasDerivAt_id' (0 : ℝ)).smul_const (ξ z)).const_add (u z)
  have ha0 : a 0 = u z := by simp [a]
  rw [← ha0] at hJ hW
  have hB := (hJ.hasFDerivAt.comp_hasDerivAt 0 ha).add
    (variation (hW.comp ha.continuousAt))
  have hD : HasDerivAt (fun t : ℝ => fderiv ℝ (fun w => u w + t • ξ w) z)
      (fderiv ℝ ξ z) 0 := by
    have hd (t : ℝ) : fderiv ℝ (fun w => u w + t • ξ w) z =
        fderiv ℝ u z + t • fderiv ℝ ξ z :=
      (hu.hasFDerivAt.add (hξ.hasFDerivAt.const_smul t)).fderiv
    simp_rw [hd]
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (fderiv ℝ ξ z)).const_add (fderiv ℝ u z)
  have h := (hD.add (hB.clm_comp (hD.clm_comp (hasDerivAt_const (0 : ℝ) j)))).const_smul
    (1 / 2 : ℝ)
  apply h.congr_deriv
  unfold linD
  simp [Function.comp_def, ha0, ContinuousLinearMap.add_comp, smul_add]
  abel

lemma anti (z : E)
    (hj : j.comp j = -ContinuousLinearMap.id ℝ E)
    (hJ : (J (u z)).comp (W (u z)) = -(W (u z)).comp (J (u z)))
    (hu : dbar j J u z = 0) :
    (J (u z)).comp ((W (u z)).comp ((fderiv ℝ u z).comp j))
      = -((W (u z)).comp ((fderiv ℝ u z).comp j)).comp j := by
  unfold dbar at hu
  have h := (smul_eq_zero.mp hu).resolve_left (by norm_num)
  ext x
  have hjx : j (j x) = -x := DFunLike.congr_fun hj x
  have hx : fderiv ℝ u z x + J (u z) (fderiv ℝ u z (j x)) = 0 :=
    DFunLike.congr_fun h x
  have ha (v : V) : J (u z) (W (u z) v) = -W (u z) (J (u z) v) :=
    DFunLike.congr_fun hJ v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ha, hjx,
    eq_neg_of_add_eq_zero_right hx, map_neg, neg_neg]

end Transversality

open Transversality

theorem OMA.solution : type_of% @OMA.S_mo_254560.main := by
  constructor
  · intro X Z Y _ _ _ _ _ _ _ _ _ n U F p hn ho hf hp hz hA hD
    exact ⟨straighten hn ho hf hp hz hA hD, parameterKernel F p, parameterCokernel F p hD⟩
  · intro E V _ _ _ _ j J Y u ξ z hu hξ hJ hY
    exact ⟨linearization j J Y u ξ z hu hξ hJ hY, anti j J Y u z⟩
