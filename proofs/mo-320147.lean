import OMAStatements.S_mo_320147

-- Problem: Is the Baireness a 3-space property of topological groups
-- Upstream: formal-conjectures statements/mo-320147.lean:0 (declaration OMA.S_mo_320147.main)
-- Credit: @apullin

open Filter Set Topology TopologicalSpace

noncomputable section

namespace BaireExtensionCounterexample

universe u

/-- A prescribed value on an ultrafilter large set leaves every finite prefix free. -/
private theorem dense_eventually_eq {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (a : D) : Dense {x : ℕ → D | ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n = a} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, ⟨y, k, rfl⟩, _, hc⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ => D).exists_subset_of_mem_open hx hU
  let z : ℕ → D := fun n => if n < k then y n else a
  refine ⟨z, hc (PiNat.mem_cylinder_iff.mpr ?_), ?_⟩
  · intro n hn
    simp [z, hn]
  · exact Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨k, fun n hn => by
      simp [z, not_lt_of_ge hn]⟩)

private def identitySequences (D : Type*) [One D] : Set (ℕ → D) :=
  {x | ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n = 1}

private theorem baire_discrete_sequences (P : Type*) [TopologicalSpace P] [DiscreteTopology P] :
    BaireSpace (ℕ → P) := by
  let _ : MetricSpace (ℕ → P) := PiNat.metricSpace
  have : CompleteSpace (ℕ → P) := PiNat.completeSpace
  infer_instance

/-- Sequences equal to the identity on an ultrafilter large set form a Baire subspace. -/
private theorem baire_identitySequences (D : Type*) [Group D] [TopologicalSpace D]
    [DiscreteTopology D] : BaireSpace (identitySequences D) := by
  constructor
  intro F hFo hFd
  have hS : Dense (identitySequences D) := dense_eventually_eq 1
  choose V hVo hVd hVeq using fun n =>
    exists_open_dense_of_open_dense_subtype hS (hFo n) (hFd n)
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨O, hOo, hOU⟩ := isOpen_induced_iff.mp hU
  have hxO : (x : ℕ → D) ∈ O := by
    change x ∈ Subtype.val ⁻¹' O
    rwa [hOU]
  let P := {ab : D × D // ab.1 = 1 ∨ ab.2 = 1}
  have : BaireSpace (ℕ → P) := baire_discrete_sequences P
  have hfst : IsOpenQuotientMap (fun ab : P => ab.1.1) :=
    ⟨fun a => ⟨⟨(a, 1), Or.inr rfl⟩, rfl⟩, continuous_of_discreteTopology,
      fun _ _ => isOpen_discrete _⟩
  have hsnd : IsOpenQuotientMap (fun ab : P => ab.1.2) :=
    ⟨fun b => ⟨⟨(1, b), Or.inl rfl⟩, rfl⟩, continuous_of_discreteTopology,
      fun _ _ => isOpen_discrete _⟩
  let p : (ℕ → P) → (ℕ → D) := fun z => (x : ℕ → D) * fun i => (z i).1.1
  let q : (ℕ → P) → (ℕ → D) := fun z => (x : ℕ → D) * fun i => (z i).1.2
  have hp : IsOpenQuotientMap p :=
    (Homeomorph.mulLeft (x : ℕ → D)).isOpenQuotientMap.comp
      (IsOpenQuotientMap.piMap fun _ : ℕ => hfst)
  have hq : IsOpenQuotientMap q :=
    (Homeomorph.mulLeft (x : ℕ → D)).isOpenQuotientMap.comp
      (IsOpenQuotientMap.piMap fun _ : ℕ => hsnd)
  let W : ℕ → Set (ℕ → P) := fun n => p ⁻¹' V n ∩ q ⁻¹' V n
  have hWo : ∀ n, IsOpen (W n) := fun n =>
    ((hVo n).preimage hp.continuous).inter ((hVo n).preimage hq.continuous)
  have hWd : ∀ n, Dense (W n) := fun n =>
    ((hVd n).preimage hp.isOpenMap).inter_of_isOpen_left
      ((hVd n).preimage hq.isOpenMap) ((hVo n).preimage hp.continuous)
  let e : ℕ → P := fun _ => ⟨(1, 1), Or.inl rfl⟩
  have hpe : p e = (x : ℕ → D) := by funext i; exact mul_one _
  have hqe : q e = (x : ℕ → D) := by funext i; exact mul_one _
  obtain ⟨z, ⟨hzp, hzq⟩, hzW⟩ := (dense_iInter_of_isOpen_nat hWo hWd).inter_open_nonempty
    (p ⁻¹' O ∩ q ⁻¹' O) ((hOo.preimage hp.continuous).inter (hOo.preimage hq.continuous))
    (⟨e, by simpa only [mem_inter_iff, mem_preimage, hpe, hqe, and_self] using hxO⟩)
  have hS' : p z ∈ identitySequences D ∨ q z ∈ identitySequences D := by
    refine Ultrafilter.eventually_or.mp ?_
    have hx' : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), (x : ℕ → D) i = 1 := x.property
    filter_upwards [hx'] with i hi
    change (x : ℕ → D) i * (z i).1.1 = 1 ∨ (x : ℕ → D) i * (z i).1.2 = 1
    simpa only [hi, one_mul] using (z i).2
  have hlift (w : ℕ → D) (hw : w ∈ identitySequences D) (hwO : w ∈ O)
      (hwV : ∀ n, w ∈ V n) : (U ∩ ⋂ n, F n).Nonempty := by
    refine ⟨⟨w, hw⟩, ?_, mem_iInter.mpr ?_⟩
    · rw [← hOU]
      exact hwO
    · intro n
      rw [← hVeq n]
      exact hwV n
  rcases hS' with h | h
  · exact hlift (p z) h hzp (fun n => (mem_iInter.mp hzW n).1)
  · exact hlift (q z) h hzq (fun n => (mem_iInter.mp hzW n).2)

private abbrev Base := Multiplicative ℝ
private abbrev Disc := WithDiscreteTopology Base
private abbrev X := ℕ → Disc

local instance : Group Disc := (WithTopology.equiv Base ⊥).group

private def discIso : Disc ≃* Base where
  toEquiv := WithTopology.equiv Base ⊥
  map_mul' _ _ := (WithTopology.equiv Base ⊥).apply_symm_apply _

/-- The group of pairs whose sequence agrees with the base point on an ultrafilter large set. -/
private def graphSubgroup : Subgroup (X × Base) where
  carrier := {g | ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), discIso (g.1 n) = g.2}
  one_mem' := Filter.Eventually.of_forall fun _ => map_one discIso
  mul_mem' := by
    intro a b ha hb
    change (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), discIso (a.1 n) = a.2) at ha
    change (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), discIso (b.1 n) = b.2) at hb
    filter_upwards [ha, hb] with n hna hnb
    change discIso (a.1 n * b.1 n) = a.2 * b.2
    rw [map_mul, hna, hnb]
  inv_mem' := by
    intro a ha
    change (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), discIso (a.1 n) = a.2) at ha
    filter_upwards [ha] with n hn
    change discIso (a.1 n)⁻¹ = a.2⁻¹
    rw [map_inv, hn]

private abbrev G := ↥graphSubgroup

private def projection : G →* Base := (MonoidHom.snd X Base).comp graphSubgroup.subtype

private theorem fiber_dense (b : Base) : Dense {x : X | (x, b) ∈ graphSubgroup} := by
  refine (dense_eventually_eq (discIso.symm b)).mono ?_
  intro x hx
  change (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), discIso (x n) = b)
  filter_upwards [hx] with n hn
  rw [hn, MulEquiv.apply_symm_apply]

private theorem graph_dense : Dense (graphSubgroup : Set (X × Base)) := by
  rw [dense_iff_inter_open]
  intro U ho hne
  obtain ⟨⟨x, b⟩, hxb⟩ := hne
  obtain ⟨A, B, hAo, _, hxA, hbB, h⟩ := isOpen_prod_iff.mp ho x b hxb
  obtain ⟨y, hyA, hyb⟩ := (fiber_dense b).inter_open_nonempty A hAo ⟨x, hxA⟩
  exact ⟨(y, b), h ⟨hyA, hbB⟩, hyb⟩

private theorem projection_quotient : IsOpenQuotientMap projection := by
  refine ⟨?_, continuous_snd.comp continuous_subtype_val, ?_⟩
  · intro b
    refine ⟨⟨(fun _ => discIso.symm b, b), ?_⟩, rfl⟩
    exact Filter.Eventually.of_forall fun _ => discIso.apply_symm_apply b
  · intro U hU
    obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp hU
    have hEq : (projection : G → Base) '' (Subtype.val ⁻¹' W) = Prod.snd '' W := by
      ext b
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g.val, hg, rfl⟩
      · rintro ⟨⟨x, b⟩, hxb, rfl⟩
        have hv : Continuous fun y : X => (y, b) := continuous_id.prodMk continuous_const
        obtain ⟨y, hyW, hyG⟩ :=
          (fiber_dense b).inter_open_nonempty _ (hWo.preimage hv) ⟨x, hxb⟩
        exact ⟨⟨(y, b), hyG⟩, hyW, rfl⟩
    rw [← hWU, hEq]
    exact isOpenMap_snd _ hWo

private def quotientHomeomorph {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalGroup A] (f : A →* B)
    (hf : IsOpenQuotientMap f) : A ⧸ f.ker ≃ₜ B := by
  let e := (QuotientGroup.quotientKerEquivOfSurjective f hf.surjective).toEquiv
  exact e.toHomeomorphOfContinuousOpen
    ((QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hf.continuous)
    (QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.mpr hf.isOpenMap)

private def kernelHomeomorph : identitySequences Disc ≃ₜ projection.ker where
  toFun x := ⟨⟨((x : X), 1), by
    change ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), discIso ((x : X) n) = 1
    filter_upwards [x.property] with n hn
    change (x : X) n = 1 at hn
    rw [hn, map_one]⟩, rfl⟩
  invFun g := ⟨g.val.val.1, by
    have hg : g.val.val.2 = 1 := g.property
    have he := g.val.property
    change (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), discIso (g.val.val.1 n) = g.val.val.2) at he
    change (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g.val.val.1 n = 1)
    filter_upwards [he] with n hn
    exact discIso.injective (hn.trans (hg.trans (map_one discIso).symm))⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (show g.val.val.2 = 1 from g.property).symm
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

private def differentAt (n : ℕ) : Set (X × Base) := {p | discIso (p.1 n) ≠ p.2}

private theorem differentAt_open (n : ℕ) : IsOpen (differentAt n) := by
  have h : Continuous fun p : X × Base => discIso (p.1 n) :=
    (continuous_of_discreteTopology (f := (discIso : Disc → Base))).comp
      ((continuous_apply n).comp continuous_fst)
  exact (isClosed_eq h continuous_snd).isOpen_compl

private theorem differentAt_dense (n : ℕ) : Dense (differentAt n) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨⟨x, b⟩, hxb⟩ := hne
  obtain ⟨A, B, _, hBo, hxA, hbB, hAB⟩ := isOpen_prod_iff.mp hU x b hxb
  have hd : Dense ({discIso (x n)}ᶜ : Set Base) := by
    change Dense ({(discIso (x n)).toAdd}ᶜ : Set ℝ)
    exact dense_compl_singleton_iff_not_open.mpr (not_isOpen_singleton _)
  obtain ⟨c, hc, hcne⟩ := hd.inter_open_nonempty B hBo ⟨b, hbB⟩
  exact ⟨(x, c), hAB ⟨hxA, hc⟩, Ne.symm hcne⟩

/-- The open dense inequalities have empty intersection in the graph subgroup. -/
private theorem graph_not_baire : ¬ BaireSpace G := by
  intro h
  let U : ℕ → Set G := fun n => Subtype.val ⁻¹' differentAt n
  have ho (n : ℕ) : IsOpen (U n) := (differentAt_open n).preimage continuous_subtype_val
  have hd (n : ℕ) : Dense (U n) := by
    apply graph_dense.isDenseInducing_val.dense_image.mp
    change Dense (Subtype.val '' (Subtype.val ⁻¹' differentAt n : Set G))
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    exact (differentAt_dense n).inter_of_isOpen_left graph_dense (differentAt_open n)
  obtain ⟨g, _, hg⟩ := (h.baire_property U ho hd).inter_open_nonempty univ isOpen_univ ⟨1, trivial⟩
  have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), discIso (g.val.1 n) = g.val.2 := g.property
  obtain ⟨n, hn⟩ := he.exists
  exact (mem_iInter.mp hg n) hn

private theorem kernel_baire : BaireSpace projection.ker := by
  have : BaireSpace (identitySequences Disc) := baire_identitySequences Disc
  exact kernelHomeomorph.baireSpace

/-- The same counterexample in the universe of the target. -/
private def liftedProjection : ULift.{u} G →* Base :=
  projection.comp MulEquiv.ulift.toMonoidHom

private theorem lifted_projection_quotient : IsOpenQuotientMap liftedProjection.{u} :=
  projection_quotient.comp Homeomorph.ulift.isOpenQuotientMap

private theorem lifted_kernel_closed : IsClosed (liftedProjection.ker : Set (ULift.{u} G)) :=
  isClosed_singleton.preimage lifted_projection_quotient.continuous

private theorem lifted_kernel_baire : BaireSpace liftedProjection.{u}.ker := by
  have : BaireSpace projection.ker := kernel_baire
  let e : liftedProjection.{u}.ker ≃ₜ projection.ker := Homeomorph.ulift.subtype (fun _ => Iff.rfl)
  exact e.symm.baireSpace

private theorem lifted_quotient_baire : BaireSpace (ULift.{u} G ⧸ liftedProjection.ker) :=
  (quotientHomeomorph liftedProjection lifted_projection_quotient).symm.baireSpace

private theorem lifted_quotient_cellular :
    OMA.S_mo_320147.CountablyCellular (ULift.{u} G ⧸ liftedProjection.ker) := by
  let e := (quotientHomeomorph liftedProjection.{u} lifted_projection_quotient).symm
  have : SeparableSpace (ULift.{u} G ⧸ liftedProjection.ker) :=
    e.surjective.denseRange.separableSpace e.continuous
  intro S hS hdisj
  exact hdisj.countable_of_isOpen (fun U hU => (hS U hU).1) (fun U hU => (hS U hU).2)

private theorem lifted_not_baire : ¬ BaireSpace (ULift.{u} G) := by
  intro h
  exact graph_not_baire Homeomorph.ulift.baireSpace

end BaireExtensionCounterexample

open BaireExtensionCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320147.main) := by
  intro h
  exact lifted_not_baire
    (h (ULift G) liftedProjection.ker lifted_kernel_closed lifted_kernel_baire
      lifted_quotient_baire (Or.inr lifted_quotient_cellular))
