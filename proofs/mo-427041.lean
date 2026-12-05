import OMAStatements.S_mo_427041

-- Problem: Is there a universal totally disconnected Polish space?
-- Credit: @apullin
-- The diagonal over fibers is inspired by Roman Pol, Fundamenta Mathematicae 79
-- (1973), 265–267, https://doi.org/10.4064/fm-79-3-265-267.

open Set Function Topology TopologicalSpace Filter MeasureTheory

namespace OMA.Mo427041

/-- Countably many clopen tests suffice to distinguish points in a second countable
totally separated space. -/
theorem exists_cantor_injection (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    (h : S_mo_427041.TotallyDisconnected X) :
    ∃ f : X → ℕ → Bool, Continuous f ∧ Injective f := by
  classical
  let I := {s : Set X // IsClopen s}
  let W : I → Set (X × X) := fun s => (s : Set X) ×ˢ (s : Set X)ᶜ
  obtain ⟨T, hT, hcover⟩ := isOpen_iUnion_countable W
    (fun s => s.property.2.prod s.property.1.isOpen_compl)
  let : Countable T := hT
  obtain ⟨e, he⟩ := Countable.exists_injective_nat T
  let S : ℕ → Set X := extend e (fun s : T => (s.val : Set X)) fun _ => ∅
  have heq (s : T) : S (e s) = (s.val : Set X) := he.extend_apply _ _ _
  have hc (n : ℕ) : IsClopen (S n) := by
    by_cases hn : n ∈ range e
    · obtain ⟨s, rfl⟩ := hn
      rw [heq]
      exact s.val.property
    · rw [show S n = ∅ from extend_apply' _ _ _ hn]
      exact isClopen_empty
  refine ⟨fun x n => (S n).boolIndicator x, continuous_pi fun n =>
    (continuous_boolIndicator_iff_isClopen (S n)).2 (hc n), ?_⟩
  intro x y hf
  by_contra hxy
  obtain ⟨s, hs, hx, hy⟩ := h x y hxy
  have hp : (x, y) ∈ ⋃ i, W i := mem_iUnion.2 ⟨⟨s, hs⟩, ⟨hx, hy⟩⟩
  rw [← hcover] at hp
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨hiT, hxyi⟩ := mem_iUnion.1 hi
  have hb := congrFun hf (e ⟨i, hiT⟩)
  change (S (e ⟨i, hiT⟩)).boolIndicator x = (S (e ⟨i, hiT⟩)).boolIndicator y at hb
  rw [heq, ((i : Set X).mem_iff_boolIndicator x).1 hxyi.1,
    ((i : Set X).notMem_iff_boolIndicator y).1 hxyi.2] at hb
  contradiction

theorem totallyDisconnected_of_cantor_injection {X : Type} [TopologicalSpace X]
    {f : X → ℕ → Bool} (hf : Continuous f) (hi : Injective f) :
    S_mo_427041.TotallyDisconnected X := by
  classical
  intro x y hxy
  obtain ⟨n, hn⟩ : ∃ n, f x n ≠ f y n := by
    by_contra! he
    exact hxy (hi (funext he))
  let g : X → Bool := fun z => f z n
  have hgc : Continuous g := (continuous_apply n).comp hf
  refine ⟨g ⁻¹' {g x}, (isClopen_discrete _).preimage hgc, rfl, ?_⟩
  exact fun he => hn (Set.mem_singleton_iff.1 he).symm

end OMA.Mo427041

namespace OMA.Mo427041
noncomputable section

/-- A countable intersection of open subspaces of a Polish space is Polish:
its diagonal in the product of these subspaces is closed. -/
theorem polish_of_gdelta {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    {S : Set Y} (hS : IsGδ S) : PolishSpace S := by
  obtain ⟨U, hU, rfl⟩ := hS.eq_iInter_nat
  let : ∀ n, PolishSpace (U n) := fun n => (hU n).polishSpace
  let D : (⋂ n, U n : Set Y) → (∀ n, U n) := fun x n => ⟨x, mem_iInter.1 x.2 n⟩
  have hD : Continuous D := continuous_pi fun n =>
    continuous_subtype_val.subtype_mk (fun x => mem_iInter.1 x.2 n)
  let g : (∀ n, U n) → Y := fun a => a 0
  have hg : Continuous g := continuous_subtype_val.comp (continuous_apply 0)
  have hEmb : IsEmbedding D := IsEmbedding.subtypeVal.of_comp hD hg
  have heq : range D = ⋂ n, {a | (a n : Y) = g a} := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iInter.2 fun _ => rfl
    · intro ha
      have hh (n : ℕ) : (a n : Y) = g a := mem_iInter.1 ha n
      have hm : g a ∈ ⋂ n, U n := mem_iInter.2 fun n => hh n ▸ (a n).2
      exact ⟨⟨g a, hm⟩, funext fun n => Subtype.ext (hh n).symm⟩
  have hc : IsClosed (range D) := by
    rw [heq]
    exact isClosed_iInter fun n => isClosed_eq (continuous_subtype_val.comp (continuous_apply n)) hg
  exact (IsClosedEmbedding.mk hEmb hc).polishSpace

/-- A completely metrizable embedded subspace of a metrizable space is Gδ,
using ambient open sets with small preimages and completeness of the source. -/
theorem gdelta_range_of_embedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [IsCompletelyMetrizableSpace X] [MetrizableSpace Y] {f : X → Y}
    (hf : IsEmbedding f) : IsGδ (range f) := by
  let := upgradeIsCompletelyMetrizable X
  let B (n : ℕ) (U : Set Y) : Prop :=
    IsOpen U ∧ ∀ x ∈ f ⁻¹' U, ∀ y ∈ f ⁻¹' U, dist x y < 1 / ((n : ℝ) + 1)
  let V (n : ℕ) : Set Y := ⋃₀ {U | B n U}
  have hV (n : ℕ) : IsOpen (V n) := isOpen_sUnion fun U hU => hU.1
  have heq : range f = closure (range f) ∩ ⋂ n, V n := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨subset_closure (mem_range_self x), mem_iInter.2 fun n => ?_⟩
      let d : ℝ := 1 / ((n : ℝ) + 1)
      have hd : 0 < d := by dsimp [d]; positivity
      obtain ⟨U, hU, hpre⟩ := hf.isInducing.isOpen_iff.1
        (Metric.isOpen_ball (x := x) (ε := d / 2))
      refine mem_sUnion.2 ⟨U, ⟨hU, ?_⟩, ?_⟩
      · rw [hpre]
        intro a ha b hb
        have ha' := Metric.mem_ball.1 ha
        have hb' := Metric.mem_ball.1 hb
        have ht := dist_triangle_right a b x
        change dist a b < d
        linarith
      · change x ∈ f ⁻¹' U
        rw [hpre]
        exact Metric.mem_ball_self (by positivity)
    · rintro ⟨hz, hzV⟩
      let L := Filter.comap f (𝓝 z)
      have : L.NeBot := Filter.comap_neBot fun U hU => by
        obtain ⟨y, hyU, ⟨x, rfl⟩⟩ := mem_closure_iff_nhds.1 hz U hU
        exact ⟨x, hyU⟩
      have hC : Cauchy L := Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨U, hU, hzu⟩ := mem_sUnion.1 (mem_iInter.1 hzV n)
        exact ⟨f ⁻¹' U, Filter.mem_comap.2 ⟨U, hU.1.mem_nhds hzu, Subset.rfl⟩,
          fun x hx y hy => (hU.2 x hx y hy).trans hn⟩⟩
      obtain ⟨x, hx⟩ := CompleteSpace.complete hC
      exact ⟨x, tendsto_nhds_unique (hf.continuous.continuousAt.mono_left hx) tendsto_comap⟩
  rw [heq]
  exact isClosed_closure.isGδ.inter (IsGδ.iInter_of_isOpen hV)

/-- Projecting a closed set intersected with an open set along a compact fiber
has Gδ complement. -/
theorem gdelta_compl_proj_inter {P I : Type} [TopologicalSpace P] [TopologicalSpace I]
    [CompactSpace I] [PerfectlyNormalSpace (P × I)]
    {C O : Set (P × I)} (hc : IsClosed C) (ho : IsOpen O) :
    IsGδ ((Prod.fst '' (C ∩ O))ᶜ : Set P) := by
  obtain ⟨U, hU, hOc⟩ := ho.isClosed_compl.isGδ.eq_iInter_nat
  have he : O = ⋃ n, (U n)ᶜ := by
    calc
      O = (Oᶜ)ᶜ := (compl_compl O).symm
      _ = (⋂ n, U n)ᶜ := by rw [hOc]
      _ = _ := compl_iInter U
  rw [he, inter_iUnion, image_iUnion, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n =>
    (isClosedMap_fst_of_compactSpace _ (hc.inter (hU n).isClosed_compl)).isOpen_compl

/-- Two complementary clopens of an arbitrary subspace extend to disjoint
ambient open sets. -/
theorem disjoint_open_lifts {Y : Type} [TopologicalSpace Y] [CompletelyNormalSpace Y]
    {S : Set Y} {f : S → Bool} (hf : Continuous f) :
    ∃ A : Bool → Set Y, (∀ b, IsOpen (A b)) ∧ Disjoint (A false) (A true) ∧
      ∀ (x : S) b, x.val ∈ A b ↔ f x = b := by
  let T (b : Bool) : Set S := f ⁻¹' {b}
  have hT (b : Bool) : IsClosed (T b) := (isClopen_discrete {b}).1.preimage hf
  let I (b : Bool) : Set Y := Subtype.val '' T b
  have hD (b : Bool) : Disjoint (I b) (closure (I (!b))) := by
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ hcl
    have hc := IsEmbedding.subtypeVal.closure_eq_preimage_closure_image (T (!b))
    rw [(hT (!b)).closure_eq] at hc
    have hnb : x ∈ T (!b) := by rw [hc]; exact hcl
    exact (Bool.eq_not_self b).1 (hx.symm.trans hnb)
  obtain ⟨L, R, hL, hR, hl, hr, hd⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal (hD true).symm (hD false))
  let A : Bool → Set Y := fun b => if b then R else L
  have hOA (b : Bool) : IsOpen (A b) := by cases b <;> simpa [A]
  have hDA (b : Bool) : Disjoint (A b) (A (!b)) := by
    cases b
    · simpa [A] using hd
    · simpa [A] using hd.symm
  have hs (b : Bool) : I b ⊆ A b := by
    cases b
    · simpa [A] using hl
    · simpa [A] using hr
  refine ⟨A, hOA, hDA false, fun x b => ⟨?_, fun h => hs b ⟨x, h, rfl⟩⟩⟩
  intro hx
  by_contra hn
  have hh : f x = !b := by cases b <;> cases h : f x <;> simp_all
  exact Set.disjoint_left.1 (hDA b) hx (hs (!b) ⟨x, hh, rfl⟩)

/-- A continuous path admits a Gδ graph that picks its first point in a given
closed set in each nonempty fiber. The path need not be injective. -/
theorem first_hit_graph {P Q : Type} [TopologicalSpace P] [MetrizableSpace P]
    [TopologicalSpace Q] [MetrizableSpace Q] {g : unitInterval → Q} (hg : Continuous g)
    {C : Set (P × Q)} (hC : IsClosed C) : ∃ G : Set (P × Q),
    IsGδ G ∧ G ⊆ C ∧
      ∀ p, (∃ t, (p, g t) ∈ C) → ∃! q, (p, q) ∈ G := by
  let Hit : Set (unitInterval × Q) := Prod.fst ''
    {z : (unitInterval × Q) × unitInterval | z.2 ≤ z.1.1 ∧ g z.2 = z.1.2}
  have hHit : IsClosed Hit := isClosedMap_fst_of_compactSpace _
    ((isClosed_le continuous_snd continuous_fst.fst).inter
      (isClosed_eq (hg.comp continuous_snd) continuous_fst.snd))
  have hhit (t : unitInterval) (q : Q) :
      (t, q) ∈ Hit ↔ ∃ s, s ≤ t ∧ g s = q := by
    constructor
    · rintro ⟨⟨⟨a, b⟩, s⟩, h, e⟩
      cases e
      exact ⟨s, h⟩
    · rintro ⟨s, h⟩
      exact ⟨((t, q), s), h, rfl⟩
  let D : Set ((P × Q) × unitInterval) :=
    (fun z : (P × Q) × unitInterval => (z.1.1, g z.2)) ⁻¹' C
  let O : Set ((P × Q) × unitInterval) :=
    (fun z : (P × Q) × unitInterval => (z.2, z.1.2)) ⁻¹' Hitᶜ
  have hD : IsClosed D := hC.preimage (continuous_fst.fst.prodMk (hg.comp continuous_snd))
  have hO : IsOpen O := hHit.isOpen_compl.preimage (continuous_snd.prodMk continuous_fst.snd)
  let G : Set (P × Q) := C ∩ (Prod.fst '' (D ∩ O))ᶜ
  refine ⟨G, hC.isGδ.inter (gdelta_compl_proj_inter hD hO), inter_subset_left, ?_⟩
  intro p hp
  let E : Set unitInterval := (fun t => (p, g t)) ⁻¹' C
  have hE : IsClosed E := hC.preimage (continuous_const.prodMk hg)
  obtain ⟨t, ht, htmin⟩ := hE.isCompact.exists_isLeast hp
  refine ⟨g t, ⟨ht, ?_⟩, ?_⟩
  · rintro ⟨⟨z, s⟩, ⟨hs, hn⟩, e⟩
    cases e
    exact hn ((hhit s (g t)).2 ⟨t, htmin hs, rfl⟩)
  · intro q hq
    have h : (t, q) ∈ Hit := by
      by_contra hn
      exact hq.2 ⟨((p, q), t), ⟨ht, hn⟩, rfl⟩
    obtain ⟨s, hst, hsq⟩ := (hhit t q).1 h
    have hs : s ∈ E := by change (p, g s) ∈ C; rw [hsq]; exact hq.1
    rw [le_antisymm hst (htmin hs)] at hsq
    exact hsq.symm

end
end OMA.Mo427041

namespace OMA.Mo427041

noncomputable section

abbrev CantorCode := ℕ → Bool
abbrev Cube := unitInterval × (ℕ → unitInterval)
abbrev Slot := (ℕ × Bool) ⊕ Unit

scoped instance cantorBoolCompletelyMetrizable : IsCompletelyMetrizableSpace Bool := by
  let : (uniformity Bool).IsCountablyGenerated := by
    change (𝓟 SetRel.id : Filter (Bool × Bool)).IsCountablyGenerated
    infer_instance
  exact IsCompletelyMetrizableSpace.of_completeSpace_metrizable

scoped instance pathConnectedInterval : PathConnectedSpace unitInterval :=
  isPathConnected_iff_pathConnectedSpace.1 <|
    (convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩

def codedOpen {Y : Type} (B : ℕ → Set Y) (c : CantorCode) : Set Y :=
  {y | ∃ i, c i = true ∧ y ∈ B i}

/-- In a second countable space every open set can be described by a binary sequence. -/
theorem exists_open_codes (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] :
    ∃ B : ℕ → Set Y, (∀ i, IsOpen (B i)) ∧
      ∀ O : Set Y, IsOpen O → ∃ c, codedOpen B c = O := by
  classical
  obtain ⟨b, hb, _, hTb⟩ := exists_countable_basis Y
  obtain ⟨B, hB⟩ := (hb.insert ∅).exists_eq_range (show (insert ∅ b).Nonempty from ⟨∅, mem_insert _ _⟩)
  have hMem (i : ℕ) : B i ∈ insert ∅ b := hB.symm ▸ mem_range_self i
  refine ⟨B, fun i => ?_, fun O hO => ?_⟩
  · rcases Set.mem_insert_iff.1 (hMem i) with h | h
    · rw [h]
      exact isOpen_empty
    · exact hTb.isOpen h
  · let c : CantorCode := fun i => decide (B i ⊆ O)
    refine ⟨c, ?_⟩
    ext y
    constructor
    · rintro ⟨i, hi, hy⟩
      exact (of_decide_eq_true hi : B i ⊆ O) hy
    · intro hy
      obtain ⟨U, hU, hyU, hUO⟩ := hTb.isOpen_iff.1 hO y hy
      have hm : U ∈ range B := hB ▸ Set.mem_insert_of_mem ∅ hU
      obtain ⟨i, rfl⟩ := hm
      exact ⟨i, decide_eq_true hUO, hyU⟩

def readCode (p : CantorCode) (k : Slot) : CantorCode := fun i =>
  p (Encodable.encode (k, i))

theorem exists_joint_code (c : Slot → CantorCode) :
    ∃ p : CantorCode, ∀ k, readCode p k = c k := by
  classical
  let e : Slot × ℕ → ℕ := Encodable.encode
  let v : Slot × ℕ → Bool := fun z => c z.1 z.2
  refine ⟨Function.extend e v (fun _ => false), fun k => funext fun i => ?_⟩
  exact Encodable.encode_injective.extend_apply v _ (k, i)

def openCodeRel {Y : Type} (B : ℕ → Set Y) (k : Slot) : Set (CantorCode × Y) :=
  {z | z.2 ∈ codedOpen B (readCode z.1 k)}

theorem isOpen_openCodeRel {Y : Type} [TopologicalSpace Y] (B : ℕ → Set Y)
    (hB : ∀ i, IsOpen (B i)) (k : Slot) : IsOpen (openCodeRel B k) := by
  have heq : openCodeRel B k = ⋃ i, (fun z : CantorCode × Y =>
      z.1 (Encodable.encode (k, i))) ⁻¹' {true} ∩ Prod.snd ⁻¹' B i := by
    ext z
    simp only [openCodeRel, codedOpen, readCode, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      mem_preimage, mem_singleton_iff]
  rw [heq]
  exact isOpen_iUnion fun i =>
    ((isClopen_discrete {true}).2.preimage ((continuous_apply _).comp continuous_fst)).inter
      ((hB i).preimage continuous_snd)

/-- A Borel test on the parameter can be represented by either endpoint of
an interval inside a Polish graph. The other coordinates carry the refinement. -/
theorem flag_graph {P : Type} [t : TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] {M : Set P} (hM : MeasurableSet M) :
    ∃ G : Set (P × Cube), IsGδ G ∧ (∀ p, ∃! q, (p, q) ∈ G) ∧
      ∀ p q, (p, q) ∈ G → ((q.1 : ℝ) < 1 / 2 ↔ p ∉ M) := by
  classical
  let tProd : TopologicalSpace (P × Cube) := inferInstance
  have hmet : @MetrizableSpace (P × Cube) tProd := inferInstance
  obtain ⟨t', hle, hp', hc, ho⟩ := hM.isClopenable
  let D := ℕ → unitInterval
  have hex : ∃ g : P → D, @IsEmbedding P D t' inferInstance g := by
    let := t'
    let : PolishSpace P := hp'
    let := upgradeIsCompletelyMetrizable P
    exact Metric.PiNatEmbed.exists_embedding_to_hilbert_cube
  obtain ⟨g, hg⟩ := hex
  let a : P → unitInterval := fun p => if p ∈ M then 1 else 0
  have ha : @Continuous P unitInterval t' inferInstance a := by
    let := t'
    have hfront : frontier M = ∅ := isClopen_iff_frontier_eq_empty.1 ⟨hc, ho⟩
    exact Continuous.if (p := fun p => p ∈ M) (by simp [hfront]) continuous_const continuous_const
  let F : P → P × Cube := fun p => (p, a p, g p)
  have hid : @Continuous P P t' t id := (@continuous_id_iff_le P t' t).2 hle
  have hap : @Continuous P Cube t' inferInstance (fun p => (a p, g p)) :=
    @Continuous.prodMk unitInterval D P _ _ t' a g ha hg.continuous
  have hF : @Continuous P (P × Cube) t' tProd F :=
    @Continuous.prodMk P Cube P t _ t' id (fun p => (a p, g p)) hid hap
  have hproj : @Continuous (P × Cube) D tProd inferInstance (fun z => z.2.2) :=
    by
      let : TopologicalSpace P := t
      exact continuous_snd.snd
  have hEmb : @IsEmbedding P (P × Cube) t' tProd F :=
    @IsEmbedding.of_comp P (P × Cube) D F (fun z => z.2.2) t' tProd _ hF hproj hg
  refine ⟨range F, @gdelta_range_of_embedding P (P × Cube) t' tProd
    hp'.toIsCompletelyMetrizableSpace hmet F hEmb, ?_, ?_⟩
  · intro p
    refine ⟨(a p, g p), ⟨p, rfl⟩, ?_⟩
    rintro q ⟨r, hr⟩
    have hrp : r = p := congrArg Prod.fst hr
    subst r
    exact (congrArg Prod.snd hr).symm
  · rintro p q ⟨r, hr⟩
    have hrp : r = p := congrArg Prod.fst hr
    have hq : q.1 = a r := (congrArg (fun z : P × Cube => z.2.1) hr).symm
    subst r
    rw [hq]
    by_cases hp : p ∈ M <;> norm_num [a, hp]

/-- The profile of a coded host point is tested against the coded open set.
The test is Borel by Lusin–Souslin on the open subset of the product. -/
theorem measurable_profile_test {P U : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] [TopologicalSpace U] [PolishSpace U]
    {j : U → CantorCode} (hj : Continuous j) (hji : Injective j)
    {O : Set (P × U)} (hO : IsOpen O) {b : P → CantorCode} (hb : Measurable b) :
    MeasurableSet {p : P | ∃ u, (p, u) ∈ O ∧ j u = b p} := by
  let F : P × U → P × CantorCode := fun z => (z.1, j z.2)
  have hF : Continuous F := continuous_fst.prodMk (hj.comp continuous_snd)
  have hFi : Injective F := by
    intro x y h
    change (x.1, j x.2) = (y.1, j y.2) at h
    have hp : x.1 = y.1 := congrArg (fun z : P × CantorCode => z.1) h
    have hq : j x.2 = j y.2 := congrArg (fun z : P × CantorCode => z.2) h
    exact Prod.ext hp (hji hq)
  let : PolishSpace O := hO.polishSpace
  have hI : MeasurableSet (F '' O) := by
    rw [image_eq_range]
    exact measurableSet_range_of_continuous_injective (hF.comp continuous_subtype_val)
      (hFi.comp Subtype.coe_injective)
  have heq : {p : P | ∃ u, (p, u) ∈ O ∧ j u = b p} =
      (fun p => (p, b p)) ⁻¹' (F '' O) := by
    ext p
    constructor
    · rintro ⟨u, hu, he⟩
      exact ⟨(p, u), hu, Prod.ext rfl he⟩
    · rintro ⟨⟨r, u⟩, hu, he⟩
      have hrp : r = p := congrArg Prod.fst he
      subst r
      exact ⟨u, hu, congrArg Prod.snd he⟩
  rw [heq]
  exact (measurable_id.prodMk hb) hI

end
end OMA.Mo427041

namespace OMA.Mo427041

/-- Glue one-point fibers on the stratum of the least witnessing open
set, using the fallback graph outside the union of the witness sets. -/
theorem patch_graph {P Q : Type} [TopologicalSpace P] [MetrizableSpace P]
    [TopologicalSpace Q] {V : Set P} (hV : IsClosed V)
    {O : ℕ → Set P} (hO : ∀ i, IsOpen (O i)) {G₀ : Set (P × Q)} (hG₀ : IsGδ G₀)
    (huniq₀ : ∀ p, ∃! q, (p, q) ∈ G₀)
    {G : ℕ → Set (P × Q)} (hG : ∀ i, IsGδ (G i))
    (huniq : ∀ i p, p ∈ V → p ∈ O i → ∃! q, (p, q) ∈ G i) :
    ∃ S : Set (P × Q), IsGδ S ∧ (∀ p ∈ V, ∃! q, (p, q) ∈ S) ∧
      ∀ p q, (p, q) ∈ S ↔ p ∈ V ∧
        ((∀ i, p ∉ O i) → (p, q) ∈ G₀) ∧
        (∀ i, p ∈ O i → (∀ j < i, p ∉ O j) → (p, q) ∈ G i) := by
  classical
  let N : Set P := ⋃ i, O i
  let L (i : ℕ) : Set P := O i \ ⋃ j < i, O j
  let S : Set (P × Q) := (Prod.fst ⁻¹' V) ∩
    ((Prod.fst ⁻¹' N ∪ G₀) ∩ ⋂ i, Prod.fst ⁻¹' (L i)ᶜ ∪ G i)
  have hL (i : ℕ) : IsGδ (L i)ᶜ := by
    have heq : (L i)ᶜ = (O i)ᶜ ∪ ⋃ j < i, O j := by
      ext p
      simp only [L, mem_compl_iff, Set.mem_sdiff, mem_union, not_and, not_not, imp_iff_not_or]
    rw [heq]
    exact (hO i).isClosed_compl.isGδ.union
      ((isOpen_biUnion fun j _ => hO j).isGδ)
  have hS : IsGδ S :=
    (hV.isGδ.preimage continuous_fst).inter
      (((isOpen_iUnion hO).isGδ.preimage continuous_fst).union hG₀ |>.inter
        (IsGδ.iInter fun i => ((hL i).preimage continuous_fst).union (hG i)))
  have hLmem (i : ℕ) (p : P) : p ∈ L i ↔ p ∈ O i ∧ ∀ j < i, p ∉ O j := by
    simp only [L, Set.mem_sdiff, mem_iUnion, not_exists]
  have hSmem (p : P) (q : Q) :
      (p, q) ∈ S ↔ p ∈ V ∧ ((∀ i, p ∉ O i) → (p, q) ∈ G₀) ∧
        ∀ i, p ∈ O i → (∀ j < i, p ∉ O j) → (p, q) ∈ G i := by
    change (p ∈ V ∧ (p ∈ N ∨ (p, q) ∈ G₀) ∧
      (p, q) ∈ ⋂ i, Prod.fst ⁻¹' (L i)ᶜ ∪ G i) ↔ _
    simp only [N, mem_iUnion, mem_iInter, mem_union, mem_preimage, mem_compl_iff, hLmem]
    constructor
    · rintro ⟨hp, hg₀, hg⟩
      refine ⟨hp, fun hn => hg₀.resolve_left (fun ⟨i, hi⟩ => hn i hi), ?_⟩
      exact fun i hi hm => (hg i).resolve_left (fun h => h ⟨hi, hm⟩)
    · rintro ⟨hp, hg₀, hg⟩
      refine ⟨hp, ?_, ?_⟩
      · by_cases h : ∃ i, p ∈ O i
        · exact Or.inl h
        · exact Or.inr (hg₀ fun i hi => h ⟨i, hi⟩)
      · intro i
        by_cases h : p ∈ O i ∧ ∀ j < i, p ∉ O j
        · exact Or.inr (hg i h.1 h.2)
        · exact Or.inl h
  refine ⟨S, hS, ?_, hSmem⟩
  intro p hp
  by_cases hs : ∃ i, p ∈ O i
  · let n := Nat.find hs
    have hn : p ∈ O n := Nat.find_spec hs
    have hmin : ∀ j < n, p ∉ O j := fun _ hj => Nat.find_min hs hj
    obtain ⟨q, hq, hu⟩ := huniq n p hp hn
    refine ⟨q, (hSmem p q).2 ⟨hp, fun h => (h n hn).elim, ?_⟩,
      fun r hr => hu r ((hSmem p r).1 hr |>.2.2 n hn hmin)⟩
    intro i hi hi'
    have heq : i = n := le_antisymm (not_lt.1 fun h => hi' n h hn) (Nat.find_min' hs hi)
    simpa [heq] using hq
  · have hn : ∀ i, p ∉ O i := fun i hi => hs ⟨i, hi⟩
    obtain ⟨q, hq, hu⟩ := huniq₀ p
    refine ⟨q, (hSmem p q).2 ⟨hp, fun _ => hq, fun i hi _ => (hn i hi).elim⟩,
      fun r hr => hu r ((hSmem p r).1 hr |>.2.1 hn)⟩

end OMA.Mo427041

namespace OMA.Mo427041

/-- A countable open cover detects precisely the parameters where some test
has both sides nonempty. On admissible parameters, each witness gives a graph
point outside both sides of the test. -/
theorem witness_graphs {P Q : Type} [TopologicalSpace P] [MetrizableSpace P]
    [TopologicalSpace Q] [MetrizableSpace Q] [SeparableSpace Q] [PathConnectedSpace Q]
    {V : Set P} (W : ℕ → Bool → Set (P × Q)) (hW : ∀ n b, IsOpen (W n b))
    (hD : ∀ p ∈ V, ∀ n,
      Disjoint ((fun q : Q => (p, q)) ⁻¹' W n false) ((fun q : Q => (p, q)) ⁻¹' W n true)) :
    ∃ (O : ℕ → Set P) (G : ℕ → Set (P × Q)) (k : ℕ → ℕ),
      (∀ i, IsOpen (O i)) ∧ (∀ i, IsGδ (G i)) ∧
      (∀ i p, p ∈ V → p ∈ O i → ∃! q, (p, q) ∈ G i) ∧
      (∀ i, G i ⊆ (W (k i) false ∪ W (k i) true)ᶜ) ∧
      (∀ n p, (∃ q, (p, q) ∈ W n false) → (∃ q, (p, q) ∈ W n true) → ∃ i, p ∈ O i) := by
  classical
  have : Nonempty Q := PathConnectedSpace.nonempty
  obtain ⟨u, hu⟩ := exists_dense_seq Q
  obtain ⟨w, hw⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  let k (i : ℕ) := (w i).1
  let l (i : ℕ) := u (w i).2.1
  let r (i : ℕ) := u (w i).2.2
  let O (i : ℕ) : Set P :=
    ((fun p => (p, l i)) ⁻¹' W (k i) false) ∩ ((fun p => (p, r i)) ⁻¹' W (k i) true)
  let C (i : ℕ) : Set (P × Q) := (W (k i) false ∪ W (k i) true)ᶜ
  let g (i : ℕ) : Path (l i) (r i) := (PathConnectedSpace.joined (l i) (r i)).somePath
  have hO (i : ℕ) : IsOpen (O i) :=
    ((hW _ _).preimage (continuous_id.prodMk continuous_const)).inter
      ((hW _ _).preimage (continuous_id.prodMk continuous_const))
  have hC (i : ℕ) : IsClosed (C i) := ((hW _ _).union (hW _ _)).isClosed_compl
  have hFirst (i : ℕ) : ∃ H : Set (P × Q), IsGδ H ∧ H ⊆ C i ∧
      ∀ p, (∃ t, (p, g i t) ∈ C i) → ∃! q, (p, q) ∈ H :=
    first_hit_graph (g i).continuous (hC i)
  choose G hG hSub hSel using hFirst
  refine ⟨O, G, k, hO, hG, ?_, hSub, ?_⟩
  · intro i p hp ho
    apply hSel i p
    by_contra hn
    let A (b : Bool) : Set unitInterval := (fun t => (p, g i t)) ⁻¹' W (k i) b
    have ha (b : Bool) : IsOpen (A b) :=
      (hW _ _).preimage (continuous_const.prodMk (g i).continuous)
    have hd : Disjoint (A false) (A true) := by
      refine Set.disjoint_left.2 fun t h₀ h₁ => ?_
      have hx : g i t ∈ (fun q : Q => (p, q)) ⁻¹' W (k i) false := h₀
      have hy : g i t ∈ (fun q : Q => (p, q)) ⁻¹' W (k i) true := h₁
      exact Set.disjoint_left.1 (hD p hp (k i)) hx hy
    have hcov : (univ : Set unitInterval) ⊆ A false ∪ A true := by
      intro t _
      by_contra ht
      exact hn ⟨t, ht⟩
    have h₀ : (0 : unitInterval) ∈ A false := by
      change (p, g i 0) ∈ W _ _
      rw [(g i).source]
      exact ho.1
    have h₁ : (1 : unitInterval) ∈ A true := by
      change (p, g i 1) ∈ W _ _
      rw [(g i).target]
      exact ho.2
    have hh := isPreconnected_univ.subset_left_of_subset_union
      (ha false) (ha true) hd hcov ⟨0, mem_univ _, h₀⟩
    exact Set.disjoint_left.1 hd (hh (mem_univ (1 : unitInterval))) h₁
  · intro n p h₀ h₁
    obtain ⟨a, ha⟩ := hu.exists_mem_open
      ((hW n false).preimage (continuous_const.prodMk (continuous_id : Continuous (id : Q → Q))))
      h₀
    obtain ⟨b, hb⟩ := hu.exists_mem_open
      ((hW n true).preimage (continuous_const.prodMk (continuous_id : Continuous (id : Q → Q))))
      h₁
    obtain ⟨i, hi⟩ := hw (n, a, b)
    refine ⟨i, ?_⟩
    change (p, u (w i).2.1) ∈ W (w i).1 false ∧ (p, u (w i).2.2) ∈ W (w i).1 true
    rw [hi]
    exact ⟨ha, hb⟩

end OMA.Mo427041

namespace OMA.Mo427041

/-- For a Polish host carrying a continuous Cantor injection, the diagonal
graph yields a totally separated Polish space that does not embed into it. -/
private theorem diagonal {U : Type} [TopologicalSpace U] [PolishSpace U]
    {j : U → CantorCode} (hj : Continuous j) (hji : Injective j) :
    ∃ (X : Type) (_ : TopologicalSpace X), PolishSpace X ∧ S_mo_427041.TotallyDisconnected X ∧
      ¬ (∃ f : X → U, IsEmbedding f) := by
  classical
  let : IsCompletelyMetrizableSpace Bool := cantorBoolCompletelyMetrizable
  let P := CantorCode
  let : PolishSpace P := by
    change PolishSpace (ℕ → Bool)
    exact PolishSpace.mk
  let A := P × Cube
  obtain ⟨B, hB, hBcover⟩ := exists_open_codes A
  obtain ⟨B', hB', hB'cover⟩ := exists_open_codes U
  let W (n : ℕ) (z : Bool) : Set A :=
    (fun x : A => (x.1, x)) ⁻¹' openCodeRel B (.inl (n, z))
  have hW (n : ℕ) (z : Bool) : IsOpen (W n z) :=
    (isOpen_openCodeRel B hB _).preimage (continuous_fst.prodMk continuous_id)
  let Ohost : Set (P × U) := openCodeRel B' (.inr ())
  have hOhost : IsOpen Ohost := isOpen_openCodeRel B' hB' _
  -- Admissibility of a code is closed, since simultaneous membership is open.
  let V : Set P := ⋂ n, ⋂ q : Cube,
    (fun p : P => (p, q)) ⁻¹' (W n false ∩ W n true)ᶜ
  have hV : IsClosed V := isClosed_iInter fun n => isClosed_iInter fun _ =>
    ((hW n false).inter (hW n true)).isClosed_compl.preimage
      (continuous_id.prodMk continuous_const)
  have hVdisj (p : P) (hp : p ∈ V) (n : ℕ) :
      Disjoint ((fun q : Cube => (p, q)) ⁻¹' W n false)
        ((fun q : Cube => (p, q)) ⁻¹' W n true) := Set.disjoint_left.2 fun q h₀ h₁ =>
    (mem_iInter.1 (mem_iInter.1 hp n) q) ⟨h₀, h₁⟩
  obtain ⟨O, G, k, hO, hG, hGuniq, hGsub, hwitness⟩ := witness_graphs W hW hVdisj
  -- The profile uses the true side of each test whenever it is nonempty.
  let Bprof (n : ℕ) : Set P := Prod.fst '' W n true
  have hBprof (n : ℕ) : IsOpen (Bprof n) := isOpenMap_fst _ (hW n true)
  have hprof (n : ℕ) (p : P) : p ∈ Bprof n ↔ ∃ q, (p, q) ∈ W n true := by
    constructor
    · rintro ⟨⟨r, q⟩, h, rfl⟩
      exact ⟨q, h⟩
    · rintro ⟨q, h⟩
      exact ⟨(p, q), h, rfl⟩
  let b : P → CantorCode := fun p n => if p ∈ Bprof n then true else false
  have hb : Measurable b := measurable_pi_lambda b fun n =>
    Measurable.ite (hBprof n).measurableSet measurable_const measurable_const
  let Test : Set P := {p | ∃ u, (p, u) ∈ Ohost ∧ j u = b p}
  have hTest : MeasurableSet Test := measurable_profile_test hj hji hOhost hb
  obtain ⟨G₀, hG₀, hG₀uniq, hflag⟩ := flag_graph hTest
  obtain ⟨S, hS, hSuniq, hSmem⟩ := patch_graph hV hO hG₀ hG₀uniq hG hGuniq
  have hsep : S_mo_427041.TotallyDisconnected S := by
    apply totallyDisconnected_of_cantor_injection (f := fun x : S => x.val.1)
      (continuous_fst.comp continuous_subtype_val)
    rintro ⟨⟨p, q⟩, hq⟩ ⟨⟨r, s⟩, hs⟩ he
    change p = r at he
    subst r
    obtain ⟨t, _, hu⟩ := hSuniq p ((hSmem p q).1 hq).1
    have hqs : q = s := (hu q hq).trans (hu s hs).symm
    subst s
    rfl
  refine ⟨S, inferInstance, polish_of_gdelta hS, hsep, ?_⟩
  rintro ⟨f, hf⟩
  -- An assumed embedding supplies disjoint ambient lifts for the bits
  -- and an open set of the host for the lower half of the first coordinate.
  have hLift (n : ℕ) : ∃ L : Bool → Set A, (∀ z, IsOpen (L z)) ∧
      Disjoint (L false) (L true) ∧ ∀ (x : S) z, x.val ∈ L z ↔ j (f x) n = z :=
    disjoint_open_lifts ((continuous_apply n).comp (hj.comp hf.continuous))
  choose L hLopen hLdisj hLmem using hLift
  let Lower : Set S := {x | (x.val.2.1 : ℝ) < 1 / 2}
  have hc : Continuous (fun x : S => (x.val.2.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val.snd.fst
  obtain ⟨N, hN, hNpre⟩ :=
    hf.isInducing.isOpen_iff.1 (show IsOpen Lower from isOpen_lt hc continuous_const)
  choose cs hcs using fun n z => hBcover (L n z) (hLopen n z)
  obtain ⟨cN, hcN⟩ := hB'cover N hN
  let slots : Slot → CantorCode := Sum.elim (fun nz => cs nz.1 nz.2) (fun _ => cN)
  obtain ⟨p, hp⟩ := exists_joint_code slots
  have hCode (n : ℕ) (z : Bool) (q : Cube) : (p, q) ∈ W n z ↔ (p, q) ∈ L n z := by
    change (p, q) ∈ codedOpen B (readCode p (.inl (n, z))) ↔ _
    rw [hp]
    change (p, q) ∈ codedOpen B (cs n z) ↔ _
    rw [hcs]
  have hHost (u : U) : (p, u) ∈ Ohost ↔ u ∈ N := by
    change u ∈ codedOpen B' (readCode p (.inr ())) ↔ _
    rw [hp]
    change u ∈ codedOpen B' cN ↔ _
    rw [hcN]
  have hpV : p ∈ V := by
    apply mem_iInter.2
    intro n
    apply mem_iInter.2
    intro q h
    exact Set.disjoint_left.1 (hLdisj n) ((hCode n false q).1 h.1) ((hCode n true q).1 h.2)
  obtain ⟨q, hq, _⟩ := hSuniq p hpV
  let x : S := ⟨(p, q), hq⟩
  have hBit (n : ℕ) (z : Bool) : (p, q) ∈ W n z ↔ j (f x) n = z :=
    (hCode n z q).trans (hLmem n x z)
  have hquiet : ∀ i, p ∉ O i := by
    by_contra! he
    let i := Nat.find he
    have hGi := ((hSmem p q).1 hq).2.2 i (Nat.find_spec he) (fun _ ht => Nat.find_min he ht)
    have hHole := hGsub i hGi
    cases e : j (f x) (k i)
    · exact hHole (Or.inl ((hBit (k i) false).2 e))
    · exact hHole (Or.inr ((hBit (k i) true).2 e))
  have hProfile : j (f x) = b p := by
    funext n
    cases e : j (f x) n
    · have hno : p ∉ Bprof n := by
        intro hyes
        obtain ⟨i, hi⟩ := hwitness n p ⟨q, (hBit n false).2 e⟩ ((hprof n p).1 hyes)
        exact hquiet i hi
      simp only [b, if_neg hno]
    · have hyes : p ∈ Bprof n := (hprof n p).2 ⟨q, (hBit n true).2 e⟩
      simp only [b, if_pos hyes]
  have hOpp : ((q.1 : ℝ) < 1 / 2) ↔ p ∉ Test :=
    hflag p q (((hSmem p q).1 hq).2.1 hquiet)
  have hSame : p ∈ Test ↔ ((q.1 : ℝ) < 1 / 2) := by
    constructor
    · rintro ⟨u, hu, he⟩
      have heu : u = f x := hji (he.trans hProfile.symm)
      have hm : x ∈ f ⁻¹' N := by
        change f x ∈ N
        rw [← heu]
        exact (hHost u).1 hu
      rw [hNpre] at hm
      exact hm
    · intro hlt
      have hm : x ∈ Lower := hlt
      rw [← hNpre] at hm
      exact ⟨f x, (hHost _).2 hm, hProfile⟩
  by_cases ht : p ∈ Test
  · exact (hOpp.1 (hSame.1 ht)) ht
  · exact ht (hSame.2 (hOpp.2 ht))

end OMA.Mo427041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427041.main) := by
  rintro ⟨U, t, hp, hs, hu⟩
  obtain ⟨j, hj, hji⟩ := OMA.Mo427041.exists_cantor_injection U hs
  obtain ⟨X, tx, hpX, hsX, hno⟩ := OMA.Mo427041.diagonal hj hji
  exact hno (hu X hpX hsX)
