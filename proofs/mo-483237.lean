import OMAStatements.S_mo_483237

-- Problem: mo-483237
-- Credit: @apullin

open Set Topology

private theorem liftOverRange {U B T : Type*} [TopologicalSpace U] [TopologicalSpace B]
    [TopologicalSpace T] {j : U → B} {f : T → B} (hj : Continuous j)
    {g : range j → f ⁻¹' range j} (hg : Continuous g)
    (hr : ∀ y : range j, f (g y).1 = y.1)
    (hl : ∀ x : f ⁻¹' range j, g ⟨f x.1, x.2⟩ = x) :
    ∃ t : U → T, Continuous t ∧ f ∘ t = j ∧ range t = f ⁻¹' range j ∧
      ∀ k : U → T, f ∘ k = j → k = t := by
  let t : U → T := fun u => (g ⟨j u, mem_range_self u⟩).1
  have fiber (u : U) (x : T) (h : f x = j u) : t u = x := by
    let p : f ⁻¹' range j := ⟨x, u, h.symm⟩
    have e : (⟨j u, mem_range_self u⟩ : range j) = ⟨f p.1, p.2⟩ := Subtype.ext h.symm
    exact congrArg Subtype.val ((congrArg g e).trans (hl p))
  refine ⟨t, ?_, funext (fun u => hr ⟨j u, mem_range_self u⟩), ?_, ?_⟩
  · exact continuous_subtype_val.comp (hg.comp (hj.subtype_mk fun u => mem_range_self u))
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact (g ⟨j u, mem_range_self u⟩).2
    · rintro ⟨u, hu⟩
      exact ⟨u, fiber u x hu.symm⟩
  · intro k hk
    exact funext fun u => (fiber u (k u) (congrFun hk u)).symm

private theorem valuation_compl_union {X : Type*} (chi : Set X → ℤ) (A B : Set X)
    (h : ∀ S T, chi (S ∪ T) + chi (S ∩ T) = chi S + chi T) (h0 : chi ∅ = 0) :
    chi (A ∪ B)ᶜ = chi univ - chi A - chi B + chi (A ∩ B) := by
  have hc := h (A ∪ B) (A ∪ B)ᶜ
  rw [union_compl_self, inter_compl_self, h0] at hc
  have hab := h A B
  omega

theorem OMA.solution : type_of% @OMA.S_mo_483237.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U B T _ _ _ j f hj hf hg
    obtain ⟨g, hgc, hr, hl⟩ := hg
    obtain ⟨t, ht, hft, hrt, uniq⟩ := liftOverRange hj.continuous hgc hr hl
    refine ⟨⟨t, ⟨hft, hrt⟩, fun k hk => uniq k hk.1⟩, ?_⟩
    intro k hk _
    rw [uniq k hk]
    have ho : IsOpen (range t) := hrt.symm ▸ hj.isOpen_range.preimage hf
    have he : IsEmbedding t := IsEmbedding.of_comp ht hf (by rw [hft]; exact hj.isEmbedding)
    exact ⟨⟨he, ho⟩, ho.isClosed_compl, by rw [hrt, preimage_compl], Dense.interior_compl⟩
  · intro B T _ _ f _ hf hs
    exact hs.compactSpace hf
  · intro X m D
    exact compl_iUnion D
  · intro X chi A B
    exact valuation_compl_union chi A B
