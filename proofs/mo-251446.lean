import OMAStatements.S_mo_251446

-- Problem: mo-251446
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_251446

namespace MonomialSwaps

variable {n d : ℕ}

def key (e : Mono n d) : Lex (Fin n → ℕ) := toLex e.val

lemma raise_lt (e : Mono n d) (i j : Fin n) (hij : i < j) (hj : 0 < e.val j) :
    key e < key (raiseMove e i j hij hj) := by
  change lexLt e (raiseMove e i j hij hj)
  refine ⟨i, ?_, ?_⟩
  · intro m hm
    simp [raiseMove, hm.ne, (hm.trans hij).ne]
  · simp [raiseMove]

lemma lex_stable (L : Finset (Mono n d)) (hL : IsLexSegment L) : StronglyStable L :=
  fun e he i j hij hj => hL e he _ (raise_lt e i j hij hj)

lemma mono_finite : Finite (Mono n d) := by
  have bound (e : Mono n d) (i : Fin n) : e.val i ≤ d := by
    exact (Finset.single_le_sum (f := e.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq e.property
  refine Finite.of_injective (fun e : Mono n d => fun i : Fin n =>
    (⟨e.val i, Nat.lt_succ_of_le (bound e i)⟩ : Fin (d + 1))) ?_
  intro a b h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

lemma segment [Fintype (Mono n d)] (k : ℕ) (hk : k ≤ Fintype.card (Mono n d)) :
    ∃ L : Finset (Mono n d), IsLexSegment L ∧ L.card = k := by
  induction k with
  | zero => exact ⟨∅, by simp [IsLexSegment], rfl⟩
  | succ k ih =>
    obtain ⟨L, hL, hcard⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (Finset.univ \ L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ L),
        Finset.card_univ, hcard]
      omega
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ key hne
    refine ⟨insert x L, ?_, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, hcard]⟩
    intro a ha b hab
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp ha with rfl | ha
    · by_contra hb
      exact not_lt_of_ge (hmax b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩)) hab
    · exact hL a ha b hab

-- Remove the least extra monomial and insert the greatest missing one.
lemma stable_exchange {S L : Finset (Mono n d)} (hS : StronglyStable S) (hL : IsLexSegment L)
    {x y : Mono n d} (hx : x ∉ L) (hy : y ∈ L)
    (hmin : ∀ z ∈ S \ L, key x ≤ key z)
    (hmax : ∀ z ∈ L \ S, key z ≤ key y) :
    StronglyStable (insert y (S.erase x)) := by
  intro e he i j hij hj
  have hlt := raise_lt e i j hij hj
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_insert.mp he with rfl | he
  · have hmem := hL e hy (raiseMove e i j hij hj) hlt
    refine Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hmem), ?_⟩
    by_contra h
    exact (not_le_of_gt hlt) (hmax _ (Finset.mem_sdiff.mpr ⟨hmem, h⟩))
  · have hs := (Finset.mem_erase.mp he).2
    refine Finset.mem_erase.mpr ⟨?_, hS e hs i j hij hj⟩
    intro h
    subst x
    have hn : e ∉ L := fun h => hx (hL e h _ hlt)
    exact (not_le_of_gt hlt) (hmin e (Finset.mem_sdiff.mpr ⟨hs, hn⟩))

lemma connect (S L : Finset (Mono n d)) (hS : StronglyStable S) (hL : IsLexSegment L)
    (hc : S.card = L.card) : Connected S L := by
  by_cases h : S ⊆ L
  · have heq := Finset.eq_of_subset_of_card_le h hc.ge
    subst L
    exact Connected.refl S hS
  have hs := Finset.sdiff_nonempty.mpr h
  have hl : (L \ S).Nonempty := Finset.card_pos.mp
    ((Finset.card_sdiff_comm hc) ▸ Finset.card_pos.mpr hs)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ key hs
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ key hl
  obtain ⟨hxS, hxL⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyL, hyS⟩ := Finset.mem_sdiff.mp hy
  have ht := stable_exchange hS hL hxL hyL hmin hmax
  have htcard : (insert y (S.erase x)).card = L.card := by
    rw [Finset.card_insert_of_notMem (fun h => hyS (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hxS]
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨x, hxS⟩)
    omega
  exact Connected.step hS ht ⟨x, hxS, y, hyS, rfl⟩ (connect _ L ht hL htcard)
termination_by (S \ L).card
decreasing_by
  apply Finset.card_lt_card
  simp only [Finset.ssubset_def, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_erase]
  grind

end MonomialSwaps

open MonomialSwaps

theorem OMA.solution : type_of% @OMA.S_mo_251446.main := by
  refine ⟨lex_stable, connect, ?_⟩
  intro n d S T hS hT hc
  letI : Finite (Mono n d) := mono_finite
  letI := Fintype.ofFinite (Mono n d)
  obtain ⟨L, hL, hcard⟩ := segment S.card (Finset.card_le_univ S)
  exact ⟨L, hL, connect S L hS hL hcard.symm, connect T L hT hL (hcard.trans hc).symm⟩
