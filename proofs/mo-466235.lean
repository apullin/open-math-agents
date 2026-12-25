import OMAStatements.S_mo_466235

-- Problem: mo-466235
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_466235

namespace MakerGame

variable {C : Type} {Lines : Set (Finset C)} {M B : Set C}

lemma free_left (h : (Free M B).Infinite) (a : C) : (Free (insert a M) B).Infinite := by
  apply (h.sdiff (Set.finite_singleton a)).mono
  simp [Free, Set.subset_def]
  tauto

lemma free_right (h : (Free M B).Infinite) (b : C) : (Free M (insert b B)).Infinite := by
  apply (h.sdiff (Set.finite_singleton b)).mono
  simp [Free, Set.subset_def]
  tauto

lemma extend {n m : ℕ} (h : WinIn Lines n M B) (hle : n ≤ m) : WinIn Lines m M B := by
  induction n generalizing m M B with
  | zero => simp [WinIn] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [WinIn] at h ⊢
      obtain ⟨a, ha, hnow | hstep⟩ := h
      · exact ⟨a, ha, .inl hnow⟩
      · exact ⟨a, ha, .inr fun b hb => ih (hstep b hb) (Nat.le_of_succ_le_succ hle)⟩

lemma toWins {n : ℕ} (h : WinIn Lines n M B) : Wins Lines M B := by
  induction n generalizing M B with
  | zero => simp [WinIn] at h
  | succ n ih =>
    rw [WinIn] at h
    obtain ⟨a, ha, hnow | hstep⟩ := h
    · exact .now M B a ha hnow
    · exact .step M B a ha fun b hb => ih (hstep b hb)

def Supported (P : Set C → Set C → Prop) (M B : Set C) (S : Finset C) : Prop :=
  ∀ M' B' : Set C, M ∩ S ⊆ M' → B' ∩ S ⊆ B → (Free M' B').Infinite → P M' B'

-- Only replies in the support of a default continuation can disrupt it.
lemma replies {P : Set C → Set C → Prop} (hf : (Free M B).Infinite)
    (h : ∀ b ∈ Free M B, ∃ S, Supported P M (insert b B) S) :
    ∃ S, Supported (fun X Y => ∀ b ∈ Free X Y, P X (insert b Y)) M B S := by
  classical
  obtain ⟨d, hd⟩ := hf.nonempty
  choose! S hS using h
  refine ⟨S d ∪ (S d).biUnion S, ?_⟩
  intro X Y hX hY hi b hb
  have useReply (r : C) (hr : r ∈ Free M B) (hs : S r ⊆ S d ∪ (S d).biUnion S)
      (hok : b ∈ S r → b ∈ insert r B) : P X (insert b Y) := by
    apply hS r hr X (insert b Y) _ _ (free_right hi b)
    · exact fun _ hx => hX ⟨hx.1, hs hx.2⟩
    · rintro x ⟨hx, hxs⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hok hxs
      · exact Set.mem_insert_of_mem _ (hY ⟨hx, hs hxs⟩)
  by_cases hlegal : b ∈ S d ∧ b ∈ Free M B
  · exact useReply b hlegal.2
      (fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hlegal.1, hx⟩))
      (fun _ => Set.mem_insert _ _)
  · apply useReply d hd (Finset.subset_union_left)
    intro hbd
    apply Set.mem_insert_of_mem
    by_contra hB
    apply hlegal
    refine ⟨hbd, ?_⟩
    rintro (hm | hB')
    · exact hb (Or.inl (hX ⟨hm, Finset.mem_union_left _ hbd⟩))
    · exact hB hB'

lemma maker {P : Set C → Set C → Prop} {a : C} (ha : a ∈ Free M B)
    (h : ∃ S, Supported P (insert a M) B S) :
    ∃ S, Supported (fun X Y => ∃ x ∈ Free X Y, P (insert x X) Y) M B S := by
  classical
  obtain ⟨S, hS⟩ := h
  refine ⟨insert a S, ?_⟩
  intro X Y hX hY hi
  have pick : ∃ x ∈ Free X Y, a ∈ insert x X := by
    by_cases hax : a ∈ X
    · obtain ⟨x, hx⟩ := hi.nonempty
      exact ⟨x, hx, Set.mem_insert_of_mem _ hax⟩
    · refine ⟨a, ?_, Set.mem_insert _ _⟩
      rintro (hax' | hay)
      · exact hax hax'
      · exact ha (Or.inr (hY ⟨hay, Finset.mem_insert_self _ _⟩))
  obtain ⟨x, hx, hax⟩ := pick
  refine ⟨x, hx, hS _ _ ?_ ?_ (free_left hi x)⟩
  · rintro t ⟨ht, hts⟩
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact hax
    · exact Set.mem_insert_of_mem _ (hX ⟨ht, Finset.mem_insert_of_mem hts⟩)
  · exact fun _ ht => hY ⟨ht.1, Finset.mem_insert_of_mem ht.2⟩

lemma support {n : ℕ} (hf : (Free M B).Infinite) (hw : WinIn Lines n M B) :
    ∃ S, Supported (WinIn Lines n) M B S := by
  induction n generalizing M B with
  | zero => simp [WinIn] at hw
  | succ n ih =>
    rw [WinIn] at hw
    obtain ⟨a, ha, h⟩ := hw
    let P := fun (X Y : Set C) => (∃ L ∈ Lines, (L : Set C) ⊆ X) ∨
      ∀ b ∈ Free X Y, WinIn Lines n X (insert b Y)
    suffices hP : ∃ S, Supported P (insert a M) B S by
      obtain ⟨S, hS⟩ := maker ha hP
      refine ⟨S, ?_⟩
      intro X Y hX hY hi
      rw [WinIn]
      exact hS X Y hX hY hi
    rcases h with ⟨L, hL, hsub⟩ | hstep
    · refine ⟨L, ?_⟩
      intro X Y hX _ _
      exact Or.inl ⟨L, hL, fun _ ht => hX ⟨hsub ht, ht⟩⟩
    · have hi := free_left hf a
      obtain ⟨S, hS⟩ := replies (P := WinIn Lines n) hi
        (fun b hb => ih (free_right hi b) (hstep b hb))
      refine ⟨S, ?_⟩
      intro X Y hX hY hfree
      exact Or.inr (hS X Y hX hY hfree)

-- The default bound works off S, so only finitely many bounds need to be combined.
lemma uniform (hf : (Free M B).Infinite)
    (h : ∀ b ∈ Free M B, ∃ n, WinIn Lines n M (insert b B)) :
    ∃ n, ∀ b ∈ Free M B, WinIn Lines n M (insert b B) := by
  classical
  choose! n hn using h
  obtain ⟨d, hd⟩ := hf.nonempty
  obtain ⟨S, hS⟩ := support (free_right hf d) (hn d hd)
  refine ⟨max (n d) (S.sup n), ?_⟩
  intro b hb
  by_cases hs : b ∈ S
  · exact extend (hn b hb) (le_max_of_le_right (Finset.le_sup hs))
  · apply extend _ (le_max_left _ _)
    apply hS M (insert b B) Set.inter_subset_left _ (free_right hf b)
    rintro t ⟨ht, hts⟩
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact (hs hts).elim
    · exact Set.mem_insert_of_mem _ ht

lemma bounded (hf : (Free M B).Infinite) (hw : Wins Lines M B) :
    ∃ n, WinIn Lines n M B := by
  induction hw with
  | now M B a ha h =>
    exact ⟨1, by rw [WinIn]; exact ⟨a, ha, .inl h⟩⟩
  | step M B a ha _ ih =>
    have hi := free_left hf a
    obtain ⟨n, hn⟩ := uniform hi (fun b hb => ih b hb (free_right hi b))
    exact ⟨n + 1, by rw [WinIn]; exact ⟨a, ha, .inr hn⟩⟩

lemma win_iff (hf : (Free M B).Infinite) : Wins Lines M B ↔ ∃ n, WinIn Lines n M B :=
  ⟨bounded hf, fun ⟨_, hw⟩ => toWins hw⟩

lemma at_union {T : Type} [Preorder T] [IsDirected T (· ≤ ·)] [Nonempty T]
    (M B : T → Set C) (hm : Monotone M)
    (hf : (Free (⋃ t, M t) (⋃ t, B t)).Infinite)
    (hn : ∀ t, ¬ Wins Lines (M t) (B t)) : ¬ Wins Lines (⋃ t, M t) (⋃ t, B t) := by
  intro hw
  obtain ⟨n, hw⟩ := bounded hf hw
  obtain ⟨S, hS⟩ := support hf hw
  have hfin := S.finite_toSet.inter_of_right (⋃ t, M t)
  have hd : Directed (· ⊆ ·) M := hm.directed_le
  obtain ⟨t, ht⟩ := hd.exists_mem_subset_of_finset_subset_biUnion
    (s := hfin.toFinset) (by rw [hfin.coe_toFinset]; exact Set.inter_subset_left)
  rw [hfin.coe_toFinset] at ht
  apply hn t
  apply toWins (n := n)
  apply hS _ _ ht (fun _ hx => Set.subset_iUnion B t hx.1)
  exact hf.mono (Set.compl_subset_compl.mpr
    (Set.union_subset_union (Set.subset_iUnion M t) (Set.subset_iUnion B t)))

end MakerGame

open MakerGame

theorem OMA.solution : type_of% @OMA.S_mo_466235.main := by
  constructor
  · intro C Lines
    refine ⟨fun _ _ hf => win_iff hf, fun _ _ _ hf hw => support hf hw, ?_, ?_⟩
    · intro M B hn a ha
      constructor
      · exact fun L hL hs => hn (.now M B a ha ⟨L, hL, hs⟩)
      · by_contra! hall
        exact hn (.step M B a ha hall)
    · intro T _ _ _ M B hm _ hf hn
      exact at_union M B hm hf hn
  · intro M B hm hb
    exact win_iff (hm.union hb).infinite_compl
