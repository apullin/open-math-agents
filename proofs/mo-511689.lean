import OMAStatements.S_mo_511689

-- Problem: mo-511689
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace OMA.S_mo_511689

variable {g : ℕ → ℕ → ℕ} {n r s t : ℕ}

lemma stageBound (h : le g n s t) : s ≤ t := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma stageRefl (g : ℕ → ℕ → ℕ) (n s : ℕ) : le g n s s := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact ⟨ih, fun u h k ne => (ne (le_antisymm (stageBound k) (stageBound h))).elim⟩

-- Both comparisons below the common endpoint take place at the old level.
lemma stageTree (g : ℕ → ℕ → ℕ) (n : ℕ) :
    (∀ {a b c}, le g n a b → le g n b c → le g n a c) ∧
    (∀ {a b c}, le g n a c → le g n b c → a ≤ b → le g n a b) := by
  induction n with
  | zero => exact ⟨fun h k => le_trans h k, fun _ _ h => h⟩
  | succ n ih =>
    obtain ⟨tr, fork⟩ := ih
    constructor
    · intro a b c hab hbc
      refine ⟨tr hab.1 hbc.1, ?_⟩
      intro u hau huc hua
      rcases le_or_gt u b with hub | hbu
      · exact hab.2 u hau (fork huc hbc.1 hub) hua
      · have hbu' := fork hbc.1 huc hbu.le
        have hlt := hbc.2 u hbu' huc hbu.ne'
        by_cases h : b = a
        · exact h ▸ hlt
        · exact lt_trans (hab.2 b hab.1 (stageRefl g n b) h) hlt
    · intro a b c hac hbc hab
      exact ⟨fork hac.1 hbc.1 hab, fun u hau hub h =>
        hac.2 u hau (tr hub hbc.1) h⟩

lemma truePred (ht : t ∈ TrueStage g n) :
    le g n s t ↔ s ∈ TrueStage g n ∧ s ≤ t := by
  induction n generalizing s t with
  | zero => exact ⟨fun h => ⟨Set.mem_univ _, h⟩, fun h => h.2⟩
  | succ n ih =>
    change t ∈ TrueStage g n ∧ (∀ u ∈ TrueStage g n, t < u → g n t < g n u) at ht
    constructor
    · intro h
      obtain ⟨hs, hst⟩ := (ih ht.1).mp h.1
      refine ⟨⟨hs, ?_⟩, hst⟩
      intro u hu hsu
      rcases le_or_gt u t with hut | htu
      · exact h.2 u ((ih hu).mpr ⟨hs, hsu.le⟩) ((ih ht.1).mpr ⟨hu, hut⟩) hsu.ne'
      · apply lt_of_le_of_lt _ (ht.2 u hu htu)
        rcases hst.eq_or_lt with e | hlt
        · exact le_of_eq (congrArg (g n) e)
        · exact (h.2 t h.1 (stageRefl g n t) hlt.ne').le
    · rintro ⟨hs, hst⟩
      refine ⟨(ih ht.1).mpr ⟨hs.1, hst⟩, ?_⟩
      intro u hsu hut hne
      exact hs.2 u ((ih ht.1).mp hut).1 (Nat.lt_of_le_of_ne (stageBound hsu) hne.symm)

-- Minimize the enumerated value over a nonempty tail of the old path.
lemma trueInfinite
    (inj : ∀ k a b, le g k a b → a ≠ b → g k a ≠ g k b) (n : ℕ) :
    (TrueStage g n).Infinite := by
  induction n with
  | zero => exact Set.infinite_univ
  | succ n ih =>
    apply Set.infinite_of_forall_exists_gt
    intro a
    let V := g n '' {s | s ∈ TrueStage g n ∧ a < s}
    obtain ⟨b, hb, hab⟩ := ih.exists_gt a
    have hV : V.Nonempty := ⟨g n b, b, ⟨hb, hab⟩, rfl⟩
    obtain ⟨s, ⟨hs, has⟩, he⟩ := Nat.sInf_mem hV
    refine ⟨s, ⟨hs, ?_⟩, has⟩
    intro u hu hsu
    have hv : g n u ∈ V := ⟨u, ⟨hu, has.trans hsu⟩, rfl⟩
    exact Nat.lt_of_le_of_ne (he.le.trans (Nat.sInf_le hv))
      (inj n s u ((truePred hu).mpr ⟨hs, hsu.le⟩) hsu.ne)

lemma chainSubset {H : Set ℕ} (hi : H.Infinite)
    (hc : ∀ a ∈ H, ∀ b ∈ H, a ≤ b → le g n a b) :
    H ⊆ TrueStage g n := by
  induction n with
  | zero => exact Set.subset_univ _
  | succ n ih =>
    have prev := ih (fun a ha b hb hab => (hc a ha b hb hab).1)
    intro s hs
    refine ⟨prev hs, ?_⟩
    intro u hu hsu
    obtain ⟨t, ht, hut⟩ := hi.exists_gt u
    exact (hc s hs t ht (hsu.trans hut).le).2 u
      ((truePred hu).mpr ⟨prev hs, hsu.le⟩)
      ((truePred (prev ht)).mpr ⟨hu, hut.le⟩) hsu.ne'

lemma trueEnumeration (hs : s ∈ TrueStage g (n + 1)) {x : ℕ} (hx : x ≤ g n s) :
    (∃ u ∈ TrueStage g n, g n u = x) ↔ ∃ u, le g n u s ∧ g n u = x := by
  have hs' : s ∈ TrueStage g n := hs.1
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hus : u ≤ s := le_of_not_gt (fun h => (hs.2 u hu h).not_ge hx)
    exact ⟨u, (truePred hs').mpr ⟨hu, hus⟩, rfl⟩
  · rintro ⟨u, hus, hux⟩
    exact ⟨u, ((truePred hs').mp hus).1, hux⟩

open Primrec in
lemma stagePrimrec (hg : ∀ k, Primrec (g k)) (n : ℕ) : PrimrecRel (le g n) := by
  induction n with
  | zero => exact nat_le
  | succ n ih =>
    -- The parameter pair carries both endpoints while u ranges up to t.
    have test : PrimrecRel fun u (p : ℕ × ℕ) =>
        le g n p.1 u → le g n u p.2 → u ≠ p.1 → g n p.1 < g n u := by
      have a : Primrec (fun z : ℕ × ℕ × ℕ => z.2.1) := fst.comp snd
      have b : Primrec (fun z : ℕ × ℕ × ℕ => z.2.2) := snd.comp snd
      have c : Primrec (fun z : ℕ × ℕ × ℕ => z.1) := fst
      have bad := ((ih.comp a c).and ((ih.comp c b).and
        ((Primrec.eq.comp c a).not.and (nat_lt.comp ((hg n).comp a) ((hg n).comp c)).not))).not
      exact bad.of_eq (fun z => by simp)
    have allTests := test.forall_mem_list.comp (list_range.comp (succ.comp snd)) Primrec.id
    apply PrimrecPred.of_eq (PrimrecPred.and ih allTests)
    intro p
    simp only [id_eq, List.mem_range, le]
    exact ⟨fun h => ⟨h.1, fun u hsu hut => h.2 u (Nat.lt_succ_of_le (stageBound hut)) hsu hut⟩,
      fun h => ⟨h.1, fun u _ => h.2 u⟩⟩

end OMA.S_mo_511689

open OMA.S_mo_511689

theorem OMA.solution : type_of% @OMA.S_mo_511689.main := by
  intro g inj n
  obtain ⟨tr, fork⟩ := stageTree g n
  refine ⟨⟨stageRefl g n, fun _ _ _ => tr, fun _ _ => stageBound,
    fun _ _ h => h.1, ?_⟩, ?_, ⟨trueInfinite inj n, ?_, ?_, ?_⟩,
    fun _ hs _ hx => trueEnumeration hs hx, fun hg => stagePrimrec hg n⟩
  · intro r s t hrs hst hrt
    exact ⟨hrs, fun u hru hus hne => hrt.2 u hru (tr hus hst) hne⟩
  · intro r s t hrt hst
    exact (le_total r s).imp (fork hrt hst) (fork hst hrt)
  · exact fun _ hs _ ht h => (truePred ht).mpr ⟨hs, h⟩
  · exact fun _ _ ht h => ((truePred ht).mp h).1
  · exact fun _ hi hc => chainSubset hi hc
