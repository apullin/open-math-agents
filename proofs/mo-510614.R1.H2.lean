import OMAReductions.R_mo_510614_R1

-- Step mo-510614.R1.H2: hypothesis H2 of reduction mo-510614.R1
-- Credit: @apullin

open scoped BigOperators
open OMA.S_mo_510614

namespace OMA.LisTail

lemma lis_lengths_bounded {n : ℕ} (π : Equiv.Perm (Fin n)) :
    BddAbove {k | ∃ S, IsInc π S ∧ S.card = k} := by
  refine ⟨n, ?_⟩
  rintro _ ⟨S, -, rfl⟩
  simpa using S.card_le_univ

lemma card_le_lis {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (h : IsInc π S) : S.card ≤ lis π :=
  le_csSup (lis_lengths_bounded π) ⟨S, h, rfl⟩

lemma lis_attained {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ S, IsInc π S ∧ S.card = lis π := by
  have hn : {k | ∃ S, IsInc π S ∧ S.card = k}.Nonempty :=
    ⟨0, ∅, by simp [IsInc], rfl⟩
  exact hn.csSup_mem (lis_lengths_bounded π).finite

lemma firstMin_le_of_witness {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Finset (Fin n)}
    (hs : s.Nonempty) (hi : IsInc π s) (hc : s.card = lis π) :
    firstMin π ≤ (π (s.min' hs) : ℕ) + 1 := by
  apply csInf_le'
  exact ⟨s, hs, hi, hc, rfl⟩

lemma firstMin_le_size {n : ℕ} (π : Equiv.Perm (Fin n)) : firstMin π ≤ n := by
  obtain ⟨s, hi, hc⟩ := lis_attained π
  by_cases hs : s.Nonempty
  · exact (firstMin_le_of_witness hs hi hc).trans (π (s.min' hs)).isLt
  · have hz : lis π = 0 := by simpa [Finset.not_nonempty_iff_eq_empty.mp hs] using hc.symm
    unfold firstMin
    have he : {v | ∃ S : Finset (Fin n), ∃ h : S.Nonempty,
        IsInc π S ∧ S.card = lis π ∧ v = (π (S.min' h) : ℕ) + 1} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨S, hS, -, he, -⟩
      have := Finset.card_pos.mpr hS
      omega
    rw [he, Nat.sInf_empty]
    exact Nat.zero_le n

end OMA.LisTail

namespace OMA.LisTail

open Finset

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

noncomputable def bump (r : Finset α) (x : α) : Option α :=
  if h : (r.filter (x < ·)).Nonempty then some ((r.filter (x < ·)).min' h) else none

def BumpSpec (r : Finset α) (x : α) : Option α → Prop
  | none => ∀ z ∈ r, z ≤ x
  | some y => y ∈ r ∧ x < y ∧ ∀ z ∈ r, x < z → y ≤ z

lemma bump_spec (r : Finset α) (x : α) : BumpSpec r x (bump r x) := by
  unfold bump
  split
  · rename_i h
    obtain ⟨hm, hx⟩ := mem_filter.mp (min'_mem _ h)
    exact ⟨hm, hx, fun z hz hxz => min'_le _ _ (mem_filter.mpr ⟨hz, hxz⟩)⟩
  · rename_i h
    exact fun z hz => le_of_not_gt fun hx => h ⟨z, mem_filter.mpr ⟨hz, hx⟩⟩

lemma BumpSpec.eq {r : Finset α} {x : α} {b c : Option α}
    (hb : BumpSpec r x b) (hc : BumpSpec r x c) : b = c := by
  cases b with
  | none =>
    cases c with
    | none => rfl
    | some z => exact (not_lt_of_ge (hb z hc.1) hc.2.1).elim
  | some y =>
    cases c with
    | none => exact (not_lt_of_ge (hc y hb.1) hb.2.1).elim
    | some z => exact congrArg some (le_antisymm (hb.2.2 z hc.1 hc.2.1) (hc.2.2 y hb.1 hb.2.1))

def put (r : Finset α) (x : α) : Option α → Finset α
  | none => insert x r
  | some y => insert x (r.erase y)

def cutBack (s : Finset α) : Option α → Finset α
  | none => s
  | some y => s.filter (· < y)

def freeBack (s : Finset α) : Option α → Prop
  | none => True
  | some y => y ∉ s

def unput (s : Finset α) (x : α) : Option α → Finset α
  | none => s.erase x
  | some y => insert y (s.erase x)

lemma push_fresh {r : Finset α} {x : α} (hx : x ∉ r) {b : Option α}
    (hb : BumpSpec r x b) :
    let s := put r x b
    freeBack s b ∧ ((cutBack s b).Nonempty) ∧
    (∀ z ∈ cutBack s b, z ≤ x) ∧ x ∈ cutBack s b ∧ unput s x b = r := by
  cases b with
  | none =>
    change True ∧ (insert x r).Nonempty ∧ (∀ z ∈ insert x r, z ≤ x) ∧
      x ∈ insert x r ∧ (insert x r).erase x = r
    refine ⟨trivial, ⟨x, mem_insert_self _ _⟩, ?_, mem_insert_self _ _, by simp [hx]⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hm
    · exact le_rfl
    · exact hb z hm
  | some y =>
    obtain ⟨hy, hxy, hmin⟩ := hb
    change y ∉ insert x (r.erase y) ∧ ((insert x (r.erase y)).filter (· < y)).Nonempty ∧ _
    have hx' : x ∉ r.erase y := fun h => hx (mem_of_mem_erase h)
    have hmem : x ∈ (insert x (r.erase y)).filter (· < y) :=
      mem_filter.mpr ⟨mem_insert_self _ _, hxy⟩
    refine ⟨by simp [ne_of_gt hxy], ⟨x, hmem⟩, ?_, hmem, ?_⟩
    · intro z hz
      obtain ⟨hz, hzy⟩ := mem_filter.mp hz
      rcases mem_insert.mp hz with rfl | hm
      · exact le_rfl
      · exact le_of_not_gt fun hxz => (not_lt_of_ge (hmin z (mem_of_mem_erase hm) hxz)) hzy
    · change insert y ((insert x (r.erase y)).erase x) = r
      simp [hx', hy]

lemma pull_fresh {s : Finset α} {x : α} {b : Option α}
    (hb : freeBack s b) (hx : x ∈ cutBack s b) (hm : ∀ z ∈ cutBack s b, z ≤ x) :
    let r := unput s x b
    x ∉ r ∧ BumpSpec r x b ∧ put r x b = s := by
  cases b with
  | none =>
    change x ∉ s.erase x ∧ (∀ z ∈ s.erase x, z ≤ x) ∧ insert x (s.erase x) = s
    exact ⟨notMem_erase _ _, fun z hz => hm z (mem_of_mem_erase hz), insert_erase hx⟩
  | some y =>
    have hby : y ∉ s := hb
    obtain ⟨hxs, hxy⟩ := mem_filter.mp hx
    have hx' : x ∉ insert y (s.erase x) := by simp [ne_of_lt hxy]
    change x ∉ insert y (s.erase x) ∧ BumpSpec (insert y (s.erase x)) x (some y) ∧ _
    refine ⟨hx', ⟨mem_insert_self _ _, hxy, ?_⟩, ?_⟩
    · intro z hz hxz
      rcases mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact le_of_not_gt fun hzy =>
          (not_lt_of_ge (hm z (mem_filter.mpr ⟨mem_of_mem_erase hz, hzy⟩))) hxz
    · change insert x ((insert y (s.erase x)).erase y) = s
      have hy' : y ∉ s.erase x := fun h => hby (mem_of_mem_erase h)
      simp [hy', hxs]

noncomputable def row : {n : ℕ} → (Fin n → α) → Finset α
  | 0, _ => ∅
  | n+1, f => let r := row (Fin.init f)
              put r (f (Fin.last n)) (bump r (f (Fin.last n)))

noncomputable def tape : {n : ℕ} → (Fin n → α) → Fin n → Option α
  | 0, _ => Fin.elim0
  | n+1, f => Fin.snoc (tape (Fin.init f)) (bump (row (Fin.init f)) (f (Fin.last n)))

lemma row_snoc {n : ℕ} (f : Fin n → α) (x : α) :
    row (Fin.snoc f x) = put (row f) x (bump (row f) x) := by
  rw [row, Fin.init_snoc, Fin.snoc_last]

lemma tape_snoc {n : ℕ} (f : Fin n → α) (x : α) :
    tape (Fin.snoc f x) = Fin.snoc (tape f) (bump (row f) x) := by
  rw [tape, Fin.init_snoc, Fin.snoc_last]

lemma put_mem {r : Finset α} {x z : α} {b : Option α} (hz : z ∈ put r x b) :
    z = x ∨ z ∈ r := by
  cases b with
  | none => exact mem_insert.mp hz
  | some y => exact (mem_insert.mp hz).imp_right mem_of_mem_erase

lemma row_mem_range {n : ℕ} (f : Fin n → α) {z : α} (hz : z ∈ row f) :
    z ∈ Set.range f := by
  induction n with
  | zero => simp [row] at hz
  | succ n ih =>
    rw [row] at hz
    rcases put_mem hz with rfl | hz
    · exact ⟨Fin.last n, rfl⟩
    · obtain ⟨i, hi⟩ := ih (Fin.init f) hz
      exact ⟨i.castSucc, hi⟩

omit [LinearOrder α] in
lemma range_snoc {n : ℕ} (f : Fin n → α) (x : α) :
    Set.range (Fin.snoc f x) = insert x (Set.range f) := by
  ext z
  simp

lemma row_tape_inventory {n : ℕ} (f : Fin n → α) (hf : Function.Injective f) (z : α) :
    z ∈ Set.range f ↔ z ∈ row f ∨ ∃ i, tape f i = some z := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [← Fin.snoc_init_self f] at hf ⊢
    generalize Fin.init f = w at hf ⊢
    generalize f (Fin.last n) = x at hf ⊢
    obtain ⟨hw, hx⟩ := Fin.snoc_injective_iff.mp hf
    rw [range_snoc, row_snoc, tape_snoc, Set.mem_insert_iff, ih w hw]
    have hb := bump_spec (row w) x
    cases h : bump (row w) x with
    | none => simp [put, Fin.exists_fin_succ', or_assoc, or_comm]
    | some y =>
      rw [h] at hb
      have hy : y ∈ row w := hb.1
      simp only [put, Fin.exists_fin_succ', Fin.snoc_last, Fin.snoc_castSucc, Option.some.injEq,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | hz | hz)
        · exact Or.inl (Or.inl rfl)
        · by_cases he : y = z
          · exact Or.inr (Or.inr he)
          · exact Or.inl (Or.inr ⟨Ne.symm he, hz⟩)
        · exact Or.inr (Or.inl hz)
      · rintro ((rfl | h) | h | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h.2)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl hy)

end OMA.LisTail

namespace OMA.LisTail

open Finset

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def Taped {n : ℕ} (f : Fin n → α) (y : α) : Prop := ∃ i, tape f i = some y

lemma taped_snoc {n : ℕ} (w : Fin n → α) (x y : α) :
    Taped (Fin.snoc w x) y ↔ Taped w y ∨ bump (row w) x = some y := by
  simp only [Taped, tape_snoc, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]

lemma taped_disjoint {n : ℕ} (f : Fin n → α) (hf : Function.Injective f) {y : α}
    (hy : Taped f y) : y ∉ row f := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [← Fin.snoc_init_self f] at hf hy ⊢
    generalize Fin.init f = w at hf hy ⊢
    generalize f (Fin.last n) = x at hf hy ⊢
    obtain ⟨hw, hx⟩ := Fin.snoc_injective_iff.mp hf
    rw [taped_snoc] at hy
    rw [row_snoc]
    intro h
    rcases hy with hy | hy
    · rcases put_mem h with he | h
      · exact hx (he ▸ ((row_tape_inventory w hw y).mpr (Or.inr hy)))
      · exact ih w hw hy h
    · rw [hy] at h
      have hb := bump_spec (row w) x
      rw [hy] at hb
      exact (push_fresh (fun hx' => hx (row_mem_range w hx')) hb).1 h

lemma scan_inj {n : ℕ} {f g : Fin n → α} (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : row f = row g) (ht : tape f = tape g) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    let x := f (Fin.last n)
    let y := g (Fin.last n)
    let b := bump (row (Fin.init f)) x
    let c := bump (row (Fin.init g)) y
    have hbx : tape f (Fin.last n) = b := by rw [tape, Fin.snoc_last]
    have hcy : tape g (Fin.last n) = c := by rw [tape, Fin.snoc_last]
    have hbc : b = c := hbx.symm.trans (congrFun ht _ |>.trans hcy)
    have hx : x ∉ row (Fin.init f) := by
      intro hx
      obtain ⟨i, hi⟩ := row_mem_range _ hx
      have he : i.castSucc = Fin.last n := hf hi
      exact Fin.castSucc_ne_last i he
    have hy : y ∉ row (Fin.init g) := by
      intro hy
      obtain ⟨i, hi⟩ := row_mem_range _ hy
      have he : i.castSucc = Fin.last n := hg hi
      exact Fin.castSucc_ne_last i he
    obtain ⟨-, -, hxm, hxc, hux⟩ := push_fresh hx (bump_spec (row (Fin.init f)) x)
    obtain ⟨-, -, hym, hyc, huy⟩ := push_fresh hy (bump_spec (row (Fin.init g)) y)
    have hrr : put (row (Fin.init f)) x b = put (row (Fin.init g)) y c := hr
    change (∀ z ∈ cutBack (put (row (Fin.init g)) y c) c, z ≤ y) at hym
    change y ∈ cutBack (put (row (Fin.init g)) y c) c at hyc
    change unput (put (row (Fin.init g)) y c) y c = _ at huy
    rw [← hrr, ← hbc] at hym hyc huy
    have hxy : x = y := le_antisymm (hym _ hxc) (hxm _ hyc)
    have hh : row (Fin.init f) = row (Fin.init g) := by
      change unput (put (row (Fin.init f)) x b) x b = _ at hux
      rw [← hux, ← huy, hxy]
    have hb : tape (Fin.init f) = tape (Fin.init g) := by
      funext i
      have h := congrFun ht i.castSucc
      rwa [tape, tape, Fin.snoc_castSucc, Fin.snoc_castSucc] at h
    have hi : Fin.init f = Fin.init g := ih (hf.comp (Fin.castSucc_injective n))
      (hg.comp (Fin.castSucc_injective n)) hh hb
    calc
      f = Fin.snoc (Fin.init f) x := (Fin.snoc_init_self f).symm
      _ = Fin.snoc (Fin.init g) y := by rw [hi, hxy]
      _ = g := Fin.snoc_init_self g

abbrev below (r : Finset α) (z : α) := (r.filter (· < z)).card

lemma cutBack_map_mono {s : Finset α} {r : Finset β} {f : α → β} {b : Option α}
    (hc : s.card = r.card) (h : ∀ y, b = some y → below s y ≤ below r (f y)) :
    (cutBack s b).card ≤ (cutBack r (b.map f)).card := by
  cases b with
  | none => exact hc.le
  | some y => exact h y rfl

lemma unput_card {s : Finset α} {b : Option α} {x : α}
    (hx : x ∈ cutBack s b) (hb : freeBack s b) :
    (unput s x b).card = if b.isNone then s.card - 1 else s.card := by
  cases b with
  | none => simpa only [unput, Option.isNone_none, Bool.true_eq, if_true, cutBack] using card_erase_of_mem hx
  | some y =>
    have hxs := (mem_filter.mp hx).1
    have hy : y ∉ s.erase x := fun h => hb (mem_of_mem_erase h)
    simp only [unput, Option.isNone_some, Bool.false_eq_true, if_false]
    rw [card_insert_of_notMem hy, card_erase_add_one hxs]

lemma erase_below_formula {s : Finset α} {x z : α} {B : Finset α}
    (hB : B ⊆ s) (hs : s.filter (· < z) ⊆ B) (hx : x ∈ B)
    (hmax : ∀ a ∈ B, a ≤ x) :
    below (s.erase x) z = min (below s z) (B.card - 1) := by
  have hc := Finset.card_le_card hs
  simp only [below, filter_erase]
  by_cases hzx : x < z
  · have he : s.filter (· < z) = B := Subset.antisymm hs fun a ha =>
      mem_filter.mpr ⟨hB ha, (hmax a ha).trans_lt hzx⟩
    rw [he, card_erase_of_mem hx, min_eq_right (Nat.sub_le ..)]
  · have hn : x ∉ s.filter (· < z) := fun h => hzx (mem_filter.mp h).2
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun he => hn (he ▸ hx)⟩)
    rw [erase_eq_of_notMem hn, min_eq_left (by omega)]

lemma unput_below {s : Finset α} {b : Option α} {x z : α}
    (hx : x ∈ cutBack s b) (hb : freeBack s b) (hmax : ∀ a ∈ cutBack s b, a ≤ x) :
    below (unput s x b) z =
      match b with
      | none => min (below s z) (s.card - 1)
      | some y => if y < z then below s z else min (below s z) (below s y - 1) := by
  cases b with
  | none => exact erase_below_formula (by rfl) (filter_subset ..) hx hmax
  | some y =>
    unfold unput
    dsimp only [below]
    by_cases hyz : y < z
    · have hxy := (mem_filter.mp hx).2
      have hy : y ∉ (s.filter (· < z)).erase x := fun h => hb (mem_filter.mp (mem_of_mem_erase h)).1
      have hx' : x ∈ s.filter (· < z) := mem_filter.mpr ⟨(mem_filter.mp hx).1, hxy.trans hyz⟩
      rw [if_pos hyz, filter_insert, if_pos hyz, filter_erase, card_insert_of_notMem hy, card_erase_add_one hx']
    · rw [if_neg hyz, filter_insert, if_neg hyz]
      exact erase_below_formula (filter_subset ..)
        (fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
          (mem_filter.mp ha).2.trans_le (le_of_not_gt hyz)⟩) hx hmax

lemma unput_below_mono {s : Finset α} {r : Finset β} {b : Option α} {x z : α} {w : β}
    (f : α → β) (hsc : s.card = r.card)
    (hx : x ∈ cutBack s b) (hw : w ∈ cutBack r (b.map f))
    (hb : freeBack s b) (hb' : freeBack r (b.map f))
    (hxs : ∀ a ∈ cutBack s b, a ≤ x) (hws : ∀ a ∈ cutBack r (b.map f), a ≤ w)
    (hz : below s z ≤ below r (f z))
    (h : ∀ y, b = some y → below s y ≤ below r (f y) ∧ (y < z ↔ f y < f z)) :
    below (unput s x b) z ≤ below (unput r w (b.map f)) (f z) := by
  rw [unput_below hx hb hxs, unput_below hw hb' hws]
  cases b with
  | none => simpa [hsc] using min_le_min hz (le_refl (r.card - 1))
  | some y =>
    obtain ⟨h₁, h₂⟩ := h y rfl
    simp only [Option.map_some]
    by_cases h₃ : y < z
    · simpa [h₃, h₂.mp h₃] using hz
    · rw [if_neg h₃, if_neg (h₃ ∘ h₂.mpr)]
      exact min_le_min hz (Nat.sub_le_sub_right h₁ _)

end OMA.LisTail

namespace OMA.LisTail

open Finset

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Moving the final row down relative to the bumped letters preserves decodability. -/
lemma recode {n : ℕ} (f : Fin n → α) (hf : Function.Injective f)
    (s : Finset β) (g : α → β) (hc : (row f).card = s.card)
    (hcmp : ∀ y, Taped f y → below (row f) y ≤ below s (g y))
    (hsep : ∀ y, Taped f y → g y ∉ s)
    (hord : ∀ y z, Taped f y → Taped f z → (y < z ↔ g y < g z)) :
    ∃ f' : Fin n → β, Function.Injective f' ∧ row f' = s ∧
      ∀ i, tape f' i = (tape f i).map g := by
  induction n generalizing s with
  | zero =>
    have hs : s = ∅ := card_eq_zero.mp (by simpa [row] using hc.symm)
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [row, hs], fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [← Fin.snoc_init_self f] at hf hc hcmp hsep hord ⊢
    generalize Fin.init f = w at hf hc hcmp hsep hord ⊢
    generalize f (Fin.last n) = x at hf hc hcmp hsep hord ⊢
    obtain ⟨hw, hx⟩ := Fin.snoc_injective_iff.mp hf
    let b := bump (row w) x
    have hb : ∀ y, b = some y → Taped (Fin.snoc w x) y := fun y hy =>
      (taped_snoc ..).mpr (Or.inr hy)
    have hp : ∀ y, Taped w y → Taped (Fin.snoc w x) y := fun y hy =>
      (taped_snoc ..).mpr (Or.inl hy)
    obtain ⟨hfree, hne, hmax, hxm, hun⟩ :=
      push_fresh (fun hy => hx (row_mem_range w hy)) (bump_spec (row w) x)
    rw [← row_snoc w x] at hfree hne hmax hxm hun
    change freeBack (row (Fin.snoc w x)) b at hfree
    change (cutBack (row (Fin.snoc w x)) b).Nonempty at hne
    have hsfree : freeBack s (b.map g) := by
      cases h : b with
      | none => trivial
      | some y => exact hsep y (hb y h)
    have hsne : (cutBack s (b.map g)).Nonempty := card_pos.mp
      ((card_pos.mpr hne).trans_le (cutBack_map_mono hc (fun y hy => hcmp y (hb y hy))))
    let x' := (cutBack s (b.map g)).max' hsne
    have hxm' := max'_mem _ hsne
    have hmax' : ∀ a ∈ cutBack s (b.map g), a ≤ x' := fun a ha => le_max' _ _ ha
    let s' := unput s x' (b.map g)
    obtain ⟨hx', hb', hput⟩ := pull_fresh hsfree hxm' hmax'
    have hcs : (row w).card = s'.card := by
      change _ = (unput s x' (b.map g)).card
      rw [← hun, unput_card hxm hfree, unput_card hxm' hsfree, hc]
      change (if b.isNone then s.card - 1 else s.card) = _
      cases b <;> rfl
    have hcmps (y) (hy : Taped w y) : below (row w) y ≤ below s' (g y) := by
      rw [← hun]
      exact unput_below_mono g hc hxm hxm' hfree hsfree hmax hmax' (hcmp y (hp y hy))
        (fun z hz => ⟨hcmp z (hb z hz), hord z y (hb z hz) (hp y hy)⟩)
    have hseps (y) (hy : Taped w y) : g y ∉ s' := by
      have hn := hsep y (hp y hy)
      cases he : b with
      | none =>
        intro hm
        exact hn (mem_of_mem_erase (show g y ∈ s.erase x' by simpa [s', he, unput] using hm))
      | some z =>
        have hzn : z ∈ row w := (show BumpSpec (row w) x (some z) from he ▸ bump_spec (row w) x).1
        have hzy : z ≠ y := by rintro rfl; exact taped_disjoint w hw hy hzn
        have hgy : g y ≠ g z := by
          rcases lt_or_gt_of_ne hzy with h | h
          · exact ne_of_gt ((hord z y (hb z he) (hp y hy)).mp h)
          · exact ne_of_lt ((hord y z (hp y hy) (hb z he)).mp h)
        intro hm
        have hm' : g y ∈ insert (g z) (s.erase x') := by simpa [s', he, unput] using hm
        rcases Finset.mem_insert.mp hm' with hh | hh
        · exact hgy hh
        · exact hn (mem_of_mem_erase hh)
    obtain ⟨w', hw', hr', ht'⟩ := ih w hw s' hcs hcmps hseps
      (fun y z hy hz => hord y z (hp y hy) (hp z hz))
    have hxs : x' ∈ s := by
      change x' ∈ cutBack s (b.map g) at hxm'
      cases he : b with
      | none => exact (show x' ∈ s by simpa [he, cutBack] using hxm')
      | some y => exact (mem_filter.mp (show x' ∈ s.filter (· < g y) by
          simpa [he, cutBack] using hxm')).1
    have hxn : x' ∉ Set.range w' := by
      intro h
      rcases (row_tape_inventory w' hw' x').mp h with hr | ⟨i, hi⟩
      · rw [hr'] at hr
        exact hx' hr
      · rw [ht' i] at hi
        cases he : tape w i with
        | none => simp [he] at hi
        | some y =>
          have hxy : g y = x' := by simpa [he] using hi
          exact hsep y (hp y ⟨i, he⟩) (hxy ▸ hxs)
    have hbb : bump (row w') x' = b.map g :=
      (bump_spec _ _).eq (by rw [hr']; exact hb')
    refine ⟨Fin.snoc w' x', Fin.snoc_injective_iff.mpr ⟨hw', hxn⟩, ?_, ?_⟩
    · rw [row_snoc, hbb, hr']
      exact hput
    · intro i
      rw [tape_snoc, tape_snoc, hbb]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [b]
      · simpa using ht' j

end OMA.LisTail

namespace OMA.LisTail

open Finset
variable {α : Type*} [LinearOrder α]

abbrev Down (p : α → Prop) := ∀ a b, a ≤ b → p b → p a

def Chain {n : ℕ} (w : Fin n → α) (s : Finset (Fin n)) (p : α → Prop) : Prop :=
  (∀ i ∈ s, p (w i)) ∧ ∀ i ∈ s, ∀ j ∈ s, i < j → w i < w j

lemma chain_mono {n : ℕ} {w : Fin n → α} {s t : Finset (Fin n)} {p : α → Prop}
    (h : Chain w t p) (hst : s ⊆ t) : Chain w s p :=
  ⟨fun i hi => h.1 i (hst hi), fun i hi j hj => h.2 i (hst hi) j (hst hj)⟩

lemma chain_map_castSucc {n : ℕ} {w : Fin n → α} {s : Finset (Fin n)} {x : α} {p : α → Prop} :
    Chain (Fin.snoc w x) (s.map Fin.castSuccEmb) p ↔ Chain w s p := by
  simp only [Chain, mem_map, Fin.coe_castSuccEmb, forall_exists_index, and_imp]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa using h.1 i.castSucc i hi rfl, fun i hi j hj hij => by
      simpa using h.2 i.castSucc i hi rfl j.castSucc j hj rfl (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ i hi rfl
      simpa using h.1 i hi
    · rintro _ i hi rfl _ j hj rfl hij
      simpa using h.2 i hi j hj (Fin.castSucc_lt_castSucc_iff.mp hij)

lemma chain_insert_last {n : ℕ} {w : Fin n → α} {s : Finset (Fin n)} {x : α} {p : α → Prop}
    (hd : Down p) : Chain (Fin.snoc w x) (insert (Fin.last n) (s.map Fin.castSuccEmb)) p ↔
      p x ∧ Chain w s (fun a => a < x) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h.1 _ (mem_insert_self _ _)
    · intro i hi
      have him : i.castSucc ∈ insert (Fin.last n) (s.map Fin.castSuccEmb) :=
        Finset.mem_insert.mpr (Or.inr (mem_map_of_mem Fin.castSuccEmb hi))
      simpa using h.2 i.castSucc him (Fin.last n) (mem_insert_self _ _) (Fin.castSucc_lt_last i)
    · exact ((chain_map_castSucc (x := x)).mp
        (chain_mono h (subset_insert _ _))).2
  · rintro ⟨hp, hlt, hinc⟩
    have hchain := (chain_map_castSucc (x := x) (p := (· ≤ x))).mpr
      ⟨fun i hi => le_of_lt (hlt i hi), hinc⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using hp
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        simpa using hd _ _ (le_of_lt (hlt j hj)) hp
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (not_lt_of_ge (Fin.le_last j) hij).elim
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
          simpa using hlt k hk
        · exact hchain.2 i hi j hj hij

end OMA.LisTail

namespace OMA.LisTail

open Finset
variable {α : Type*} [LinearOrder α]

lemma split_last {n : ℕ} (s : Finset (Fin (n + 1))) :
    ∃ t : Finset (Fin n), s = if Fin.last n ∈ s then insert (Fin.last n) (t.map Fin.castSuccEmb)
      else t.map Fin.castSuccEmb := by
  let t := univ.filter fun i : Fin n => i.castSucc ∈ s
  refine ⟨t, ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · by_cases h : Fin.last n ∈ s <;> simp [h, mem_map, Fin.castSucc_ne_last]
  · by_cases h : Fin.last n ∈ s <;>
      simp [h, t, Fin.castSucc_ne_last, mem_map]

lemma put_count {p : α → Prop} [DecidablePred p] (hd : Down p) {r : Finset α} {x : α}
    (hx : x ∉ r) {b : Option α} (hb : BumpSpec r x b) :
    ((put r x b).filter p).card =
      if p x then max (r.filter p).card (below r x + 1) else (r.filter p).card := by
  cases b with
  | none =>
    dsimp only [put]
    rw [filter_insert]
    split_ifs with hp
    · have he : r.filter (· < x) = r := filter_eq_self.mpr fun z hz =>
        lt_of_le_of_ne (hb z hz) (fun he => hx (he ▸ hz))
      have hp' : r.filter p = r := filter_eq_self.mpr fun z hz => hd _ _ (hb z hz) hp
      simp only [below, he, hp', card_insert_of_notMem hx]
      exact (max_eq_right (Nat.le_succ _)).symm
    · rfl
  | some y =>
    obtain ⟨hy, hxy, hm⟩ := hb
    dsimp only [put]
    rw [filter_insert, filter_erase]
    have hxi : x ∉ (r.filter p).erase y := fun h => hx ((mem_filter.mp (mem_of_mem_erase h)).1)
    by_cases hp : p x
    · simp only [if_pos hp, card_insert_of_notMem hxi]
      have hsub : r.filter (· < x) ⊆ r.filter p := fun z hz =>
        mem_filter.mpr ⟨(mem_filter.mp hz).1, hd _ _ (mem_filter.mp hz).2.le hp⟩
      by_cases hpy : p y
      · have hyn : y ∉ r.filter (· < x) := fun h => (not_lt_of_ge hxy.le) (mem_filter.mp h).2
        have hh : insert y (r.filter (· < x)) ⊆ r.filter p :=
          insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hy, hpy⟩, hsub⟩
        have hcard := Finset.card_le_card hh
        rw [card_insert_of_notMem hyn] at hcard
        rw [card_erase_add_one (mem_filter.mpr ⟨hy,hpy⟩), max_eq_left hcard]
      · have hy' : y ∉ r.filter p := fun h => hpy (mem_filter.mp h).2
        have he : r.filter p = r.filter (· < x) := Subset.antisymm (fun z hz => by
          obtain ⟨hzr, hzp⟩ := mem_filter.mp hz
          refine mem_filter.mpr ⟨hzr, ?_⟩
          rcases lt_trichotomy z x with h | rfl | h
          · exact h
          · exact (hx hzr).elim
          · exact (hpy (hd _ _ (hm z hzr h) hzp)).elim) hsub
        rw [erase_eq_of_notMem hy', he, max_eq_right (Nat.le_succ _)]
    · have hy' : y ∉ r.filter p := fun h => hp (hd _ _ hxy.le (mem_filter.mp h).2)
      simp only [if_neg hp, erase_eq_of_notMem hy']

lemma row_chain {n : ℕ} (w : Fin n → α) (hw : Function.Injective w) (p : α → Prop)
    [DecidablePred p] (hd : Down p) (k : ℕ) :
    k ≤ ((row w).filter p).card ↔ ∃ s : Finset (Fin n), s.card = k ∧ Chain w s p := by
  induction n generalizing p k with
  | zero =>
    simp only [row, filter_empty, card_empty, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨∅, rfl, by simp [Chain]⟩
    · rintro ⟨s, rfl, -⟩
      have hs := s.card_le_univ
      simpa using hs
  | succ n ih =>
    rw [← Fin.snoc_init_self w] at hw ⊢
    generalize Fin.init w = f at hw ⊢
    generalize w (Fin.last n) = x at hw ⊢
    obtain ⟨hf, hx⟩ := Fin.snoc_injective_iff.mp hw
    have hinj : Fin.last n ∉ (univ : Finset (Fin n)).map Fin.castSuccEmb := by
      simp [mem_map, Fin.castSucc_ne_last]
    have hlast (s : Finset (Fin n)) : Fin.last n ∉ s.map Fin.castSuccEmb :=
      fun h => hinj (map_subset_map.mpr (subset_univ _) h)
    have hcard (s : Finset (Fin n)) : (insert (Fin.last n) (s.map Fin.castSuccEmb)).card = s.card+1 := by
      rw [card_insert_of_notMem (hlast s), card_map]
    have hcut := ih f hf (· < x) (fun a b hab hbx => hab.trans_lt hbx) (k-1)
    rw [row_snoc, put_count hd (fun h => hx (row_mem_range f h)) (bump_spec _ _)]
    constructor
    · intro hk
      by_cases hle : k ≤ ((row f).filter p).card
      · obtain ⟨s, hs, hc⟩ := (ih f hf p hd k).mp hle
        exact ⟨s.map Fin.castSuccEmb, by simpa using hs, chain_map_castSucc.mpr hc⟩
      · have hp : p x := by
          by_contra h
          rw [if_neg h] at hk
          exact hle hk
        rw [if_pos hp, le_max_iff] at hk
        have hkk : k-1 ≤ below (row f) x := by have := hk.resolve_left hle; omega
        have hk0 : 0 < k := by omega
        obtain ⟨s, hs, hc⟩ := hcut.mp hkk
        exact ⟨insert (Fin.last n) (s.map Fin.castSuccEmb), by rw [hcard, hs]; omega,
          (chain_insert_last hd).mpr ⟨hp, hc⟩⟩
    · rintro ⟨s, hs, hc⟩
      obtain ⟨t, ht⟩ := split_last s
      split_ifs at ht with hlast'
      · rw [ht, hcard] at hs
        rw [ht] at hc
        obtain ⟨hp, hct⟩ := (chain_insert_last hd).mp hc
        rw [if_pos hp, le_max_iff]
        have hcut' : k-1 ≤ below (row f) x := hcut.mpr ⟨t, by omega, hct⟩
        exact Or.inr (by omega)
      · rw [ht, card_map] at hs
        rw [ht, chain_map_castSucc] at hc
        have hle := (ih f hf p hd k).mpr ⟨t, hs, hc⟩
        split_ifs
        · exact hle.trans (le_max_left ..)
        · exact hle

lemma row_chain_true {n : ℕ} (w : Fin n → α) (hw : Function.Injective w) (k : ℕ) :
    k ≤ (row w).card ↔ ∃ s : Finset (Fin n), s.card = k ∧ Chain w s (fun _ => True) := by
  simpa only [filter_true] using row_chain w hw (fun _ => True) (fun _ _ _ _ => trivial) k

lemma row_lis {n : ℕ} (π : Equiv.Perm (Fin n)) : (row π).card = lis π := by
  apply le_antisymm
  · obtain ⟨s, hs, hi⟩ := (row_chain_true π π.injective _).mp le_rfl
    exact hs ▸ card_le_lis hi.2
  · obtain ⟨s, hi, hs⟩ := lis_attained π
    exact (row_chain_true π π.injective _).mpr ⟨s, hs, fun _ _ => trivial, hi⟩

lemma row_size_snoc {n : ℕ} {f : Fin n → α} {x : α} (hx : x ∉ Set.range f) :
    (row (Fin.snoc f x)).card = if (bump (row f) x).isNone then (row f).card + 1 else (row f).card := by
  rw [row_snoc]
  have hxr : x ∉ row f := fun h => hx (row_mem_range f h)
  have h := bump_spec (row f) x
  cases hb : bump (row f) x with
  | none => simp [put, card_insert_of_notMem hxr]
  | some y =>
    rw [hb] at h
    have hxi : x ∉ (row f).erase y := fun hi => hxr (mem_of_mem_erase hi)
    simp [put, card_insert_of_notMem hxi, card_erase_add_one h.1]

lemma chain_forces_taped {n m : ℕ} {f : Fin n → α} (hf : Function.Injective f)
    {s : Finset (Fin n)} (hchain : Chain f s (fun _ => True)) (hmax : s.card = (row f).card)
    (hpos : ∀ i ∈ s, (i : ℕ) < m) : ∀ i : Fin n, m ≤ i.val → (tape f i).isSome := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i hi
    have hmn : m ≤ n := by have := i.isLt; omega
    rw [← Fin.snoc_init_self f] at hf hchain hmax ⊢
    generalize Fin.init f = w at hf hchain hmax ⊢
    generalize f (Fin.last n) = x at hf hchain hmax ⊢
    obtain ⟨hw, hx⟩ := Fin.snoc_injective_iff.mp hf
    have hn : Fin.last n ∉ s := fun h => (Nat.not_lt_of_ge hmn) (hpos _ h)
    obtain ⟨t, ht⟩ := split_last s
    rw [if_neg hn] at ht
    rw [ht, card_map, row_size_snoc hx] at hmax
    rw [ht, chain_map_castSucc] at hchain
    have hle := (row_chain_true w hw _).mpr ⟨t, rfl, hchain⟩
    cases hb : bump (row w) x with
    | none => simp [hb] at hmax; omega
    | some y =>
      rw [hb] at hmax
      simp only [Option.isNone_some, Bool.false_eq_true, if_false] at hmax
      rw [tape_snoc, hb]
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro _
        simp
      · intro hj
        rw [Fin.snoc_castSucc]
        exact ih hw hchain hmax (fun a ha => hpos _ (ht ▸ mem_map_of_mem Fin.castSuccEmb ha)) j hj

end OMA.LisTail

namespace OMA.LisTail

open Finset

lemma below_mono {α : Type*} [LinearOrder α] (r : Finset α) {x y : α} (h : x ≤ y) :
    below r x ≤ below r y :=
  Finset.card_le_card (fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans_le h⟩)

lemma below_strict {α : Type*} [LinearOrder α] {r : Finset α} {x y : α} (hx : x ∈ r) (h : x < y) :
    below r x < below r y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, ((mem_filter.mp ha).2.trans h)⟩
  · intro he
    have hx' : x ∈ r.filter (· < x) := by rw [he]; exact mem_filter.mpr ⟨hx,h⟩
    exact (lt_irrefl x) (mem_filter.mp hx').2

lemma below_index {α : Type*} [LinearOrder α] (r : Finset α) {k : ℕ} (hc : r.card = k) (i : Fin k) :
    below r (r.orderEmbOfFin hc i) = i.val := by
  classical
  let e := r.orderEmbOfFin hc
  have h : r.filter (· < e i) = (Iio i).map e.toEmbedding := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hlt⟩ := mem_filter.mp hx
      let j := (r.orderIsoOfFin hc).symm ⟨x,hx⟩
      have he : e j = x := congrArg Subtype.val ((r.orderIsoOfFin hc).apply_symm_apply ⟨x,hx⟩)
      exact mem_map.mpr ⟨j, mem_Iio.mpr (e.strictMono.lt_iff_lt.mp (he ▸ hlt)), he⟩
    · rintro hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨r.orderEmbOfFin_mem hc j, e.strictMono (mem_Iio.mp hj)⟩
  change (r.filter (· < e i)).card = _
  rw [h, card_map, Fin.card_Iio]

lemma below_enum {α : Type*} [LinearOrder α] {k : ℕ} (r : Finset α) (hc : r.card = k) (z : α) :
    below r z = (univ.filter fun i => r.orderEmbOfFin hc i < z).card := by
  let e := (r.orderEmbOfFin hc).toEmbedding
  have h : univ.map e = r := r.map_orderEmbOfFin_univ hc
  change (r.filter (· < z)).card = (univ.filter ((· < z) ∘ e)).card
  rw [← h, filter_map, card_map]

lemma below_compl_add {n : ℕ} (r : Finset (Fin n)) (z : Fin n) :
    below r z + below rᶜ z = z.val := by
  classical
  have h₁ : (Iio z).filter (· ∈ r) = r.filter (· < z) := by ext x; simp [and_comm]
  have h₂ : (Iio z).filter (· ∉ r) = rᶜ.filter (· < z) := by ext x; simp [and_comm]
  rw [below, below, ← h₁, ← h₂, card_filter_add_card_filter_not, Fin.card_Iio]

noncomputable def stamp {n : ℕ} (f : Fin n → Fin n) (i : Fin n) : Option ℕ :=
  (tape f i).map (fun y => below (row f)ᶜ y)

lemma stamp_isSome {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    (stamp f i).isSome = (tape f i).isSome := by simp [stamp]

lemma stamp_inj {n : ℕ} {f g : Fin n → Fin n} (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : row f = row g) (hs : stamp f = stamp g) : f = g := by
  apply scan_inj hf hg hr
  funext i
  have he := congrFun hs i
  unfold stamp at he
  rw [← hr] at he
  cases h₁ : tape f i <;> cases h₂ : tape g i <;> simp [h₁, h₂] at he ⊢
  rename_i y z
  have hy : y ∈ (row f)ᶜ := mem_compl.mpr (taped_disjoint f hf ⟨i,h₁⟩)
  have hz : z ∈ (row f)ᶜ := mem_compl.mpr (hr ▸ taped_disjoint g hg ⟨i,h₂⟩)
  rcases lt_trichotomy y z with h | h | h
  · exact (ne_of_lt (below_strict hy h) he).elim
  · exact h
  · exact (ne_of_gt (below_strict hz h) he).elim

lemma recode_row {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (hc : (row p).card = s.card)
    (hcut : ∀ z, below (row p) z ≤ below s z) :
    ∃ q : Equiv.Perm (Fin n), row q = s ∧ stamp q = stamp p := by
  classical
  let r := row p
  have hcc : sᶜ.card = rᶜ.card := by simp [Finset.card_compl, r, hc]
  let e := rᶜ.orderIsoOfFin rfl
  let e' := sᶜ.orderIsoOfFin hcc
  let g (y : Fin n) : Fin n := if h : y ∈ rᶜ then (e' (e.symm ⟨y,h⟩)).val else y
  have hyc (y) (hy : Taped p y) : y ∈ rᶜ := mem_compl.mpr (taped_disjoint p p.injective hy)
  have hval (y) (hy : y ∈ rᶜ) : g y = sᶜ.orderEmbOfFin hcc (e.symm ⟨y,hy⟩) := by
    simp only [g, dif_pos hy, e', coe_orderIsoOfFin_apply]
  have hgr (y) (hy : y ∈ rᶜ) : below sᶜ (g y) = below rᶜ y := by
    rw [hval y hy, below_index]
    have he : rᶜ.orderEmbOfFin rfl (e.symm ⟨y,hy⟩) = y :=
      congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
    conv_rhs => rw [← he, below_index]
  have hcmp (y) (hy : Taped p y) : below r y ≤ below s (g y) := by
    have hgy : y ≤ g y := by
      by_contra h
      have hy' : g y < y := lt_of_not_ge h
      have hgmem : g y ∈ sᶜ := by rw [hval y (hyc y hy)]; exact orderEmbOfFin_mem ..
      have hlt := below_strict hgmem hy'
      have h₁ := below_compl_add r y
      have h₂ := below_compl_add s y
      have h₃ := hcut y
      change below r y ≤ below s y at h₃
      have h₄ := hgr y (hyc y hy)
      omega
    exact (hcut y).trans (below_mono s hgy)
  have hsep (y) (hy : Taped p y) : g y ∉ s := by
    apply mem_compl.mp
    rw [hval y (hyc y hy)]
    exact orderEmbOfFin_mem ..
  have hord (y z) (hy : Taped p y) (hz : Taped p z) : y < z ↔ g y < g z := by
    rw [hval y (hyc y hy), hval z (hyc z hz)]
    change ((⟨y,hyc y hy⟩ : ↥(rᶜ : Finset (Fin n))) < ⟨z,hyc z hz⟩) ↔ _
    rw [(sᶜ.orderEmbOfFin hcc).lt_iff_lt, e.symm.lt_iff_lt]
  obtain ⟨f, hf, hr, ht⟩ := recode p p.injective s g hc hcmp hsep hord
  let q := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨q, hr, ?_⟩
  funext i
  change stamp f i = stamp p i
  unfold stamp
  rw [ht i, hr]
  cases h : tape p i with
  | none => rfl
  | some y =>
    have hy : Taped p y := ⟨i,h⟩
    change some (below sᶜ (g y)) = some (below rᶜ y)
    rw [hgr y (hyc y hy)]

end OMA.LisTail

namespace OMA.LisTail

open Finset

/-- Consecutive cuts divide the insertion ranks into the gaps of the first row. -/
noncomputable def edge {n : ℕ} (r : Finset (Fin n)) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if h : j-1 < r.card then (r.orderEmbOfFin rfl ⟨j-1,h⟩ : ℕ) + 1 else n+1

@[simp] lemma edge_zero {n : ℕ} (r : Finset (Fin n)) : edge r 0 = 0 := by simp [edge]

lemma edge_succ {n k : ℕ} (r : Finset (Fin n)) (hc : r.card = k) (i : Fin k) :
    edge r (i.val+1) = (r.orderEmbOfFin hc i : ℕ) + 1 := by
  subst k
  have hi : i.val + 1 - 1 < r.card := by simp
  simp only [edge, Nat.add_one_ne_zero, if_false, dif_pos hi]
  congr

lemma edge_end {n : ℕ} (r : Finset (Fin n)) : edge r (r.card+1) = n+1 := by simp [edge]

lemma edge_pos_le {n : ℕ} (r : Finset (Fin n)) {i : ℕ} (hi : i ≤ r.card+1) (h : 0 < i) :
    0 < edge r i := by
  rcases Nat.eq_or_lt_of_le hi with he | hl
  · simp [he, edge_end]
  · let j : Fin r.card := ⟨i-1, by omega⟩
    have hj : j.val + 1 = i := by dsimp [j]; omega
    rw [← hj, edge_succ r rfl j]
    omega

lemma edge_strict {n : ℕ} (r : Finset (Fin n)) {a b : ℕ} (h : a < b) (hb : b ≤ r.card+1) :
    edge r a < edge r b := by
  by_cases ha : a = 0
  · rw [ha, edge_zero]
    exact edge_pos_le r hb (by omega)
  · let i : Fin r.card := ⟨a-1, by omega⟩
    have hia : i.val+1 = a := by dsimp [i]; omega
    rw [← hia, edge_succ r rfl i]
    rcases Nat.eq_or_lt_of_le hb with he | hl
    · rw [he, edge_end]
      have hh := (r.orderEmbOfFin rfl i).isLt
      omega
    · let j : Fin r.card := ⟨b-1, by omega⟩
      have hjb : j.val+1 = b := by dsimp [j]; omega
      have hij : i < j := by change a-1 < b-1; omega
      have hh : (r.orderEmbOfFin rfl i : ℕ) < (r.orderEmbOfFin rfl j : ℕ) :=
        (r.orderEmbOfFin rfl).strictMono hij
      rw [← hjb, edge_succ r rfl j]
      omega

noncomputable def width {n : ℕ} (r : Finset (Fin n)) (j : ℕ) := edge r (j+1) - edge r j

abbrev gapSum (w : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, w i

lemma partial_width {n : ℕ} (r : Finset (Fin n)) (j : ℕ) (hj : j ≤ r.card+1) :
    gapSum (width r) j = edge r j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hm := (edge_strict r (a := j) (b := j+1) (by omega) hj).le
    have he := ih (by omega)
    simp only [gapSum, sum_range_succ, width] at he ⊢
    omega

lemma width_eq_row {n : ℕ} {r s : Finset (Fin n)} (hc : r.card = s.card)
    (hw : ∀ i ≤ r.card, width r i = width s i) : r = s := by
  have ht (j : ℕ) (hj : j ≤ r.card+1) : edge r j = edge s j := by
    rw [← partial_width r j hj, ← partial_width s j (by omega)]
    exact sum_congr rfl fun i hi => hw i (by have := mem_range.mp hi; omega)
  have he : r.orderEmbOfFin rfl = s.orderEmbOfFin hc.symm := by
    ext i
    have h := ht (i.val+1) (by have := i.isLt; omega)
    rw [edge_succ r rfl i, edge_succ s hc.symm i] at h
    omega
  rw [← r.map_orderEmbOfFin_univ rfl, ← s.map_orderEmbOfFin_univ hc.symm, he]

lemma partial_lt {g : ℕ → ℕ} {k a b : ℕ} (hg : ∀ i ≤ k, 0 < g i) (hab : a < b) (hb : b ≤ k+1) :
    gapSum g a < gapSum g b := by
  have h₁ : gapSum g a < gapSum g (a+1) := by
    have hpos := hg a (by omega)
    simp only [gapSum, sum_range_succ]
    omega
  exact h₁.trans_le (Finset.sum_le_sum_of_subset (range_mono (by omega)))

noncomputable def rowFrom {n k : ℕ} (g : ℕ → ℕ) (hg : ∀ i ≤ k, 0 < g i)
    (hs : gapSum g (k+1) = n+1) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin k => ⟨gapSum g (i.val+1) - 1, by
      have h : gapSum g (i.val+1) < gapSum g (k+1) := partial_lt hg (by have := i.isLt; omega) le_rfl
      have hpos : gapSum g 0 < gapSum g (i.val+1) := partial_lt hg (by omega) (by have := i.isLt; omega)
      rw [hs] at h
      omega⟩)
    (by intro i j hij
        change gapSum g (i.val+1) - 1 < gapSum g (j.val+1) - 1
        have h₁ : gapSum g 0 < gapSum g (i.val+1) := partial_lt hg (by omega) (by have := i.isLt; omega)
        have h₂ : gapSum g (i.val+1) < gapSum g (j.val+1) := partial_lt hg
          (by exact Nat.succ_lt_succ hij) (by have := j.isLt; omega)
        omega)

lemma edge_rowFrom {n k : ℕ} (g : ℕ → ℕ) (hg : ∀ i ≤ k, 0 < g i)
    (hs : gapSum g (k+1) = n+1) (j : ℕ) (hj : j ≤ k+1) :
    edge (univ.map (rowFrom g hg hs).toEmbedding) j = gapSum g j := by
  let e := rowFrom g hg hs
  let s := univ.map e.toEmbedding
  have hsc : s.card = k := by simp [s]
  change edge s j = _
  rcases Nat.eq_or_lt_of_le hj with he | hl
  · rw [he, hs, ← hsc, edge_end]
  · by_cases hz : j = 0
    · simp [hz, gapSum]
    · let i : Fin k := ⟨j-1, by omega⟩
      have hi : i.val+1 = j := by dsimp [i]; omega
      have heq : e = s.orderEmbOfFin hsc := orderEmbOfFin_unique' hsc
        (fun i => mem_map_of_mem _ (mem_univ i))
      rw [← hi, edge_succ s hsc i, ← heq]
      change gapSum g (i.val+1)-1+1 = _
      have h := partial_lt hg (a := 0) (b := i.val+1) (by omega) (by rw [hi]; omega)
      omega

lemma width_rowFrom {n k : ℕ} (g : ℕ → ℕ) (hg : ∀ i ≤ k, 0 < g i)
    (hs : gapSum g (k+1) = n+1) (j : ℕ) (hj : j ≤ k) :
    width (univ.map (rowFrom g hg hs).toEmbedding) j = g j := by
  rw [width, edge_rowFrom g hg hs _ (by omega), edge_rowFrom g hg hs _ (by omega)]
  simp [gapSum, sum_range_succ]

lemma swap_le {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) {a : ℕ} (ha : a ≤ k) :
    Equiv.swap i j a ≤ k := by
  simpa only [Equiv.swap_apply_def] using (show (if a = i then j else if a = j then i else a) ≤ k by
    split_ifs <;> assumption)

lemma sum_swap {g : ℕ → ℕ} {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    gapSum (g ∘ Equiv.swap i j) (k+1) = gapSum g (k+1) := by
  apply Finset.sum_bij (fun a _ => Equiv.swap i j a)
  · intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (swap_le hi hj (Nat.le_of_lt_succ (mem_range.mp ha))))
  · intro a _ b _ h
    exact (Equiv.swap i j).injective h
  · intro b hb
    refine ⟨Equiv.swap i j b, ?_, by simp⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (swap_le hi hj (Nat.le_of_lt_succ (mem_range.mp hb))))
  · simp

lemma swap_row {n : ℕ} (r : Finset (Fin n)) {i : ℕ} (hi : i ≤ r.card)
    (hw : width r r.card ≤ width r i) : ∃ s : Finset (Fin n),
      s.card = r.card ∧ (∀ z, below r z ≤ below s z) ∧
      ∀ j ≤ r.card, width s j = width r (Equiv.swap i r.card j) := by
  let k := r.card
  let g := width r ∘ Equiv.swap i k
  have hg (j) (hj : j ≤ k) : 0 < g j := by
    have h := swap_le hi (le_refl k) hj
    exact Nat.sub_pos_of_lt (edge_strict r (by omega) (by dsimp [k] at *; omega))
  have hs : gapSum g (k+1) = n+1 := by
    change gapSum (width r ∘ Equiv.swap i k) (k+1) = _
    rw [sum_swap hi (le_refl k), partial_width r _ le_rfl, edge_end]
  let e := rowFrom g hg hs
  let s := univ.map e.toEmbedding
  have hsc : s.card = k := by simp [s]
  have heseq : e = s.orderEmbOfFin hsc := orderEmbOfFin_unique' hsc
    (fun i => mem_map_of_mem _ (mem_univ i))
  have hrs (a : Fin k) : s.orderEmbOfFin hsc a ≤ r.orderEmbOfFin rfl a := by
    have h : gapSum g (a.val+1) ≤ gapSum (width r) (a.val+1) := by
      apply sum_le_sum
      intro j hj
      have hne : j ≠ k := by have := mem_range.mp hj; have := a.isLt; omega
      change width r (Equiv.swap i k j) ≤ width r j
      by_cases hij : j = i
      · subst j
        simpa using hw
      · simp [Equiv.swap_apply_of_ne_of_ne hij hne]
    rw [partial_width r _ (by have := a.isLt; omega), edge_succ r rfl a] at h
    rw [← heseq]
    change gapSum g (a.val+1)-1 ≤ (r.orderEmbOfFin rfl a : ℕ)
    omega
  refine ⟨s, hsc, ?_, fun j hj => width_rowFrom g hg hs j hj⟩
  intro z
  rw [below_enum r (k := k) rfl z, below_enum s hsc z]
  exact Finset.card_le_card fun a h => mem_filter.mpr ⟨mem_univ a,
    (hrs a).trans_lt (mem_filter.mp h).2⟩

lemma exists_gap (f : ℕ → ℕ) (q : ℕ) (h0 : f 0 ≤ q) : ∀ k,
    q < f (k+1) → ∃ i ≤ k, f i ≤ q ∧ q < f (i+1) := by
  intro k
  induction k with
  | zero => exact fun h => ⟨0, le_rfl, h0, h⟩
  | succ k ih =>
    intro h
    by_cases he : q < f (k+1)
    · obtain ⟨i,hi,hlo,hup⟩ := ih he
      exact ⟨i, hi.trans (Nat.le_succ _), hlo, hup⟩
    · exact ⟨k+1, le_rfl, le_of_not_gt he, h⟩

lemma edge_last_iff {n : ℕ} (r : Finset (Fin n)) (q : Fin (n+1)) :
    edge r r.card ≤ q.val ↔ ∀ z ∈ r, (z : ℕ) < q.val := by
  by_cases hz : r.card = 0
  · have he := card_eq_zero.mp hz
    simp [he]
  · let i : Fin r.card := ⟨r.card-1, by omega⟩
    have hi : i.val+1 = r.card := by dsimp [i]; omega
    conv_lhs => rw [← hi, edge_succ r rfl i]
    constructor
    · intro h z hz
      let j := (r.orderIsoOfFin rfl).symm ⟨z,hz⟩
      have hj : j ≤ i := by change j.val ≤ r.card-1; have := j.isLt; omega
      have he : r.orderEmbOfFin rfl j = z :=
        congrArg Subtype.val ((r.orderIsoOfFin rfl).apply_symm_apply ⟨z,hz⟩)
      have hlt : (r.orderEmbOfFin rfl j : ℕ) ≤ (r.orderEmbOfFin rfl i : ℕ) :=
        (r.orderEmbOfFin rfl).monotone hj
      rw [he] at hlt
      omega
    · intro h
      have hp := h _ (r.orderEmbOfFin_mem rfl i)
      omega

end OMA.LisTail

namespace OMA.LisTail

open Finset

/-- The target rank and the source gap determine the offset and the original gap sizes. -/
def Packed {n : ℕ} (p : Equiv.Perm (Fin n)) (a : Fin (n+1))
    (q : Equiv.Perm (Fin n)) (b : Fin (n+1)) (i : ℕ) : Prop :=
  (row p).card = (row q).card ∧ stamp p = stamp q ∧
  ∃ d, a.val = edge (row p) i + d ∧ b.val = edge (row q) (row q).card + d ∧
    ∀ j ≤ (row p).card, width (row p) j =
      if d < width (row q) i then width (row q) j
      else width (row q) (Equiv.swap i (row q).card j)

lemma pack_exists {n : ℕ} (p : Equiv.Perm (Fin n)) (a : Fin (n+1)) :
    ∃ q : Equiv.Perm (Fin n), ∃ b i, i ≤ (row p).card ∧ edge (row q) (row q).card ≤ (b : Fin (n+1)).val ∧ Packed p a q b i := by
  let r := row p
  let k := r.card
  obtain ⟨i, hi, hlo, hup⟩ := exists_gap (edge r) a.val (by simp) k (by rw [edge_end]; exact a.isLt)
  let d := a.val - edge r i
  have ha : a.val = edge r i + d := by dsimp [d]; omega
  have hdi : d < width r i := by unfold width; omega
  by_cases hd : d < width r k
  · have hb : edge r k + d < n+1 := by
      rw [width, edge_end] at hd
      omega
    refine ⟨p, ⟨edge r k+d,hb⟩, i, hi, Nat.le_add_right .., rfl, rfl, d, ha, rfl, ?_⟩
    intro j _
    exact (if_pos hdi).symm
  · obtain ⟨s, hsc, hs, hsw⟩ := swap_row r hi (by omega : width r k ≤ width r i)
    obtain ⟨q, hq, ht⟩ := recode_row p s hsc.symm hs
    have hswk : width s r.card = width r i := by simpa using hsw r.card le_rfl
    have wsi : width s i = width r k := by simpa using hsw i hi
    have hdb : d < width s s.card := by simpa [hsc, hswk] using hdi
    have hb : edge s s.card + d < n+1 := by
      rw [width, edge_end] at hdb
      omega
    refine ⟨q, ⟨edge s s.card+d,hb⟩, i, hi, ?_, ?_⟩
    · rw [hq]
      exact Nat.le_add_right ..
    · unfold Packed
      rw [hq]
      refine ⟨hsc.symm, ht.symm, d, ha, rfl, ?_⟩
      intro j hj
      have hswap := hsw (Equiv.swap i r.card j) (swap_le hi le_rfl hj)
      rw [if_neg (by rwa [wsi]), hsc]
      simpa using hswap.symm

lemma pack_unique {n : ℕ} {p p' q : Equiv.Perm (Fin n)} {a a' b : Fin (n+1)} {i : ℕ}
    (h : Packed p a q b i) (h' : Packed p' a' q b i) : p = p' ∧ a = a' := by
  obtain ⟨hc, ht, d, ha, hb, hw⟩ := h
  obtain ⟨hc', ht', d', ha', hb', hw'⟩ := h'
  have hdd : d = d' := by omega
  subst d'
  have hr : row p = row p' := width_eq_row (hc.trans hc'.symm) fun j hj =>
    (hw j hj).trans (hw' j (by omega)).symm
  have he : p = p' := Equiv.ext (congrFun (stamp_inj p.injective p'.injective hr (ht.trans ht'.symm)))
  exact ⟨he, Fin.ext (by rw [ha, ha', hr])⟩

abbrev Eligible (n j K : ℕ) :=
  {p : Equiv.Perm (Fin n) // (row p).card ≤ K ∧ ∀ i : Fin n, j ≤ i.val → (tape p i).isSome}

abbrev Wins {n j K : ℕ} (x : Eligible n j K × Fin (n+1)) : Prop :=
  edge (row x.1.val) (row x.1.val).card ≤ x.2.val

lemma win_count (n j K : ℕ) :
    Nat.card (Eligible n j K × Fin (n+1)) ≤
      Nat.card {x : Eligible n j K × Fin (n+1) // Wins x} * (K+1) := by
  classical
  have h (a : Eligible n j K × Fin (n+1)) :
      ∃ w : {x : Eligible n j K × Fin (n+1) // Wins x} × Fin (K+1),
        Packed a.1.val a.2 w.1.val.1.val w.1.val.2 w.2.val := by
    obtain ⟨q,b,i,hi,hw,hp⟩ := pack_exists a.1.val a.2
    have hc : (row a.1.val).card = (row q).card := hp.1
    have ht : stamp a.1.val = stamp q := hp.2.1
    have hq : (row q).card ≤ K ∧ ∀ k : Fin n, j ≤ k.val → (tape q k).isSome := by
      refine ⟨hc ▸ a.1.property.1, fun k hk => ?_⟩
      rw [← stamp_isSome, ← ht, stamp_isSome]
      exact a.1.property.2 k hk
    exact ⟨⟨⟨(⟨q,hq⟩,b), hw⟩, ⟨i,Nat.lt_succ_of_le (hi.trans a.1.property.1)⟩⟩, hp⟩
  choose f hf using h
  have hfi : Function.Injective f := by
    intro a b h
    have h' := hf b
    rw [← h] at h'
    obtain ⟨h₁,h₂⟩ := pack_unique (hf a) h'
    exact Prod.ext (Subtype.ext h₁) h₂
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hfi

end OMA.LisTail

namespace OMA.LisTail

open Finset

lemma bump_orderEmb {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (r : Finset α) (x : α) : bump (r.map e.toEmbedding) (e x) = (bump r x).map e := by
  apply (bump_spec _ _).eq
  have h := bump_spec r x
  cases he : bump r x with
  | none =>
    rw [he] at h
    change ∀ z ∈ r.map e.toEmbedding, z ≤ e x
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    exact e.monotone (h a ha)
  | some y =>
    rw [he] at h
    change BumpSpec (r.map e.toEmbedding) (e x) (some (e y))
    refine ⟨mem_map_of_mem _ h.1, e.strictMono h.2.1, ?_⟩
    intro z hz hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    exact e.monotone (h.2.2 a ha (e.lt_iff_lt.mp hx))

lemma put_orderEmb {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (r : Finset α) (x : α) (b : Option α) :
    put (r.map e.toEmbedding) (e x) (b.map e) = (put r x b).map e.toEmbedding := by
  cases b with
  | none => exact (map_insert _ _ _).symm
  | some y =>
    ext z
    simp only [put, Option.map_some, Finset.mem_insert, Finset.mem_erase, mem_map]
    constructor
    · rintro (rfl | ⟨hz, a,ha,rfl⟩)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨a, Or.inr ⟨fun he => hz (congrArg e he),ha⟩, rfl⟩
    · rintro ⟨a, rfl | ⟨hne,har⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun he => hne (e.injective he), a, har, rfl⟩

lemma row_orderEmb {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β) {n : ℕ}
    (f : Fin n → α) : row (e ∘ f) = (row f).map e.toEmbedding := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row, row, show Fin.init (e ∘ f) = e ∘ Fin.init f from rfl, ih]
    exact (by rw [Function.comp_apply, bump_orderEmb, put_orderEmb])

lemma tape_orderEmb {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β) {n : ℕ}
    (f : Fin n → α) (i : Fin n) : tape (e ∘ f) i = (tape f i).map e := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [tape, tape, show Fin.init (e ∘ f) = e ∘ Fin.init f from rfl, row_orderEmb e]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Function.comp_apply, bump_orderEmb]
    · simpa only [Fin.snoc_castSucc] using ih (Fin.init f) j

lemma next_fresh {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Fin (n+1)) :
    b ∉ Set.range (Fin.succAboveOrderEmb b ∘ p) := by
  rintro ⟨i,hi⟩
  exact Fin.succAbove_ne _ _ hi

noncomputable def nextPerm {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Fin (n+1)) : Equiv.Perm (Fin (n+1)) := by
  let f : Fin (n+1) → Fin (n+1) := Fin.snoc ((Fin.succAboveOrderEmb b : Fin n → Fin (n+1)) ∘ p) b
  have h : Function.Injective f := Fin.snoc_injective_iff.mpr
    ⟨(Fin.succAboveOrderEmb b).injective.comp p.injective, next_fresh p b⟩
  exact Equiv.ofBijective f ⟨h, Finite.surjective_of_injective h⟩

lemma next_decompose {n : ℕ} (q : Equiv.Perm (Fin (n+1))) :
    ∃ p : Equiv.Perm (Fin n), ∃ b, nextPerm p b = q := by
  classical
  let b := q (Fin.last n)
  have h (i : Fin n) : ∃ j, b.succAbove j = q i.castSucc := by
    apply Fin.exists_succAbove_eq
    intro hi
    exact Fin.castSucc_ne_last i (q.injective hi)
  choose f hf using h
  have hfi : Function.Injective f := by
    intro i j hij
    have hh := q.injective ((hf i).symm.trans ((congrArg b.succAbove hij).trans (hf j)))
    exact Fin.castSucc_injective n hh
  let p := Equiv.ofBijective f ⟨hfi, Finite.surjective_of_injective hfi⟩
  refine ⟨p,b,Equiv.ext fun i => ?_⟩
  change @Fin.snoc n (fun _ => Fin (n+1)) (Fin.succAboveOrderEmb b ∘ p) b i = q i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [b]
  · rw [Fin.snoc_castSucc]
    exact hf j

lemma next_grows {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Fin (n+1)) :
    bump (row (Fin.succAboveOrderEmb b ∘ p)) b = none ↔ edge (row p) (row p).card ≤ b.val := by
  rw [edge_last_iff]
  have he {z : Fin n} : (Fin.succAboveOrderEmb b z) ≤ b ↔ z.val < b.val := by
    change b.succAbove z ≤ b ↔ _
    have hh := Fin.succAbove_ne b z
    rw [le_iff_lt_or_eq, or_iff_left hh]
    exact Fin.succAbove_lt_iff_castSucc_lt b z
  constructor
  · intro h z hz
    have hh := bump_spec (row (Fin.succAboveOrderEmb b ∘ p)) b
    rw [h, row_orderEmb] at hh
    exact he.mp (hh _ (mem_map_of_mem _ hz))
  · intro h
    refine (bump_spec _ _).eq ?_
    change ∀ z ∈ row (Fin.succAboveOrderEmb b ∘ p), z ≤ b
    rw [row_orderEmb]
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    exact he.mpr (h a ha)

lemma eligible_back {n j K : ℕ} (hjn : j ≤ n) (p : Equiv.Perm (Fin n)) (b : Fin (n+1))
    (h : (row (nextPerm p b)).card ≤ K ∧
      ∀ i : Fin (n+1), j ≤ i.val → (tape (nextPerm p b) i).isSome) :
    ∃ hp : (row p).card ≤ K ∧ ∀ i : Fin n, j ≤ i.val → (tape p i).isSome,
      ¬ Wins (n := n) (j := j) (K := K) (⟨p,hp⟩,b) := by
  let f := Fin.succAboveOrderEmb b ∘ p
  have hlast : (bump (row f) b).isSome := by
    have hh := h.2 (Fin.last n) hjn
    change (tape (Fin.snoc f b) (Fin.last n)).isSome at hh
    simpa [tape_snoc] using hh
  have hg : bump (row f) b ≠ none := by intro he; simp [he] at hlast
  have hcard : (row p).card = (row (nextPerm p b)).card := by
    change _ = (row (Fin.snoc f b)).card
    rw [row_size_snoc (next_fresh p b)]
    have hn : (bump (row f) b).isNone = false := by cases he : bump (row f) b <;> simp_all
    change _ = (if (bump (row f) b).isNone then _ else _)
    simp only [hn, Bool.false_eq_true, if_false]
    simp [f, row_orderEmb]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hcard]
    exact h.1
  · intro i hi
    have hh := h.2 i.castSucc hi
    change (tape (Fin.snoc f b) i.castSucc).isSome at hh
    simpa [tape_snoc, f, tape_orderEmb] using hh
  · exact fun hh => hg ((next_grows p b).mpr hh)

lemma failure_count {n j K : ℕ} (hjn : j ≤ n) :
    Nat.card (Eligible (n+1) j K) ≤
      Nat.card {x : Eligible n j K × Fin (n+1) // ¬ Wins x} := by
  classical
  have hx (q : Eligible (n+1) j K) :
      ∃ x : {x : Eligible n j K × Fin (n+1) // ¬ Wins x}, nextPerm x.val.1.val x.val.2 = q.val := by
    obtain ⟨p,b,hp⟩ := next_decompose q.val
    have he := q.property
    rw [← hp] at he
    obtain ⟨h₁,h₂⟩ := eligible_back hjn p b he
    exact ⟨⟨(⟨p,h₁⟩,b),h₂⟩,hp⟩
  choose f hf using hx
  apply Nat.card_le_card_of_injective f
  intro x y he
  apply Subtype.ext
  rw [← hf x, ← hf y, he]

lemma count_partition {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x // p x} + Nat.card {x // ¬ p x} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

lemma eligible_step {n j K : ℕ} (hj : j ≤ n) :
    Nat.card (Eligible (n+1) j K) * (K+1) ≤ (Nat.card (Eligible n j K) * (n+1)) * K := by
  let T := Nat.card (Eligible n j K × Fin (n+1))
  let W := Nat.card {x : Eligible n j K × Fin (n+1) // Wins x}
  let F := Nat.card {x : Eligible n j K × Fin (n+1) // ¬ Wins x}
  have hw : T ≤ W * (K+1) := win_count n j K
  have hf : Nat.card (Eligible (n+1) j K) ≤ F := failure_count hj
  have hpart : W + F = T := count_partition (fun x => Wins x)
  have hle : (W + Nat.card (Eligible (n+1) j K)) * (K+1) ≤ T * (K+1) :=
    Nat.mul_le_mul_right _ ((Nat.add_le_add_left hf W).trans_eq hpart)
  rw [Nat.add_mul, Nat.mul_succ T K] at hle
  have ht : T = Nat.card (Eligible n j K) * (n+1) := by simp [T]
  rw [← ht]
  omega

noncomputable def mass (n j K : ℕ) : ℝ := (Nat.card (Eligible n j K) : ℝ) / (n.factorial : ℝ)

lemma mass_le_one (n j K : ℕ) : mass n j K ≤ 1 := by
  have hc : Nat.card (Eligible n j K) ≤ n.factorial := by
    have hh := Nat.card_le_card_of_injective _
      (Subtype.val_injective : Function.Injective (Subtype.val : Eligible n j K → Equiv.Perm (Fin n)))
    rwa [Nat.card_perm, Nat.card_fin] at hh
  apply (div_le_one ?_).mpr
  · exact_mod_cast hc
  · exact_mod_cast n.factorial_pos

lemma mass_step {n j K : ℕ} (hj : j ≤ n) :
    mass (n+1) j K ≤ ((K : ℝ) / (K+1)) * mass n j K := by
  have hkn : (0 : ℝ) < (K:ℝ)+1 := by positivity
  have hnn : (0 : ℝ) < (n:ℝ)+1 := by positivity
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hh : (Nat.card (Eligible (n+1) j K) : ℝ) * ((K:ℝ)+1) ≤
      ((Nat.card (Eligible n j K) : ℝ) * ((n:ℝ)+1)) * (K:ℝ) := by exact_mod_cast eligible_step (K := K) hj
  unfold mass
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  calc
    _ = ((Nat.card (Eligible (n+1) j K) : ℝ) * ((K:ℝ)+1)) /
          (((n:ℝ)+1) * n.factorial * ((K:ℝ)+1)) := by field_simp
    _ ≤ _ := by
      have he : (K : ℝ) / (K+1) * ((Nat.card (Eligible n j K) : ℝ) / n.factorial) =
          (((Nat.card (Eligible n j K) : ℝ) * ((n:ℝ)+1)) * (K:ℝ)) /
          (((n:ℝ)+1) * n.factorial * ((K:ℝ)+1)) := by field_simp
      rw [he]
      exact div_le_div_of_nonneg_right hh (by positivity)

lemma mass_iter {n j K : ℕ} (hj : j ≤ n) :
    mass n j K ≤ ((K : ℝ) / (K+1)) ^ (n-j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simpa using mass_le_one j j K
  | succ d ih =>
    rw [Nat.add_succ, pow_succ']
    exact (mass_step (by omega)).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

end OMA.LisTail

namespace OMA.LisTail

open Finset

def reflect {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (π.symm.trans Fin.revPerm)

@[simp] lemma reflect_apply_rev {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    reflect π (Fin.rev (π i)) = Fin.rev i := by
  simp [reflect, Fin.revPerm]

lemma reflect_twice {n : ℕ} (π : Equiv.Perm (Fin n)) : reflect (reflect π) = π := by
  apply Equiv.ext
  intro i
  have h := reflect_apply_rev (reflect π) (Fin.rev (π i))
  simpa using h

lemma reflect_chain {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Finset (Fin n)} (hs : IsInc π s) :
    IsInc (reflect π) (s.map (π.trans Fin.revPerm).toEmbedding) := by
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
  change Fin.rev (π i) < Fin.rev (π j) at hab
  change reflect π (Fin.rev (π i)) < reflect π (Fin.rev (π j))
  simp only [reflect_apply_rev, Fin.rev_lt_rev] at hab ⊢
  by_contra hn
  have hle : i ≤ j := le_of_not_gt hn
  rcases lt_or_eq_of_le hle with hh | rfl
  · exact (lt_asymm (hs i hi j hj hh) hab)
  · exact lt_irrefl _ hab

lemma reflect_lis {n : ℕ} (π : Equiv.Perm (Fin n)) : lis (reflect π) = lis π := by
  have h (p : Equiv.Perm (Fin n)) : lis p ≤ lis (reflect p) := by
    obtain ⟨s, hinc, hs⟩ := lis_attained p
    have hh := card_le_lis (reflect_chain hinc)
    rwa [card_map, hs] at hh
  have hh := h (reflect π)
  rw [reflect_twice] at hh
  exact le_antisymm hh (h π)

lemma reflect_eligible {n k K : ℕ} (π : Equiv.Perm (Fin n))
    (hk : k < firstMin π) (hl : lis π ≤ K) :
    (row (reflect π)).card ≤ K ∧ ∀ i : Fin n, n-k ≤ i.val → (tape (reflect π) i).isSome := by
  have hcard : (row (reflect π)).card = lis π := (row_lis _).trans (reflect_lis π)
  refine ⟨hcard ▸ hl, ?_⟩
  obtain ⟨s, hinc, hs⟩ := lis_attained π
  have hne : s.Nonempty := by
    by_contra he
    have hzero : s = ∅ := not_nonempty_iff_eq_empty.mp he
    have hn : 0 < n := Nat.zero_lt_of_lt (hk.trans_le (firstMin_le_size π))
    let i : Fin n := ⟨0,hn⟩
    have hsing : IsInc π {i} := by simp [IsInc]
    have hh := card_le_lis hsing
    rw [← hs, hzero] at hh
    simp at hh
  have hmn : k ≤ (π (s.min' hne) : ℕ) := by
    have h := firstMin_le_of_witness hne hinc hs
    omega
  let e := (π.trans Fin.revPerm).toEmbedding
  have hp : ∀ i ∈ s, (e i : ℕ) < n-k := by
    intro i hi
    have hh : π (s.min' hne) ≤ π i := by
      rcases lt_or_eq_of_le (s.min'_le i hi) with hh | hh
      · exact (hinc _ (s.min'_mem hne) _ hi hh).le
      · rw [hh]
    change (Fin.rev (π i) : ℕ) < _
    rw [Fin.val_rev]
    have hlt := (π i).isLt
    change (π (s.min' hne) : ℕ) ≤ (π i : ℕ) at hh
    omega
  refine chain_forces_taped (reflect π).injective (s := s.map e)
    ⟨fun _ _ => trivial, reflect_chain hinc⟩ (by rw [card_map, hs, hcard]) ?_
  intro i hi
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
  exact hp a ha

lemma chain_fixed_count {n : ℕ} (s : Finset (Fin n)) :
    Nat.card {p : Equiv.Perm (Fin n) // IsInc p s} * s.card.factorial ≤ n.factorial := by
  classical
  let A := {p : Equiv.Perm (Fin n) // IsInc p s}
  let extend (u : Equiv.Perm ↥s) : Equiv.Perm (Fin n) := u.subtypeCongr (Equiv.refl _)
  let f (a : A × Equiv.Perm ↥s) : Equiv.Perm (Fin n) := (extend a.2).trans a.1.val
  have hf : Function.Injective f := by
    rintro ⟨⟨p,hp⟩,u⟩ ⟨⟨q,hq⟩,v⟩ hh
    have hout (i) (hi : i ∉ s) : p i = q i := by
      have hi' := Equiv.congr_fun hh i
      change p (extend u i) = q (extend v i) at hi'
      simpa [extend, Equiv.Perm.subtypeCongr.right_apply _ _ hi] using hi'
    have hin (a : ↥s) : p (u a).val = q (v a).val := by
      have hh' := Equiv.congr_fun hh a.val
      change p (extend u a.val) = q (extend v a.val) at hh'
      simpa only [extend, Equiv.Perm.subtypeCongr.left_apply_subtype] using hh'
    let t := s.orderIsoOfFin rfl
    have hm (q' : Equiv.Perm (Fin n)) (hi : IsInc q' s) : StrictMono (fun i => q' (t i).val) :=
      fun i j hij => hi _ (t i).property _ (t j).property (t.strictMono hij)
    have hRange : Set.range (fun i => p (t i).val) = Set.range (fun i => q (t i).val) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨t.symm (v (u.symm (t i))), ?_⟩
        simpa using (hin (u.symm (t i))).symm
      · rintro ⟨i, rfl⟩
        refine ⟨t.symm (u (v.symm (t i))), ?_⟩
        simpa using hin (v.symm (t i))
    have he := (hm p hp).range_inj (hm q hq) |>.mp hRange
    have hep : p = q := by
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ s
      · simpa using congrFun he (t.symm ⟨i,hi⟩)
      · exact hout i hi
    subst q
    have huv : u = v := Equiv.ext fun a => Subtype.ext (p.injective (hin a))
    exact Prod.ext rfl huv
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_fin] at hc
  have he : Nat.card ↥s = s.card := by simp
  rwa [he] at hc

lemma count_filter_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {a // p a} = (univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (univ.filter p) (by simp)]

lemma lis_large_count (n k : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) // k ≤ lis p} * k.factorial ≤ n.choose k * n.factorial := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard k
  let A (s : Finset (Fin n)) := univ.filter fun p : Equiv.Perm (Fin n) => IsInc p s
  rw [count_filter_eq]
  have hsub : (univ.filter fun p : Equiv.Perm (Fin n) => k ≤ lis p) ⊆ S.biUnion A := by
    intro p hp
    have h := (mem_filter.mp hp).2
    obtain ⟨s, hinc, hcard⟩ := lis_attained p
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (h.trans_eq hcard.symm)
    refine mem_biUnion.mpr ⟨t, ?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,hc⟩
    · intro i hi j hj hh
      exact hinc i (ht hi) j (ht hj) hh
  calc
    _ ≤ (∑ s ∈ S, (A s).card) * k.factorial :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (card_biUnion_le))
    _ = ∑ s ∈ S, (A s).card * k.factorial := sum_mul ..
    _ ≤ ∑ s ∈ S, n.factorial := by
      apply sum_le_sum
      intro s hs
      have hh := chain_fixed_count s
      rw [count_filter_eq, (mem_powersetCard.mp hs).2] at hh
      exact hh
    _ = n.choose k * n.factorial := by simp [S, card_powersetCard]

lemma tail_count (n k K : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) // k < firstMin p} ≤
      Nat.card (Eligible n (n-k) K) + Nat.card {p : Equiv.Perm (Fin n) // K ≤ lis p} := by
  let A := {p : Equiv.Perm (Fin n) // k < firstMin p}
  let Q (p : A) : Prop := lis p.val ≤ K
  have hlo : Nat.card {p // Q p} ≤ Nat.card (Eligible n (n-k) K) :=
    Nat.card_le_card_of_injective (fun p : {p // Q p} =>
      (⟨reflect p.val.val, reflect_eligible p.val.val p.val.property p.property⟩ : Eligible n (n-k) K))
      (by intro p q h
          have hh := congrArg (fun a : Eligible n (n-k) K => reflect a.val) h
          change reflect (reflect p.val.val) = reflect (reflect q.val.val) at hh
          rw [reflect_twice, reflect_twice] at hh
          exact Subtype.ext (Subtype.ext hh))
  have hhi : Nat.card {p // ¬ Q p} ≤ Nat.card {p : Equiv.Perm (Fin n) // K ≤ lis p} :=
    Nat.card_le_card_of_injective (fun p : {p // ¬ Q p} =>
      (⟨p.val.val, (lt_of_not_ge p.property).le⟩ : {p : Equiv.Perm (Fin n) // K ≤ lis p}))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg
        (fun a : {p : Equiv.Perm (Fin n) // K ≤ lis p} => a.val) h)))
  exact (count_partition Q).symm.le.trans (Nat.add_le_add hlo hhi)

end OMA.LisTail

namespace OMA.LisTail

open Finset

noncomputable def longMass (n k : ℕ) : ℝ :=
  (Nat.card {p : Equiv.Perm (Fin n) // k ≤ lis p} : ℝ) / n.factorial

lemma longMass_le_choose (n k : ℕ) : longMass n k ≤ (n.choose k : ℝ) / k.factorial := by
  have h := lis_large_count n k
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  unfold longMass
  apply (div_le_div_iff₀ hn hk).mpr
  exact_mod_cast h

lemma factorial_three (k : ℕ) : ((k : ℝ) / 3) ^ k ≤ (k.factorial : ℝ) := by
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have h := (div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k)
  have he : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  rw [div_pow]
  exact (div_le_iff₀ (by positivity)).mpr ((h.trans (mul_le_mul_of_nonneg_right he hk.le)).trans_eq (mul_comm _ _))

lemma longMass_exp {n K : ℕ} (hK : 6 * Real.sqrt (n : ℝ) ≤ (K : ℝ)) :
    longMass n K ≤ Real.exp (-(K : ℝ)) := by
  have hfac : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast K.factorial_pos
  have hsqrt : (Real.sqrt (n : ℝ)) ^ K / (K.factorial : ℝ) ≤ (1/2 : ℝ) ^ K := by
    apply (div_le_iff₀ hfac).mpr
    calc
      _ ≤ ((K : ℝ) / 3 / 2) ^ K := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
      _ = (1/2 : ℝ) ^ K * ((K : ℝ) / 3) ^ K := by
        rw [← mul_pow]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_three K) (by positivity)
  have hquarter : longMass n K ≤ (1/4 : ℝ) ^ K := by
    calc
      _ ≤ (n.choose K : ℝ) / K.factorial := longMass_le_choose n K
      _ ≤ ((n : ℝ) ^ K / (K.factorial : ℝ)) / K.factorial :=
        div_le_div_of_nonneg_right (Nat.choose_le_pow_div K n) hfac.le
      _ = (Real.sqrt (n : ℝ) ^ K / (K.factorial : ℝ)) ^ 2 := by
        rw [div_div, div_pow, sq (K.factorial : ℝ), ← pow_mul, mul_comm K 2, pow_mul,
          Real.sq_sqrt (Nat.cast_nonneg n)]
      _ ≤ ((1/2 : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (by positivity) hsqrt _
      _ = (1/4 : ℝ) ^ K := by rw [← pow_mul, mul_comm K 2, pow_mul]; norm_num
  have he : (1/4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.exp_one_lt_three]
  exact hquarter.trans (by
    rw [show -(K : ℝ) = (K : ℝ) * (-1) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he _)

lemma mass_exp {n j K : ℕ} (hj : j ≤ n) :
    mass n j K ≤ Real.exp (-((n-j : ℕ) : ℝ) / ((K : ℝ)+1)) := by
  apply (mass_iter hj).trans
  have hK : (0 : ℝ) < (K : ℝ)+1 := by positivity
  have he : (K : ℝ) / (K+1) ≤ Real.exp (-1 / ((K : ℝ)+1)) := by
    convert Real.add_one_le_exp (-1 / ((K : ℝ)+1)) using 1
    field_simp
    ring
  rw [show -((n-j : ℕ) : ℝ) / ((K : ℝ)+1) =
      ((n-j : ℕ) : ℝ) * (-1 / ((K : ℝ)+1)) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) he _

noncomputable def tailMass (n k : ℕ) : ℝ :=
  (Nat.card {p : Equiv.Perm (Fin n) // k < firstMin p} : ℝ) / n.factorial

lemma tailMass_le (n k K : ℕ) : tailMass n k ≤ mass n (n-k) K + longMass n K := by
  unfold tailMass mass longMass
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast tail_count n k K) (Nat.cast_nonneg _)

lemma tailMass_scaled {n : ℕ} {t : ℝ} (ht : 0 < t) (htr : t < Real.sqrt (n : ℝ)) :
    tailMass n ⌊t * Real.sqrt (n : ℝ)⌋₊ ≤
      (Real.exp (1/13) + 1) * Real.exp ((-1/13 : ℝ) * t) := by
  let x := Real.sqrt (n : ℝ)
  let k := ⌊t * x⌋₊
  let K := 6 * ⌈x⌉₊
  have hx : 0 < x := ht.trans htr
  have hn : n ≠ 0 := by intro hn; simp [x, hn] at hx
  have hx1 : 1 ≤ x := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have hx2 : x * x = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hkn : k ≤ n := Nat.floor_le_of_le (by nlinarith [mul_le_mul_of_nonneg_right htr.le hx.le])
  have hK : 6*x ≤ (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith [Nat.le_ceil x]
  have hKtop : (K : ℝ)+1 ≤ 13*x := by
    dsimp [K]
    push_cast
    linarith [Nat.ceil_lt_add_one hx.le]
  have hd : (k : ℝ) / x ≤ 13 * ((k : ℝ) / ((K : ℝ)+1)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hx (by positivity)).mpr
    calc
      _ ≤ (k : ℝ) * (13*x) := mul_le_mul_of_nonneg_left hKtop (Nat.cast_nonneg k)
      _ = _ := by ring
  have ht' : t ≤ 13 * ((k : ℝ) / ((K : ℝ)+1)) + 1 := by
    calc
      t ≤ ((k : ℝ)+1) / x := (le_div_iff₀ hx).mpr (Nat.lt_floor_add_one _).le
      _ = (k : ℝ) / x + 1/x := add_div ..
      _ ≤ _ := add_le_add hd (by rw [div_le_iff₀ hx]; linarith)
  have hmass : mass n (n-k) K ≤ Real.exp ((1-t)/13) := by
    refine (mass_exp (Nat.sub_le _ _)).trans ?_
    rw [Nat.sub_sub_self hkn]
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  have hlong : longMass n K ≤ Real.exp ((-1/13 : ℝ) * t) :=
    (longMass_exp hK).trans (Real.exp_le_exp.mpr (by linarith))
  refine (tailMass_le n k K).trans ((add_le_add hmass hlong).trans_eq ?_)
  rw [show (1-t)/13 = 1/13 + (-1/13 : ℝ)*t by ring, Real.exp_add]
  ring

lemma scaled_firstMin_le {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (firstMin p : ℝ) / Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)),
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast firstMin_le_size p

lemma survival_tailMass {n : ℕ} {t : ℝ} (ht : 0 < t) (hx : 0 < Real.sqrt (n : ℝ)) :
    (∑ p : Equiv.Perm (Fin n), (Set.Ioo 0 ((firstMin p : ℝ) / Real.sqrt (n : ℝ))).indicator
      (fun _ => (1 : ℝ)) t) / (n.factorial : ℝ) = tailMass n ⌊t * Real.sqrt (n : ℝ)⌋₊ := by
  classical
  unfold tailMass
  rw [count_filter_eq]
  congr 1
  let k : ℕ := ⌊t * Real.sqrt (n : ℝ)⌋₊
  calc
    _ = ∑ p : Equiv.Perm (Fin n), if k < firstMin p then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro p _
      rw [Set.indicator]
      have hp : t ∈ Set.Ioo 0 ((firstMin p : ℝ) / Real.sqrt (n : ℝ)) ↔ k < firstMin p := by
        rw [Set.mem_Ioo, and_iff_right ht, lt_div_iff₀ hx]
        exact (Nat.floor_lt (mul_nonneg ht.le hx.le)).symm
      simp only [hp]
    _ = _ := Finset.sum_boole _ _

end OMA.LisTail

open OMA.LisTail MeasureTheory

theorem OMA.solution : OMA.R_mo_510614_R1.H2 := by
  classical
  unfold OMA.R_mo_510614_R1.H2
  let F : ℝ → ℝ := fun t => (Real.exp (1/13) + 1) * Real.exp ((-1/13 : ℝ) * t)
  let g := (Set.Ioi (0 : ℝ)).indicator F
  have hg : Integrable g := by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/13 : ℝ) < 0) 0).const_mul _
  refine ⟨g, hg, ?_⟩
  intro n t
  by_cases ht : 0 < t
  · have heg : g t = F t := Set.indicator_of_mem ht F
    rw [heg]
    by_cases htn : t < Real.sqrt (n : ℝ)
    · rw [survival_tailMass ht (ht.trans htn)]
      exact tailMass_scaled ht htn
    · have hni (p : Equiv.Perm (Fin n)) :
          t ∉ Set.Ioo 0 ((firstMin p : ℝ) / Real.sqrt (n : ℝ)) := fun hm =>
        htn (hm.2.trans_le (scaled_firstMin_le p))
      simp only [Set.indicator_of_notMem (hni _), Finset.sum_const_zero, zero_div]
      dsimp [F]
      positivity
  · have hni (x : ℝ) : t ∉ Set.Ioo 0 x := fun hm => ht hm.1
    have hnt : t ∉ Set.Ioi (0 : ℝ) := ht
    simp only [g, Set.indicator_of_notMem (hni _), Set.indicator_of_notMem hnt,
      Finset.sum_const_zero, zero_div, le_refl]
