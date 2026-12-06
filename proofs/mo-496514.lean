import OMAStatements.S_mo_496514

-- Problem: mo-496514
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Function Filter
open scoped BigOperators Topology

noncomputable section
namespace FringeProof
open OMA.S_mo_496514
private abbrev RTree := OMA.S_mo_496514.RootedTree
open scoped Classical

-- Parent-map trees on arbitrary vertex types, before relabeling by a Fin type.
structure Tree (α : Type) where
  root : α
  up : α → α
  fixed : up root = root
  hits : ∀ x, ∃ k : ℕ, (up^[k]) x = root

namespace Tree

variable {α β γ : Type}

def ofRooted (T : RTree) : Tree (Fin T.size) :=
  ⟨T.root, T.parent, T.root_parent, T.reaches_root⟩

structure Iso (P : Tree α) (Q : Tree β) where
  e : α ≃ β
  atRoot : e P.root = Q.root
  up_eq : ∀ a, e (P.up a) = Q.up (e a)

def Iso.refl (P : Tree α) : P.Iso P := ⟨Equiv.refl _, rfl, fun _ => rfl⟩

def Iso.symm {P : Tree α} {Q : Tree β} (e : P.Iso Q) : Q.Iso P where
  e := e.e.symm
  atRoot := e.e.symm_apply_eq.mpr e.atRoot.symm
  up_eq a := e.e.symm_apply_eq.mpr (by rw [e.up_eq, e.e.apply_symm_apply])

def Iso.trans {P : Tree α} {Q : Tree β} {R : Tree γ} (e : P.Iso Q) (f : Q.Iso R) :
    P.Iso R := ⟨e.e.trans f.e, by simp [e.atRoot, f.atRoot],
      fun a => by simp [e.up_eq, f.up_eq]⟩

theorem Iso.not_root {P : Tree α} {Q : Tree β} (e : P.Iso Q) (a : α) :
    e.e a ≠ Q.root ↔ a ≠ P.root := by rw [← e.atRoot, e.e.injective.ne_iff]

def ofEquiv (P : Tree α) (e : α ≃ β) : Tree β where
  root := e P.root
  up b := e (P.up (e.symm b))
  fixed := by simp [P.fixed]
  hits b := by
    obtain ⟨k, hk⟩ := P.hits (e.symm b)
    have h : Function.Semiconj e P.up (fun b => e (P.up (e.symm b))) := by intro a; simp
    exact ⟨k, by rw [← e.apply_symm_apply b, ← (h.iterate_right k).eq, hk]⟩

def reindexIso (P : Tree α) (e : α ≃ β) : P.Iso (P.ofEquiv e) :=
  ⟨e, rfl, fun a => by simp [ofEquiv]⟩

def toRooted (P : Tree α) [Fintype α] : RTree :=
  let Q := P.ofEquiv (Fintype.equivFin α)
  ⟨_, Q.root, Q.up, Q.fixed, Q.hits⟩

def toRootedIso (P : Tree α) [Fintype α] : P.Iso (ofRooted P.toRooted) :=
  P.reindexIso (Fintype.equivFin α)

def Kids (P : Tree α) (v : α) : Set α := {x | x ≠ P.root ∧ P.up x = v}

def weight (P : Tree α) : ℕ := {v | (P.Kids v).ncard = 0}.ncard

def permitted (P : Tree α) : Prop := ∀ v, (P.Kids v).ncard ≠ 1

def Iso.kids {P : Tree α} {Q : Tree β} (e : P.Iso Q) (a : α) :
    P.Kids a ≃ Q.Kids (e.e a) :=
  e.e.subtypeEquiv fun x => by
    change (x ≠ P.root ∧ P.up x = a) ↔ (e.e x ≠ Q.root ∧ Q.up (e.e x) = e.e a)
    rw [e.not_root, ← e.up_eq, e.e.injective.eq_iff]

theorem Iso.kids_card {P : Tree α} {Q : Tree β} (e : P.Iso Q) (a : α) :
    (P.Kids a).ncard = (Q.Kids (e.e a)).ncard := Nat.card_congr (e.kids a)

theorem Iso.weight_eq {P : Tree α} {Q : Tree β} (e : P.Iso Q) : P.weight = Q.weight :=
  Nat.card_congr (e.e.subtypeEquiv fun a => by
    change (P.Kids a).ncard = 0 ↔ (Q.Kids (e.e a)).ncard = 0
    rw [e.kids_card])

theorem Iso.permitted_iff {P : Tree α} {Q : Tree β} (e : P.Iso Q) :
    P.permitted ↔ Q.permitted := by
  constructor
  · intro h b
    obtain ⟨a, rfl⟩ := e.e.surjective b
    rw [← e.kids_card]
    exact h a
  · intro h a
    rw [e.kids_card]
    exact h _

def depth (P : Tree α) (a : α) : ℕ := Nat.find (P.hits a)

theorem depth_spec (P : Tree α) (a : α) : (P.up^[P.depth a]) a = P.root :=
  Nat.find_spec (P.hits a)

theorem depth_zero_iff (P : Tree α) (a : α) : P.depth a = 0 ↔ a = P.root := by
  constructor
  · intro h
    simpa [h] using P.depth_spec a
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (P.hits P.root) (m := 0) rfl)

theorem depth_up (P : Tree α) (a : α) : P.depth (P.up a) = P.depth a - 1 := by
  by_cases ha : a = P.root
  · subst a
    simp [P.fixed, (P.depth_zero_iff _).mpr rfl]
  · have h₀ : 0 < P.depth a := Nat.pos_of_ne_zero (fun h => ha ((P.depth_zero_iff a).mp h))
    have h₁ : P.depth a ≤ P.depth (P.up a) + 1 :=
      Nat.find_min' (P.hits a) (by rw [iterate_succ_apply]; exact P.depth_spec _)
    have h₂ : (P.up^[P.depth a - 1]) (P.up a) = P.root := by
      rw [← iterate_succ_apply]
      have hh : (P.depth a - 1).succ = P.depth a := by omega
      rw [hh, P.depth_spec]
    have h₃ : P.depth (P.up a) ≤ P.depth a - 1 := Nat.find_min' (P.hits _) h₂
    omega

theorem depth_iter (P : Tree α) (a : α) (k : ℕ) :
    P.depth ((P.up^[k]) a) = P.depth a - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', P.depth_up, ih]; omega

def Below (P : Tree α) (v : α) : Set α := {a | ∃ k : ℕ, (P.up^[k]) a = v}

theorem self_below (P : Tree α) (v : α) : v ∈ P.Below v := ⟨0, rfl⟩

theorem below_of_up (P : Tree α) {v a : α} (h : P.up a ∈ P.Below v) :
    a ∈ P.Below v := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k+1, (iterate_succ_apply _ _ _).trans hk⟩

theorem up_below (P : Tree α) {v a : α} (h : a ∈ P.Below v) (ha : a ≠ v) :
    P.up a ∈ P.Below v := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact (ha hk).elim
  | succ k => exact ⟨k, hk⟩

theorem depth_le_of_below (P : Tree α) {v a : α} (h : a ∈ P.Below v) :
    P.depth v ≤ P.depth a := by
  obtain ⟨k, rfl⟩ := h
  rw [P.depth_iter]
  exact Nat.sub_le ..

def restrictUp (P : Tree α) (v : α) (a : P.Below v) : P.Below v := by
  classical
  exact if h : a.val = v then a else ⟨P.up a.val, P.up_below a.property h⟩

theorem restrictUp_val_ne (P : Tree α) (v : α) (a : P.Below v)
    (h : a.val ≠ v) : (P.restrictUp v a).val = P.up a.val := by
  unfold restrictUp
  rw [dif_neg h]

def atVertex (P : Tree α) (v : α) : Tree (P.Below v) where
  root := ⟨v, P.self_below v⟩
  up := P.restrictUp v
  fixed := by simp [restrictUp]
  hits a := by
    suffices ∀ k (b : P.Below v), (P.up^[k]) b.val = v →
        ∃ j, ((P.restrictUp v)^[j]) b = ⟨v, P.self_below v⟩ by
      obtain ⟨k, hk⟩ := a.property
      exact this k a hk
    intro k
    induction k with
    | zero => intro b hb; exact ⟨0, Subtype.ext hb⟩
    | succ k ih =>
      intro b hb
      by_cases h : b.val = v
      · exact ⟨0, Subtype.ext h⟩
      · have hb' : (P.up^[k]) (P.restrictUp v b).val = v := by
          simpa [restrictUp, h, iterate_succ_apply] using hb
        obtain ⟨j, hj⟩ := ih _ hb'
        exact ⟨j+1, (iterate_succ_apply _ _ _).trans hj⟩

-- A fringe embedding preserves the parent of each nonroot vertex and all children.
structure Branch (P : Tree α) (Q : Tree β) where
  e : α ↪ β
  up_eq : ∀ a, a ≠ P.root → e (P.up a) = Q.up (e a)
  closed : ∀ a b, b ≠ Q.root → Q.up b = e a → ∃ c, c ≠ P.root ∧ e c = b

def Iso.branch {P : Tree α} {Q : Tree β} (i : P.Iso Q) : P.Branch Q where
  e := i.e.toEmbedding
  up_eq a _ := i.up_eq a
  closed a b hb _ := ⟨i.e.symm b, (i.not_root _).mp (by simpa using hb), i.e.apply_symm_apply b⟩

theorem Branch.not_root {P : Tree α} {Q : Tree β} (i : P.Branch Q) {a : α}
    (ha : a ≠ P.root) : i.e a ≠ Q.root := by
  intro h
  have he : P.up a = a := i.e.injective (by rw [i.up_eq a ha, h, Q.fixed])
  have hd := P.depth_up a
  rw [he] at hd
  exact ha ((P.depth_zero_iff a).mp (by omega))

def Branch.trans {P : Tree α} {Q : Tree β} {R : Tree γ} (i : P.Branch Q) (j : Q.Branch R) :
    P.Branch R where
  e := i.e.trans j.e
  up_eq a ha := by
    change j.e (i.e (P.up a)) = _
    rw [i.up_eq a ha, j.up_eq _ (i.not_root ha)]
    rfl
  closed a b hb hu := by
    obtain ⟨c, hc, rfl⟩ := j.closed (i.e a) b hb hu
    have hc' : Q.up c = i.e a := j.e.injective ((j.up_eq c hc).trans hu)
    obtain ⟨d, hd, rfl⟩ := i.closed a c hc hc'
    exact ⟨d, hd, rfl⟩

def Branch.kids {P : Tree α} {Q : Tree β} (i : P.Branch Q) (a : α) :
    P.Kids a ≃ Q.Kids (i.e a) := by
  let f (c : P.Kids a) : Q.Kids (i.e a) :=
    ⟨i.e c.val, i.not_root c.property.1, by rw [← i.up_eq _ c.property.1, c.property.2]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro c d h
    exact Subtype.ext (i.e.injective (congrArg Subtype.val h))
  · intro b
    obtain ⟨c, hc, he⟩ := i.closed a b.val b.property.1 b.property.2
    have hup : P.up c = a := i.e.injective (by rw [i.up_eq _ hc, he, b.property.2])
    exact ⟨⟨c, hc, hup⟩, Subtype.ext he⟩

theorem Branch.kids_card {P : Tree α} {Q : Tree β} (i : P.Branch Q) (a : α) :
    (P.Kids a).ncard = (Q.Kids (i.e a)).ncard := Nat.card_congr (i.kids a)

def vertexBranch (P : Tree α) (v : α) : (P.atVertex v).Branch P where
  e := Function.Embedding.subtype _
  up_eq a ha := by
    have h : a.val ≠ v := fun h => ha (Subtype.ext h)
    simp [atVertex, restrictUp, h]
  closed a b hb hu := by
    have h : b ≠ v := by
      intro he
      subst b
      have h₁ := P.depth_le_of_below a.property
      have h₂ := P.depth_up v
      change P.up v = a.val at hu
      rw [hu] at h₂
      have h₃ : P.depth v ≠ 0 := fun hz => hb ((P.depth_zero_iff v).mp hz)
      omega
    exact ⟨⟨b, P.below_of_up (hu.symm ▸ a.property)⟩, fun he => h (congrArg Subtype.val he), rfl⟩

theorem Branch.into_below {P : Tree α} {Q : Tree β} (i : P.Branch Q) (a : α) :
    i.e a ∈ Q.Below (i.e P.root) := by
  obtain ⟨k, hk⟩ := P.hits a
  induction k generalizing a with
  | zero =>
    change a = P.root at hk
    rw [hk]
    exact Q.self_below _
  | succ k ih =>
    by_cases h : a = P.root
    · rw [h]
      exact Q.self_below _
    · apply Q.below_of_up
      rw [← i.up_eq a h]
      exact ih _ ((iterate_succ_apply _ _ _).symm.trans hk)

theorem Branch.onto_below {P : Tree α} {Q : Tree β} (i : P.Branch Q)
    (b : β) (hb : b ∈ Q.Below (i.e P.root)) : ∃ a, i.e a = b := by
  obtain ⟨k, hk⟩ := hb
  induction k generalizing b with
  | zero => exact ⟨P.root, hk.symm⟩
  | succ k ih =>
    by_cases h : b = Q.root
    · subst b
      have hq : (Q.up^[k+1]) Q.root = Q.root := Function.iterate_fixed Q.fixed _
      exact ⟨P.root, hk.symm.trans hq⟩
    · obtain ⟨a, ha⟩ := ih (Q.up b) ((iterate_succ_apply _ _ _).symm.trans hk)
      obtain ⟨c, _, hc⟩ := i.closed a b h ha.symm
      exact ⟨c, hc⟩

def Branch.isoAt {P : Tree α} {Q : Tree β} (i : P.Branch Q) :
    P.Iso (Q.atVertex (i.e P.root)) := by
  let f (a : α) : Q.Below (i.e P.root) := ⟨i.e a, i.into_below a⟩
  have hf : Function.Bijective f := ⟨fun _ _ h => i.e.injective (congrArg Subtype.val h),
    fun b => by obtain ⟨a, ha⟩ := i.onto_below b.val b.property; exact ⟨a, Subtype.ext ha⟩⟩
  refine ⟨Equiv.ofBijective f hf, rfl, fun a => ?_⟩
  change f (P.up a) = Q.restrictUp _ (f a)
  by_cases ha : a = P.root
  · subst a
    simp [f, P.fixed, restrictUp]
  · have h : i.e a ≠ i.e P.root := fun h => ha (i.e.injective h)
    apply Subtype.ext
    simpa [f, restrictUp, h] using i.up_eq a ha

theorem depth_one_iff (P : Tree α) (a : α) :
    P.depth a = 1 ↔ a ∈ P.Kids P.root := by
  constructor
  · intro h
    refine ⟨fun he => ?_, ?_⟩
    · have := (P.depth_zero_iff a).mpr he
      omega
    · exact (P.depth_zero_iff _).mp (by rw [P.depth_up, h])
  · intro h
    have h₁ := P.depth_up a
    rw [h.2, (P.depth_zero_iff _).mpr rfl] at h₁
    have h₂ : P.depth a ≠ 0 := fun hz => h.1 ((P.depth_zero_iff a).mp hz)
    omega

theorem root_children_partition (P : Tree α) {a : α} (ha : a ≠ P.root) :
    ∃! c : P.Kids P.root, a ∈ P.Below c.val := by
  have h₀ : P.depth a ≠ 0 := fun h => ha ((P.depth_zero_iff a).mp h)
  let k := P.depth a - 1
  let c : P.Kids P.root :=
    ⟨(P.up^[k]) a, (P.depth_one_iff _).mp (by rw [P.depth_iter]; dsimp [k]; omega)⟩
  refine ⟨c, ⟨k, rfl⟩, fun d hd => ?_⟩
  obtain ⟨j, hj⟩ := hd
  have h₁ : P.depth d.val = 1 := (P.depth_one_iff _).mpr d.property
  rw [← hj, P.depth_iter] at h₁
  have h₂ : j = k := by dsimp [k]; omega
  exact Subtype.ext (by change d.val = (P.up^[k]) a; rw [← hj, h₂])

variable {ι : Type} {B : ι → Type}

def mergeUp (P : (i : ι) → Tree (B i)) : Option (Σ i, B i) → Option (Σ i, B i) := by
  classical
  exact fun
    | none => none
    | some ⟨i, a⟩ => if a = (P i).root then none else some ⟨i, (P i).up a⟩

def merge (P : (i : ι) → Tree (B i)) : Tree (Option (Σ i, B i)) where
  root := none
  up := mergeUp P
  fixed := rfl
  hits a := by
    classical
    cases a with
    | none => exact ⟨0, rfl⟩
    | some a =>
      obtain ⟨i, a⟩ := a
      obtain ⟨k, hk⟩ := (P i).hits a
      induction k generalizing a with
      | zero =>
        change a = (P i).root at hk
        exact ⟨1, by simp [mergeUp, hk]⟩
      | succ k ih =>
        by_cases h : a = (P i).root
        · exact ⟨1, by simp [mergeUp, h]⟩
        · obtain ⟨j, hj⟩ := ih ((P i).up a) ((iterate_succ_apply _ _ _).symm.trans hk)
          exact ⟨j+1, by simpa [iterate_succ_apply, mergeUp, h] using hj⟩

def mergeBranch (P : (i : ι) → Tree (B i)) (i : ι) : (P i).Branch (merge P) where
  e := ⟨fun a => some ⟨i, a⟩, fun _ _ h => by simpa using h⟩
  up_eq a ha := by
    change some (Sigma.mk i ((P i).up a)) = mergeUp P (some (Sigma.mk i a))
    simp [mergeUp, ha]
  closed a b hb hu := by
    classical
    cases b with
    | none => exact (hb rfl).elim
    | some b =>
      obtain ⟨j, b⟩ := b
      change (if b = (P j).root then none else some (Sigma.mk j ((P j).up b))) = some (Sigma.mk i a) at hu
      split at hu
      · contradiction
      · rename_i h
        have he := congrArg Sigma.fst (Option.some.inj hu)
        change j = i at he
        subst j
        exact ⟨b, h, rfl⟩

def mergeKids (P : (i : ι) → Tree (B i)) : ι ≃ (merge P).Kids (merge P).root := by
  let f (i : ι) : (merge P).Kids (merge P).root :=
    ⟨some ⟨i, (P i).root⟩, by simp [Kids, merge, mergeUp]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    exact congrArg Sigma.fst (Option.some.inj (congrArg Subtype.val h))
  · intro b
    obtain ⟨b, h⟩ := b
    cases b with
    | none => exact (h.1 rfl).elim
    | some b =>
      obtain ⟨i, a⟩ := b
      classical
      have h' : a = (P i).root := by
        have hh := h.2
        change (if a = (P i).root then none else some (Sigma.mk i ((P i).up a))) = none at hh
        split at hh <;> first | assumption | contradiction
      exact ⟨i, Subtype.ext (by simp [f, h'])⟩

def decompose (P : Tree α) :
    (merge (fun c : P.Kids P.root => P.atVertex c.val)).Iso P := by
  let f : Option (Σ c : P.Kids P.root, P.Below c.val) → α := fun
    | none => P.root
    | some ⟨_, a⟩ => a.val
  have hn (c : P.Kids P.root) (a : P.Below c.val) : a.val ≠ P.root := by
    have hc := (P.depth_one_iff _).mpr c.property
    have ha := P.depth_le_of_below a.property
    intro eq
    rw [eq, (P.depth_zero_iff _).mpr rfl] at ha
    omega
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b => exact ((hn b.1 b.2) h.symm).elim
      | some a =>
        cases b with
        | none => exact ((hn a.1 a.2) h).elim
        | some b =>
          obtain ⟨c, a⟩ := a
          obtain ⟨d, b⟩ := b
          change a.val = b.val at h
          obtain ⟨j, _, hj⟩ := P.root_children_partition (hn c a)
          have he : c = d := (hj c a.property).trans (hj d (h ▸ b.property)).symm
          subst d
          rw [(Subtype.ext h : a = b)]
    · intro a
      by_cases h : a = P.root
      · exact ⟨none, h.symm⟩
      · obtain ⟨c, hc, _⟩ := P.root_children_partition h
        exact ⟨some ⟨c, ⟨a, hc⟩⟩, rfl⟩
  refine ⟨Equiv.ofBijective f hf, rfl, fun a => ?_⟩
  cases a with
  | none => exact P.fixed.symm
  | some a =>
    obtain ⟨c, a⟩ := a
    change f (mergeUp (fun c : P.Kids P.root => P.atVertex c.val) (some ⟨c, a⟩)) = P.up a.val
    classical
    by_cases h : a.val = c.val
    · have he : a = (P.atVertex c.val).root := Subtype.ext h
      simp [mergeUp, he, f]
      exact c.property.2.symm
    · have he : a ≠ (P.atVertex c.val).root := fun he => h (congrArg Subtype.val he)
      simp only [mergeUp, if_neg he, f]
      simp [atVertex, restrictUp, h]

def mergeIso {κ : Type} {C : κ → Type} {P : (i : ι) → Tree (B i)}
    {Q : (j : κ) → Tree (C j)} (e : ι ≃ κ) (g : ∀ i, (P i).Iso (Q (e i))) :
    (merge P).Iso (merge Q) where
  e := (Equiv.sigmaCongr e fun i => (g i).e).optionCongr
  atRoot := rfl
  up_eq a := by
    classical
    cases a with
    | none => rfl
    | some a =>
      obtain ⟨i, a⟩ := a
      change ((Equiv.sigmaCongr e fun i => (g i).e).optionCongr)
        (mergeUp P (some (Sigma.mk i a))) =
          mergeUp Q (some (Sigma.mk (e i) ((g i).e a)))
      by_cases h : a = (P i).root
      · subst a
        simp [mergeUp, (g i).atRoot]
      · have h' := ((g i).not_root a).mpr h
        simp only [mergeUp, if_neg h, if_neg h']
        change some (Sigma.mk (e i) ((g i).e ((P i).up a))) =
          some (Sigma.mk (e i) ((Q (e i)).up ((g i).e a)))
        rw [(g i).up_eq]

theorem merge_permitted [Fintype ι] (P : (i : ι) → Tree (B i))
    (h : ∀ i, (P i).permitted) (hc : Fintype.card ι ≠ 1) : (merge P).permitted := by
  intro v
  cases v with
  | none =>
    change ((merge P).Kids (merge P).root).ncard ≠ 1
    rw [show ((merge P).Kids (merge P).root).ncard = Fintype.card ι from
      (Nat.card_congr (mergeKids P)).symm.trans (Nat.card_eq_fintype_card)]
    exact hc
  | some a =>
    obtain ⟨i, a⟩ := a
    exact ((mergeBranch P i).kids_card a) ▸ h i a

theorem merge_weight [Fintype ι] [∀ i, Fintype (B i)] [Nonempty ι]
    (P : (i : ι) → Tree (B i)) :
    (merge P).weight = ∑ i, (P i).weight := by
  classical
  let L (i : ι) := {v : B i | ((P i).Kids v).ncard = 0}
  let Z := {v : Option (Σ i, B i) | ((merge P).Kids v).ncard = 0}
  let f (a : Σ i, L i) : Z :=
    ⟨some ⟨a.1, a.2.val⟩, ((mergeBranch P a.1).kids_card a.2.val).symm.trans a.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ he
      have he' : Sigma.mk i a.val = Sigma.mk j b.val := Option.some.inj (congrArg Subtype.val he)
      have hij : i = j := congrArg Sigma.fst he'
      subst j
      have hab : a.val = b.val := by simpa using he'
      rw [(Subtype.ext hab : a = b)]
    · rintro ⟨a,ha⟩
      cases a with
      | none =>
        have h : ((merge P).Kids (merge P).root).Nonempty :=
          ⟨_, ((mergeKids P) (Classical.choice ‹Nonempty ι›)).property⟩
        exact (((Set.ncard_pos (Set.toFinite _)).mpr h).ne' ha).elim
      | some a =>
        obtain ⟨i,a⟩ := a
        exact ⟨⟨i, a, ((mergeBranch P i).kids_card a).trans ha⟩, rfl⟩
  change Nat.card Z = ∑ i, Nat.card (L i)
  simp only [Nat.card_eq_fintype_card]
  rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_sigma]

theorem weight_pos [Fintype α] (P : Tree α) : 0 < P.weight := by
  classical
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ P.depth ⟨P.root, Finset.mem_univ _⟩
  have hv' : P.Kids v = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h1 := P.depth_up u
    rw [hu.2] at h1
    have h2 := hv u (Finset.mem_univ u)
    have h3 : P.depth u ≠ 0 := fun h => hu.1 ((P.depth_zero_iff _).mp h)
    omega
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, by simp [hv']⟩

def unitTree : Tree Unit := ⟨(), id, rfl, fun a => ⟨0, by cases a; rfl⟩⟩

theorem unit_kids : unitTree.Kids () = ∅ := by ext a; cases a; simp [Kids, unitTree]

theorem unit_permitted : unitTree.permitted := by intro a; cases a; simp [unit_kids]

theorem unit_weight : unitTree.weight = 1 := by
  have h : {v | (unitTree.Kids v).ncard = 0} = ({()} : Set Unit) := by
    ext a; cases a; simp [unit_kids]
  simp [weight, h]

def unitIso (P : Tree α) (h : (P.Kids P.root).ncard = 0) [Fintype α] :
    P.Iso unitTree := by
  have hu : ∀ a, a = P.root := by
    intro a
    by_contra ha
    obtain ⟨c, _⟩ := P.root_children_partition ha
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨c.val,c.property⟩).ne' h
  letI : Unique α := ⟨⟨P.root⟩, hu⟩
  exact ⟨Equiv.ofUnique _ _, rfl, fun _ => rfl⟩

theorem hasLeaves_iff (T : RTree) (n : ℕ) :
    HasLeaves T n ↔ (ofRooted T).permitted ∧ (ofRooted T).weight = n := Iff.rfl

theorem sameShape_iff (S T : RTree) :
    SameShape S T ↔ Nonempty ((ofRooted S).Iso (ofRooted T)) := by
  exact ⟨fun ⟨e, r, u⟩ => ⟨⟨e,r,u⟩⟩, fun ⟨⟨e,r,u⟩⟩ => ⟨e,r,u⟩⟩

theorem hasFringe_iff (T K : RTree) :
    HasFringe T K ↔ Nonempty ((ofRooted K).Branch (ofRooted T)) := by
  constructor
  · intro h
    obtain ⟨v,e,er,eu⟩ := h
    have i : (ofRooted K).Iso ((ofRooted T).atVertex v) := by
      classical
      refine ⟨e, Subtype.ext er, fun a => ?_⟩
      by_cases ha : a = K.root
      · subst a
        change e (K.parent K.root) = (ofRooted T).restrictUp v (e K.root)
        simp [K.root_parent, restrictUp, er]
      · have hv : (e a).val ≠ v := fun h => ha (e.injective (Subtype.ext (h.trans er.symm)))
        apply Subtype.ext
        change (e (K.parent a)).val = ((ofRooted T).restrictUp v (e a)).val
        exact (eu a ha).trans ((ofRooted T).restrictUp_val_ne v (e a) hv).symm
    exact ⟨i.branch.trans ((ofRooted T).vertexBranch v)⟩
  · rintro ⟨i⟩
    refine ⟨i.e (ofRooted K).root, i.isoAt.e, rfl, fun a ha => ?_⟩
    exact i.up_eq a ha

end Tree

section Multisets
variable {A B : Type}

def mass (w : A → ℕ) (m : Multiset A) := (m.map w).sum

theorem mass_cons (w : A → ℕ) (a : A) (m : Multiset A) :
    mass w (a ::ₘ m) = w a + mass w m := by simp [mass]

theorem mass_map (w : B → ℕ) (f : A → B) (m : Multiset A) :
    mass w (m.map f) = mass (w ∘ f) m := by simp [mass, Multiset.map_map]

theorem mass_pos (w : A → ℕ) (hw : ∀ a, 0 < w a) {m : Multiset A} (h : m ≠ 0) :
    0 < mass w m := by
  induction m using Multiset.induction_on with
  | empty => exact (h rfl).elim
  | cons a m _ => rw [mass_cons]; exact Nat.add_pos_left (hw a) _

theorem child_lt_mass (w : A → ℕ) (hw : ∀ a, 0 < w a) {m : Multiset A}
    (hm : 2 ≤ m.card) {a : A} (ha : a ∈ m) : w a < mass w m := by
  classical
  have h : a ::ₘ m.erase a = m := Multiset.cons_erase ha
  have ht : m.erase a ≠ 0 := by
    intro he
    rw [← h, he] at hm
    simp at hm
  rw [← h, mass_cons]
  exact Nat.lt_add_of_pos_right (mass_pos w hw ht)

def geo [Fintype A] (w : A → ℕ) (x : ℝ) := ∏ a : A, (1 - x ^ w a)⁻¹

def weightSum [Fintype A] (w : A → ℕ) (x : ℝ) := ∑ a : A, x ^ w a

-- A multiset over a finite alphabet is specified by its multiplicities.
theorem hasSum_finite_geometric [Fintype A] (v : A → ℝ)
    (h₀ : ∀ a, 0 ≤ v a) (h₁ : ∀ a, v a < 1) :
    HasSum (fun f : A → ℕ => ∏ a, v a ^ f a) (∏ a, (1 - v a)⁻¹) := by
  classical
  let s (n : ℕ) : Finset (A → ℕ) := Fintype.piFinset (fun _ => Finset.range n)
  let F (p : A → ℕ) := ∏ a, v a ^ p a
  let C := ∏ a, (1 - v a)⁻¹
  have hF (p : A → ℕ) : 0 ≤ F p := Finset.prod_nonneg (fun a _ => pow_nonneg (h₀ a) _)
  have hs (n : ℕ) : ∑ p ∈ s n, F p = ∏ a, ∑ j ∈ Finset.range n, v a ^ j :=
    (Finset.prod_univ_sum (fun _ : A => Finset.range n) (fun a j => v a ^ j)).symm
  have hpart (a : A) (n : ℕ) : ∑ j ∈ Finset.range n, v a ^ j ≤ (1 - v a)⁻¹ := by
    let h := hasSum_geometric_of_lt_one (h₀ a) (h₁ a)
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum _ (fun _ _ => pow_nonneg (h₀ a) _)
  have hsB (n : ℕ) : ∑ p ∈ s n, F p ≤ C := by
    rw [hs]
    exact Finset.prod_le_prod (fun a _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (h₀ a) _))
      (fun a _ => hpart a n)
  have hcofin : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro t
    apply eventually_atTop.2
    refine ⟨t.sup (fun p => Finset.univ.sup p) + 1, fun n hn => ?_⟩
    intro p hp
    apply Fintype.mem_piFinset.mpr
    intro a
    apply Finset.mem_range.mpr
    have h₁ := Finset.le_sup (f := p) (Finset.mem_univ a)
    have h₂ := Finset.le_sup (f := fun p => Finset.univ.sup p) hp
    omega
  have hsum : Summable F := by
    apply summable_of_sum_le hF
    intro t
    obtain ⟨n, hn⟩ := (tendsto_atTop.1 hcofin t).exists
    exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun p _ _ => hF p)).trans (hsB n)
  have hlim : Tendsto (fun n : ℕ => ∑ p ∈ s n, F p) atTop (𝓝 C) := by
    simp_rw [hs]
    exact tendsto_finsetProd _ (fun a _ => (hasSum_geometric_of_lt_one (h₀ a) (h₁ a)).tendsto_sum_nat)
  change HasSum F C
  rw [← tendsto_nhds_unique (hsum.hasSum.comp hcofin) hlim]
  exact hsum.hasSum

theorem hasSum_multiset [Fintype A] (w : A → ℕ) (hw : ∀ a, 0 < w a)
    {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) :
    HasSum (fun m : Multiset A => x ^ mass w m) (geo w x) := by
  classical
  let e := Multiset.toFinsupp.toEquiv.trans (Finsupp.equivFunOnFinite (α := A) (M := ℕ))
  have hm (m : Multiset A) : ∏ a, (x ^ w a) ^ e m a = x ^ mass w m := by
    have hf (a : A) : e m a = m.count a := rfl
    simp only [hf, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    unfold mass
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine ((Finset.sum_subset (f := fun a => w a * m.count a) (Finset.subset_univ m.toFinset)
      fun a _ ha => by
        rw [Multiset.count_eq_zero_of_notMem (fun h => ha (Multiset.mem_toFinset.mpr h)), mul_zero]).symm).trans ?_
    exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  have h := e.hasSum_iff.mpr <| hasSum_finite_geometric (fun a => x ^ w a)
    (fun _ => pow_nonneg h₀ _) (fun a => pow_lt_one₀ h₀ h₁ (hw a).ne')
  change HasSum (fun m => ∏ a, (x ^ w a) ^ e m a) (geo w x) at h
  simpa only [hm] using h

theorem multiset_nonempty_sum [Fintype A] (w : A → ℕ) (hw : ∀ a, 0 < w a)
    {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) :
    HasSum (fun m : {m : Multiset A // m ≠ 0} => x ^ mass w m.val) (geo w x - 1) := by
  have hg := hasSum_multiset w hw h₀ h₁
  have hs := hg.summable.subtype (fun m : Multiset A => m ≠ 0)
  have he := hg.summable.sum_add_tsum_compl (s := ({0} : Finset (Multiset A)))
  rw [Finset.sum_singleton, show x ^ mass w (0 : Multiset A) = 1 by simp [mass], hg.tsum_eq] at he
  have hp : (↑({0} : Finset (Multiset A)) : Set (Multiset A))ᶜ = {m | m ≠ 0} := by
    ext m; simp
  have ht := (Equiv.setCongr hp).tsum_eq (fun m => x ^ mass w (m : Multiset A))
  change (∑' m : ↥((↑({0} : Finset (Multiset A)) : Set (Multiset A))ᶜ), x ^ mass w m.val) =
    ∑' m : {m : Multiset A // m ≠ 0}, x ^ mass w m.val at ht
  rw [ht] at he
  have ht' : (∑' m : {m : Multiset A // m ≠ 0}, x ^ mass w m.val) = geo w x - 1 := by
    linarith only [he]
  exact ht' ▸ hs.hasSum

theorem multiset_large_sum [Fintype A] (w : A → ℕ) (hw : ∀ a, 0 < w a)
    {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) :
    HasSum (fun m : {m : Multiset A // 2 ≤ m.card} => x ^ mass w m.val)
      (geo w x - 1 - weightSum w x) := by
  let single : A → Multiset A := fun a => {a}
  have hi : Injective single := fun a b he => Multiset.singleton_inj.mp he
  let small : Finset (Multiset A) := insert 0 (Finset.univ.image single)
  have hsmall : ∀ m : Multiset A, m ∈ small ↔ ¬ 2 ≤ m.card := by
    intro m
    simp only [small, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, single]
    constructor
    · rintro (rfl | ⟨a,rfl⟩) <;> simp
    · intro h
      have : m.card = 0 ∨ m.card = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Multiset.card_eq_zero.mp h)
      · exact Or.inr (by obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp h; exact ⟨a,rfl⟩)
  have hz : (0 : Multiset A) ∉ Finset.univ.image single := by
    simp [single]
  have hfs : ∑ m ∈ small, x ^ mass w m = 1 + weightSum w x := by
    change ∑ m ∈ insert (0 : Multiset A) (Finset.univ.image single), x ^ mass w m = _
    rw [Finset.sum_insert hz, Finset.sum_image hi.injOn]
    simp [single, mass, weightSum]
  have hg := hasSum_multiset w hw h₀ h₁
  have hs := hg.summable.subtype (fun m : Multiset A => 2 ≤ m.card)
  have he := hg.summable.sum_add_tsum_compl (s := small)
  have ht : (∑' (m : {m : Multiset A // 2 ≤ m.card}), x ^ mass w m.val) =
      ∑' (m : ↥((↑small : Set (Multiset A))ᶜ)), x ^ mass w m.val := by
    have hp : {m : Multiset A | 2 ≤ m.card} = (↑small : Set (Multiset A))ᶜ := by
      ext m
      change 2 ≤ m.card ↔ m ∉ small
      rw [hsmall, not_not]
    exact (Equiv.setCongr hp).tsum_eq (fun m : ↥((↑small : Set (Multiset A))ᶜ) => x ^ mass w m.val)
  rw [hfs, ← ht, hg.tsum_eq] at he
  have ht' : (∑' m : {m : Multiset A // 2 ≤ m.card}, x ^ mass w m.val) =
      geo w x - 1 - weightSum w x := by
    linarith only [he]
  exact ht' ▸ hs.hasSum

theorem one_sub_sum_le_prod (s : Finset A) (f : A → ℝ)
    (h₀ : ∀ a ∈ s, 0 ≤ f a) (h₁ : ∀ a ∈ s, f a ≤ 1) :
    1 - ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 - f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hn : ∀ b ∈ s, 0 ≤ f b := fun b hb => h₀ b (Finset.mem_insert_of_mem hb)
    have h := ih hn (fun b hb => h₁ b (Finset.mem_insert_of_mem hb))
    have h2 := h₁ a (Finset.mem_insert_self _ _)
    have h3 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h2)
    have h4 : 0 ≤ f a * ∑ b ∈ s, f b := mul_nonneg (h₀ _ (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg hn)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith only [h3, h4]

end Multisets

-- The root decomposition needed for the counting argument.
structure TreeSpec (A : Type) where
  w : A → ℕ
  pos : ∀ a, 0 < w a
  leaf : A
  leaf_w : w leaf = 1
  pack : {m : Multiset A // 2 ≤ m.card} → A
  pack_inj : Injective pack
  pack_w : ∀ m, w (pack m) = mass w m.val
  decomp : ∀ a, a = leaf ∨ ∃ m, pack m = a

namespace TreeSpec

variable {A : Type} (H : TreeSpec A)

def P (s : Finset A) (x : ℝ) := ∏ a ∈ s, (1 - x ^ H.w a)⁻¹

def W (s : Finset A) (x : ℝ) := ∑ a ∈ s, x ^ H.w a

theorem geo_eq (s : Finset A) (x : ℝ) : geo (H.w ∘ (Subtype.val : s → A)) x = H.P s x := by
  exact Finset.prod_coe_sort s (fun a => (1 - x ^ H.w a)⁻¹)

theorem weightSum_eq (s : Finset A) (x : ℝ) :
    weightSum (H.w ∘ (Subtype.val : s → A)) x = H.W s x := by
  exact Finset.sum_coe_sort s (fun a => x ^ H.w a)

def node (a : A) (h : a ≠ H.leaf) : {m : Multiset A // 2 ≤ m.card} :=
  ((H.decomp a).resolve_left h).choose

theorem pack_node (a : A) (h : a ≠ H.leaf) : H.pack (H.node a h) = a :=
  ((H.decomp a).resolve_left h).choose_spec

def childSet (s : Finset A) : Finset A :=
  (s.erase H.leaf).attach.biUnion fun a =>
    (H.node a.val (Finset.mem_erase.mp a.property).1).val.toFinset

theorem mem_childSet (s : Finset A) (a : A) :
    a ∈ H.childSet s ↔ ∃ (b : A) (hb : b ∈ s.erase H.leaf),
      a ∈ (H.node b (Finset.mem_erase.mp hb).1).val := by
  unfold childSet
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Multiset.mem_toFinset,
    Subtype.exists]

theorem childSet_lt (s : Finset A) {n : ℕ} (hs : ∀ a ∈ s, H.w a ≤ n)
    {a : A} (ha : a ∈ H.childSet s) : H.w a < n := by
  obtain ⟨b, hb, hc⟩ := (H.mem_childSet s a).mp ha
  let m := H.node b (Finset.mem_erase.mp hb).1
  have h := child_lt_mass H.w H.pos m.property hc
  rw [← H.pack_w m, H.pack_node] at h
  exact h.trans_le (hs b (Finset.mem_erase.mp hb).2)

theorem childSet_subset (s : Finset A) (X : Set A)
    (closed : ∀ m, H.pack m ∈ X → ∀ a ∈ m.val, a ∈ X)
    (hs : ∀ a ∈ s, a ∈ X) {a : A} (ha : a ∈ H.childSet s) : a ∈ X := by
  obtain ⟨b,hb,hc⟩ := (H.mem_childSet s a).mp ha
  apply closed (H.node b (Finset.mem_erase.mp hb).1) _ a hc
  rw [H.pack_node]
  exact hs b (Finset.mem_erase.mp hb).2

def liftMultiset (t : Finset A) (m : Multiset A) (h : ∀ a ∈ m, a ∈ t) : Multiset t :=
  m.pmap (fun a ha => ⟨a,ha⟩) h

theorem lift_map (t : Finset A) (m : Multiset A) (h : ∀ a ∈ m, a ∈ t) :
    (liftMultiset t m h).map Subtype.val = m := by
  simp only [liftMultiset, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']

theorem lift_card (t : Finset A) (m : Multiset A) (h : ∀ a ∈ m, a ∈ t) :
    (liftMultiset t m h).card = m.card := Multiset.card_pmap ..

theorem root_estimate (s : Finset A) (φ : ℕ → ℝ) (hφ : ∀ i, 0 ≤ φ i)
    (c : ℝ) (hc : HasSum (fun m : {m : Multiset (H.childSet s) // 2 ≤ m.card} =>
      φ (mass (H.w ∘ Subtype.val) m.val)) c) :
    (∑ a ∈ s, φ (H.w a)) ≤ φ 1 + c := by
  classical
  let t := H.childSet s
  let f (a : s.erase H.leaf) : {m : Multiset t // 2 ≤ m.card} := by
    let m := H.node a.val (Finset.mem_erase.mp a.property).1
    have h (b : A) (hb : b ∈ m.val) : b ∈ t := (H.mem_childSet s b).mpr ⟨_, a.property, hb⟩
    exact ⟨liftMultiset t m.val h, (lift_card t m.val h).symm ▸ m.property⟩
  have hf (a : s.erase H.leaf) : H.pack ⟨(f a).val.map Subtype.val,
      by simpa only [Multiset.card_map] using (f a).property⟩ = a.val := by
    have h : (f a).val.map Subtype.val = (H.node a.val (Finset.mem_erase.mp a.property).1).val :=
      lift_map ..
    exact congrArg H.pack (Subtype.ext h) |>.trans (H.pack_node _ _)
  have hfi : Injective f := by
    intro a b h
    apply Subtype.ext
    rw [← hf a, ← hf b, h]
  have hfw (a : s.erase H.leaf) : H.w a.val = mass (H.w ∘ Subtype.val) (f a).val := by
    conv_lhs => rw [← hf a]
    rw [H.pack_w, mass_map]
  calc
    ∑ a ∈ s, φ (H.w a) ≤ φ 1 + ∑ a ∈ s.erase H.leaf, φ (H.w a) := by
      by_cases h : H.leaf ∈ s
      · rw [← Finset.insert_erase h, Finset.sum_insert (Finset.notMem_erase _ _), H.leaf_w]
        simp
      · rw [Finset.erase_eq_of_notMem h]
        exact le_add_of_nonneg_left (hφ 1)
    _ = φ 1 + ∑ a : s.erase H.leaf, φ (mass (H.w ∘ Subtype.val) (f a).val) := by
      rw [← Finset.sum_coe_sort (s.erase H.leaf) (fun a => φ (H.w a))]
      simp only [← hfw]
    _ ≤ φ 1 + c := by
      gcongr
      rw [← Finset.sum_image (s := Finset.univ) (f := fun m => φ (mass (H.w ∘ Subtype.val) m.val)) hfi.injOn, ← hc.tsum_eq]
      exact hc.summable.sum_le_tsum _ (fun a _ => hφ _)

theorem root_bound_pow (s : Finset A) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) :
    H.W s x ≤ x + (H.P (H.childSet s) x - 1 - H.W (H.childSet s) x) := by
  have hg := multiset_large_sum (H.w ∘ (Subtype.val : H.childSet s → A))
    (fun a => H.pos a.val) h₀ h₁
  rw [H.geo_eq, H.weightSum_eq] at hg
  simpa only [W, pow_one] using H.root_estimate s (fun n => x ^ n) (pow_nonneg h₀) _ hg

theorem root_bound_diff (s : Finset A) {x y : ℝ} (h₀ : 0 ≤ x) (hxy : x ≤ y) (h₁ : y < 1) :
    H.W s y - H.W s x ≤ y - x +
      (H.P (H.childSet s) y - H.P (H.childSet s) x -
        (H.W (H.childSet s) y - H.W (H.childSet s) x)) := by
  let t := H.childSet s
  let wt := H.w ∘ (Subtype.val : t → A)
  have hg₁ := multiset_large_sum wt (fun a => H.pos a.val) (h₀.trans hxy) h₁
  have hg₂ := multiset_large_sum wt (fun a => H.pos a.val) h₀ (hxy.trans_lt h₁)
  have hg := hg₁.sub hg₂
  have h := H.root_estimate s (fun n => y ^ n - x ^ n)
    (fun n => sub_nonneg.mpr (pow_le_pow_left₀ h₀ hxy n)) _ hg
  simp only [pow_one, wt, H.geo_eq, H.weightSum_eq] at h
  unfold W at *
  rw [Finset.sum_sub_distrib] at h
  linarith only [h]

theorem P_le_inv (s : Finset A) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (h : H.W s x < 1) : H.P s x ≤ (1 - H.W s x)⁻¹ := by
  unfold P
  rw [Finset.prod_inv_distrib]
  apply inv_anti₀ (sub_pos.mpr h)
  exact one_sub_sum_le_prod s (fun a => x ^ H.w a) (fun _ _ => pow_nonneg hx _)
    (fun a _ => (pow_lt_one₀ hx hx' (H.pos a).ne').le)

theorem summable_small : Summable (fun a => (1/8 : ℝ) ^ H.w a) := by
  apply summable_of_sum_le (c := (1/4 : ℝ)) (fun a => by positivity)
  suffices ∀ n (s : Finset A), (∀ a ∈ s, H.w a ≤ n) → H.W s (1/8) ≤ 1/4 from
    fun s => this (s.sup H.w) s (fun _ ha => Finset.le_sup ha)
  intro n
  induction n with
  | zero =>
    intro s hs
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
      have := hs a ha
      have := H.pos a
      omega
    norm_num [W, he]
  | succ n ih =>
    intro s hs
    let t := H.childSet s
    have hw : H.W t (1/8) ≤ 1/4 := ih t (fun a ha => Nat.le_of_lt_succ (H.childSet_lt s hs ha))
    have hn : 0 ≤ H.W t (1/8) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hp := H.P_le_inv t (x := 1/8) (by norm_num) (by norm_num) (by linarith)
    have hr := H.root_bound_pow s (x := 1/8) (by norm_num) (by norm_num)
    have h₄ : (1 - H.W t (1/8))⁻¹ ≤ 1 + (4/3) * H.W t (1/8) := by
      rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - H.W t (1/8))]
      nlinarith only [mul_nonneg hn (show 0 ≤ 1/4 - H.W t (1/8) by linarith)]
    linarith only [hw, hp, hr, h₄]

theorem exists_weight (n : ℕ) (hn : 0 < n) : ∃ a, H.w a = n := by
  by_cases h : n = 1
  · exact ⟨H.leaf, H.leaf_w.trans h.symm⟩
  · let m := Multiset.replicate n H.leaf
    have hm : 2 ≤ m.card := by simp [m]; omega
    exact ⟨H.pack ⟨m,hm⟩, by simp [H.pack_w, mass, m, H.leaf_w]⟩

end TreeSpec

section InfiniteSums
variable {U V : Type} {f : U → ℝ} {g : V → ℝ} {a b : ℝ}

theorem hasSum_product (hf : HasSum f a) (hg : HasSum g b)
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ j, 0 ≤ g j) :
    HasSum (fun p : U × V => f p.1 * g p.2) (a*b) := by
  apply hf.mul hg
  apply (summable_prod_of_nonneg fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2)).mpr
  change (∀ i, Summable (fun j : V => f i * g j)) ∧
    Summable (fun i => ∑' j : V, f i * g j)
  refine ⟨fun i => hg.summable.mul_left (f i), ?_⟩
  have hh (i : U) := (hg.mul_left (f i)).tsum_eq
  simp_rw [hh]
  exact hf.summable.mul_right b

end InfiniteSums

namespace TreeSpec
variable {A : Type} (H : TreeSpec A)

theorem separate_cons {a b : A} {s t : Multiset A} (p : A → Prop)
    (ha : p a) (ht : ∀ c ∈ t, ¬ p c) (h : a ::ₘ s = b ::ₘ t) : a = b ∧ s = t := by
  have hmem : a ∈ b ::ₘ t := h ▸ Multiset.mem_cons_self a s
  have h' := (Multiset.mem_cons.mp hmem).resolve_right (fun ha' => ht a ha' ha)
  subst b
  exact ⟨rfl, (Multiset.cons_inj_right a).mp h⟩

-- The root gains one child heavier than every allowed member of the finite alphabet.
theorem P_le_two (s : Finset A) {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hs : Summable (fun a => x ^ H.w a)) : H.P s x ≤ 2 := by
  classical
  let N := s.sup H.w
  let B := {a : A // N < H.w a}
  let wₛ := H.w ∘ (Subtype.val : s → A)
  let M := {m : Multiset s // m ≠ 0}
  let F (p : M × B) : {m : Multiset A // 2 ≤ m.card} :=
    ⟨p.2.val ::ₘ p.1.val.map Subtype.val, by
      have h : 0 < p.1.val.card := Multiset.card_pos.mpr p.1.property
      simpa using Nat.succ_le_succ h⟩
  let I (p : M × B) : B :=
    ⟨H.pack (F p), by
      rw [H.pack_w]
      change N < mass H.w (p.2.val ::ₘ p.1.val.map Subtype.val)
      rw [mass_cons]
      exact p.2.property.trans_le (Nat.le_add_right _ _)⟩
  have hI : Injective I := by
    intro p q hp
    have he := congrArg Subtype.val (H.pack_inj (congrArg Subtype.val hp))
    change p.2.val ::ₘ p.1.val.map Subtype.val = q.2.val ::ₘ q.1.val.map Subtype.val at he
    have hs' := separate_cons (fun a => N < H.w a) p.2.property (fun c hc => by
      obtain ⟨d,_,rfl⟩ := Multiset.mem_map.mp hc
      exact not_lt_of_ge (Finset.le_sup d.property)) he
    exact Prod.ext
      (Subtype.ext (Multiset.map_injective Subtype.val_injective hs'.2))
      (Subtype.ext hs'.1)
  have hm := multiset_nonempty_sum wₛ (fun a => H.pos a.val) hx.le hx'
  rw [show geo wₛ x = H.P s x from H.geo_eq s x] at hm
  let g (a : B) := x ^ H.w a.val
  have hg : Summable g := hs.subtype (fun a => N < H.w a)
  have hp := hasSum_product hm hg.hasSum (fun _ => pow_nonneg hx.le _)
    (fun _ => pow_nonneg hx.le _)
  have hterm (p : M × B) : x ^ mass wₛ p.1.val * g p.2 = g (I p) := by
    unfold g I
    rw [H.pack_w]
    change _ = x ^ mass H.w (p.2.val ::ₘ p.1.val.map Subtype.val)
    rw [mass_cons, mass_map, pow_add, mul_comm]
  have hle := Summable.tsum_le_tsum_of_inj I hI (fun _ _ => pow_nonneg hx.le _)
    (fun p => (hterm p).le) hp.summable hg
  rw [hp.tsum_eq] at hle
  obtain ⟨a,ha⟩ := H.exists_weight (N+1) (by omega)
  let a' : B := ⟨a, by rw [ha]; omega⟩
  have hpos : 0 < ∑' a : B, g a := by
    have h := hg.sum_le_tsum ({a'} : Finset B) (fun _ _ => pow_nonneg hx.le _)
    rw [Finset.sum_singleton] at h
    exact (pow_pos hx _).trans_le h
  have := (mul_le_mul_iff_of_pos_right hpos).mp (hle.trans_eq (one_mul _).symm)
  linarith

def conv : Set ℝ := {x | 0 < x ∧ x < 1 ∧ Summable (fun a => x ^ H.w a)}

def radius : ℝ := sSup H.conv

theorem conv_nonempty : H.conv.Nonempty := ⟨1/8, by
  exact ⟨by norm_num, by norm_num, H.summable_small⟩⟩

theorem conv_bdd : BddAbove H.conv := ⟨1, fun _ hx => hx.2.1.le⟩

theorem radius_pos : 0 < H.radius := by
  obtain ⟨x,hx⟩ := H.conv_nonempty
  exact hx.1.trans_le (le_csSup H.conv_bdd hx)

theorem radius_le_half : H.radius ≤ 1/2 := by
  apply csSup_le H.conv_nonempty
  intro x hx
  have h := H.P_le_two {H.leaf} hx.1 hx.2.1 hx.2.2
  simp only [P, Finset.prod_singleton, H.leaf_w, pow_one, ← one_div] at h
  have hh := (div_le_iff₀ (sub_pos.mpr hx.2.1)).mp h
  linarith

theorem P_radius_le_two (s : Finset A) : H.P s H.radius ≤ 2 := by
  have hu : H.radius ∈ closure H.conv := csSup_mem_closure H.conv_nonempty H.conv_bdd
  have h₀ : 0 ≤ H.radius := H.radius_pos.le
  have h₁ : H.radius < 1 := H.radius_le_half.trans_lt (by norm_num)
  have hc : ContinuousAt (fun x => H.P s x) H.radius := by
    unfold ContinuousAt P
    refine tendsto_finsetProd s (fun a _ => ?_)
    have h : 1 - H.radius ^ H.w a ≠ 0 := sub_ne_zero.mpr
      (pow_lt_one₀ h₀ h₁ (H.pos a).ne').ne'
    exact ((continuousAt_const.sub (continuousAt_id.pow (H.w a))).inv₀ h).tendsto
  exact ContinuousWithinAt.closure_le hu hc.continuousWithinAt continuousWithinAt_const
    (fun y hy => H.P_le_two s hy.1 hy.2.1 hy.2.2)

theorem W_radius_le_one (s : Finset A) : H.W s H.radius ≤ 1 := by
  let w := H.w ∘ (Subtype.val : s → A)
  have h := multiset_large_sum w (fun a => H.pos a.val) H.radius_pos.le
    (H.radius_le_half.trans_lt (by norm_num))
  have hh := h.tsum_eq ▸ tsum_nonneg
    (fun (m : {m : Multiset s // 2 ≤ m.card}) => pow_nonneg H.radius_pos.le (mass w m.val))
  rw [show geo w H.radius = H.P s H.radius from H.geo_eq ..,
    show weightSum w H.radius = H.W s H.radius from H.weightSum_eq ..] at hh
  linarith only [hh, H.P_radius_le_two s]

end TreeSpec

namespace TreeSpec
variable {A : Type} (H : TreeSpec A)

theorem P_radius_strict (s : Finset A) (k : A) (hk : k ∉ s) :
    H.P s H.radius ≤ 2 * (1 - H.radius ^ H.w k) := by
  have hp := H.P_radius_le_two (insert k s)
  have hpos : 0 < 1 - H.radius ^ H.w k := sub_pos.mpr
    (pow_lt_one₀ H.radius_pos.le (H.radius_le_half.trans_lt (by norm_num)) (H.pos k).ne')
  simp only [P, Finset.prod_insert hk] at hp
  change (1 - H.radius ^ H.w k)⁻¹ * H.P s H.radius ≤ 2 at hp
  rw [← one_div, div_mul_eq_mul_div] at hp
  exact (div_le_iff₀ hpos).mp (by simpa only [one_mul] using hp)

theorem pow_diff_le {r y : ℝ} (hr : 0 ≤ r) (hry : r ≤ y) (hy : y ≤ 3/4) (n : ℕ) :
    y^n - r^n ≤ 4*(y-r) := by
  have hn : 0 ≤ y-r := sub_nonneg.mpr hry
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [pow_succ', pow_succ']
    calc
      y * y^n - r * r^n = y * (y^n - r^n) + (y-r)*r^n := by ring
      _ ≤ y * (4*(y-r)) + (y-r)*1 := add_le_add
        (mul_le_mul_of_nonneg_left ih (hr.trans hry))
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hr (by linarith)) hn)
      _ ≤ 4*(y-r) := by nlinarith [mul_nonneg hn (show 0 ≤ 3/4-y by linarith)]

-- Control the change in the multiset product by the change in the tree sum.
-- The excluded shape makes the multiplier strictly smaller than two.
theorem perturb (s : Finset A) (k : A) (hk : k ∉ s) {y : ℝ}
    (hy₀ : H.radius ≤ y) (hy₁ : y ≤ 3/4)
    (hε : y - H.radius ≤ (H.radius ^ H.w k)^2 / 100)
    (hD : H.W s y - H.W s H.radius ≤ H.radius ^ H.w k / 4) :
    H.P s y - H.P s H.radius ≤
      (2 - H.radius ^ H.w k) * (H.W s y - H.W s H.radius + 8 * (y-H.radius)) := by
  let r := H.radius
  let b := r ^ H.w k
  let ε := y-r
  let D := H.W s y - H.W s r
  let z (a : A) := (y ^ H.w a - r ^ H.w a) / (1 - r ^ H.w a)
  let U := ∑ a ∈ s, z a
  have hr₀ : 0 < r := H.radius_pos
  have hr₁ : r ≤ 1/2 := H.radius_le_half
  have hrpow (a : A) : r ^ H.w a ≤ 1/2 := by
    exact (pow_le_of_le_one (a := r) hr₀.le (by linarith) (H.pos a).ne').trans hr₁
  have hb₀ : 0 < b := pow_pos hr₀ _
  have hb₁ : b ≤ 1/2 := hrpow k
  have hε₀ : 0 ≤ ε := sub_nonneg.mpr hy₀
  have hden (a : A) : 0 < 1 - r ^ H.w a := by linarith [hrpow a]
  have hnum (a : A) : 0 ≤ y ^ H.w a - r ^ H.w a :=
    sub_nonneg.mpr (pow_le_pow_left₀ hr₀.le hy₀ _)
  have hz₀ (a : A) : 0 ≤ z a := div_nonneg (hnum a) (hden a).le
  have hz₁ (a : A) : z a < 1 := by
    apply (div_lt_iff₀ (hden a)).2
    have := pow_lt_one₀ (hr₀.le.trans hy₀) (by linarith : y < 1) (H.pos a).ne'
    linarith
  have hz (a : A) : z a ≤ y ^ H.w a - r ^ H.w a + (8*ε) * r ^ H.w a := by
    apply (div_le_iff₀ (hden a)).2
    have aux : y ^ H.w a - r ^ H.w a ≤ (8*ε)*(1-r ^ H.w a) := by
      apply (pow_diff_le hr₀.le hy₀ hy₁ _).trans
      nlinarith only [mul_nonneg hε₀ (sub_nonneg.mpr (hrpow a))]
    nlinarith only [mul_le_mul_of_nonneg_right aux (pow_nonneg hr₀.le (H.w a))]
  have hU₀ : 0 ≤ U := Finset.sum_nonneg (fun a _ => hz₀ a)
  have hU : U ≤ D + 8*ε := by
    calc
      U ≤ ∑ a ∈ s, (y ^ H.w a - r ^ H.w a + (8*ε)*r ^ H.w a) :=
        Finset.sum_le_sum (fun a _ => hz a)
      _ = D + (8*ε)*H.W s r := by
        simp only [D, W, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ D + 8*ε := by
        have h := mul_le_mul_of_nonneg_left (H.W_radius_le_one s) (show 0 ≤ 8*ε by positivity)
        linarith only [h]
  have hu₁ : U ≤ b/2 := by
    have hε' : ε ≤ b^2/100 := hε
    have hd : D ≤ b/4 := hD
    nlinarith only [hU, hd, hε', mul_nonneg hb₀.le (show 0 ≤ 1 - b by linarith)]
  have hu₂ : 0 < 1-U := by linarith
  have hratio : H.P s y = H.P s r * (∏ a ∈ s, (1-z a))⁻¹ := by
    unfold P
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    have hyden : 1 - y ^ H.w a ≠ 0 := sub_ne_zero.mpr
      (pow_lt_one₀ (hr₀.le.trans hy₀) (by linarith : y < 1) (H.pos a).ne').ne'
    have he : 1-y^H.w a = (1-r^H.w a)*(1-z a) := by
      dsimp [z]
      field_simp [(hden a).ne']
      ring
    rw [he]
    simp only [mul_inv_rev, mul_comm]
  have hprod := one_sub_sum_le_prod s z (fun a _ => hz₀ a) (fun a _ => (hz₁ a).le)
  have hP₀ : 0 ≤ H.P s r := Finset.prod_nonneg (fun a _ => inv_nonneg.mpr (hden a).le)
  have hP := mul_le_mul_of_nonneg_left (inv_anti₀ hu₂ hprod) hP₀
  rw [← hratio] at hP
  have hb : H.P s r ≤ 2*(1-b) := H.P_radius_strict s k hk
  have hf : H.P s r / (1-U) ≤ 2-b := by
    apply (div_le_iff₀ hu₂).2
    have h := mul_le_mul_of_nonneg_left (show 1-b/2 ≤ 1-U by linarith)
      (show 0 ≤ 2-b by linarith)
    nlinarith only [hb, h, sq_nonneg b]
  have hre : H.P s r * (1-U)⁻¹ = H.P s r + (H.P s r / (1-U))*U := by
    field_simp [hu₂.ne']
    ring
  rw [hre] at hP
  calc
    H.P s y - H.P s r ≤ (2-b) * U := by
      linarith only [hP, mul_le_mul_of_nonneg_right hf hU₀]
    _ ≤ (2-b)*(D+8*ε) := mul_le_mul_of_nonneg_left hU (by linarith)

-- The singleton term then subtracts one from the multiplier in the root bound.
theorem avoids_summable (X : Set A) (k : A) (hk : k ∉ X)
    (closed : ∀ m, H.pack m ∈ X → ∀ a ∈ m.val, a ∈ X) :
    ∃ y, H.radius < y ∧ y < 1 ∧ Summable (fun a : X => y ^ H.w a.val) := by
  let r := H.radius
  let b := r ^ H.w k
  let y := r + b^2/100
  have hr₀ : 0 < r := H.radius_pos
  have hr₁ : r ≤ 1/2 := H.radius_le_half
  have hb₀ : 0 < b := pow_pos hr₀ _
  have hb₁ : b ≤ 1/2 :=
    (pow_le_of_le_one (a := r) hr₀.le (by linarith) (H.pos k).ne').trans hr₁
  have hε : y-r = b^2/100 := by dsimp [y]; ring
  have hyy : r < y := by nlinarith only [hε, sq_pos_of_pos hb₀]
  have hy₁ : y ≤ 3/4 := by
    nlinarith only [hr₁, hε, mul_nonneg hb₀.le (show 0 ≤ 1/2 - b by linarith), hb₁]
  refine ⟨y, hyy, by linarith, ?_⟩
  have hbound : ∀ n (s : Finset A), (∀ a ∈ s, H.w a ≤ n) →
      (∀ a ∈ s, a ∈ X) → H.W s y - H.W s r ≤ b/4 := by
    intro n
    induction n with
    | zero =>
      intro s hs _
      have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
        have := hs a ha
        have := H.pos a
        omega
      simp [W, he]
      positivity
    | succ n ih =>
      intro s hs hsX
      let t := H.childSet s
      have htX : ∀ a ∈ t, a ∈ X := fun _ => H.childSet_subset s X closed hsX
      have ht : H.W t y - H.W t r ≤ b/4 := ih t
        (fun a ha => Nat.le_of_lt_succ (H.childSet_lt s hs ha)) htX
      have hp := H.perturb t k (fun h => hk (htX k h)) hyy.le hy₁ hε.le ht
      have hd := H.root_bound_diff s hr₀.le hyy.le (hy₁.trans_lt (by norm_num))
      change H.W s y - H.W s r ≤ y-r + (H.P t y - H.P t r - (H.W t y - H.W t r)) at hd
      have hp' : H.P t y - H.P t r ≤ (2-b)*(H.W t y - H.W t r + 8*(y-r)) := hp
      have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-b by linarith)
      have h2 := mul_nonneg hb₀.le (show 0 ≤ y-r by linarith)
      nlinarith only [hd, hp', h1, h2, hε, sq_nonneg b]
  apply summable_of_sum_le (c := 1+b/4) (fun a => pow_nonneg (hr₀.le.trans hyy.le) _)
  intro s
  let t := s.image (Subtype.val : X → A)
  have hx : ∀ a ∈ t, a ∈ X := by
    intro a ha
    obtain ⟨⟨c,hc⟩,_,rfl⟩ := Finset.mem_image.mp ha
    exact hc
  have h := hbound (t.sup H.w) t (fun _ ha => Finset.le_sup ha) hx
  have hb := H.W_radius_le_one t
  have he : H.W t y = ∑ a ∈ s, y ^ H.w a.val := Finset.sum_image Subtype.val_injective.injOn
  linarith only [h, hb, he]

end TreeSpec

namespace TreeSpec
variable {A : Type} (H : TreeSpec A)

def grade (n : ℕ) : Set A := {a | H.w a = n}
def count (n : ℕ) : ℕ := (H.grade n).ncard
def avoidCount (X : Set A) (n : ℕ) : ℕ := (H.grade n ∩ X).ncard

theorem grade_finite (n : ℕ) : (H.grade n).Finite := by
  classical
  by_contra ha
  let q : ℝ := (1/8)^n
  have hq : 0 < q := by dsimp [q]; positivity
  let C := ∑' a : A, (1/8 : ℝ)^H.w a
  obtain ⟨j,hj⟩ := exists_nat_gt (C/q)
  obtain ⟨s,hs,hsj⟩ := Set.Infinite.exists_subset_card_eq ha j
  have hb := H.summable_small.sum_le_tsum s (fun a _ => by positivity)
  have hsum : ∑ a ∈ s, (1/8 : ℝ)^H.w a = j*q := by
    calc
      ∑ a ∈ s, (1/8 : ℝ)^H.w a = ∑ _ ∈ s, q :=
        Finset.sum_congr rfl (fun a ha => by
          have h : H.w a = n := hs ha
          rw [h])
      _ = j*q := by simp [hsj, nsmul_eq_mul]
  have h : (j : ℝ)*q ≤ C := hsum ▸ hb
  exact (not_lt_of_ge h) ((div_lt_iff₀ hq).mp hj)

theorem count_pos {n : ℕ} (hn : 0 < n) : 0 < H.count n :=
  (Set.ncard_pos (H.grade_finite n)).mpr (H.exists_weight n hn)

theorem count_zero : H.count 0 = 0 := by
  have h : H.grade 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun a h => (H.pos a).ne' h)
  simp [count, h]

theorem grade_tsum (G : Set A) (n : ℕ) (hG : G ⊆ H.grade n) (x : ℝ) :
    (∑' a : G, x ^ H.w a.val) = (G.ncard : ℝ) * x^n := by
  classical
  let hF := (H.grade_finite n).subset hG
  have := hF.fintype
  have he (a : G) : H.w a.val = n := hG a.property
  rw [tsum_fintype]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  exact_mod_cast (Nat.card_eq_fintype_card (α := G)).symm

theorem explosive_grade {z : ℝ} (hz : H.radius < z) (hz' : z < 1) :
    ∃ n, 0 < n ∧ 1 < (H.count n : ℝ) * z^n := by
  classical
  by_contra! h
  have h₁ (n : ℕ) : (H.count n : ℝ) * z^n ≤ 1 := by
    rcases n with _ | n
    · simp [H.count_zero]
    · exact h _ (Nat.succ_pos _)
  let x := (H.radius+z)/2
  have hx : H.radius < x := by dsimp [x]; linarith
  have hxz : x < z := by dsimp [x]; linarith
  have hx₀ := H.radius_pos.trans hx
  have hz₀ := hx₀.trans hxz
  have hs : Summable (fun a => x ^ H.w a) := by
    apply (summable_partition (s := H.grade) (fun a => pow_nonneg hx₀.le (H.w a))
      (fun a => ⟨H.w a, rfl, fun _ h => h.symm⟩)).mpr
    refine ⟨fun n => ?_, ?_⟩
    · have := (H.grade_finite n).fintype
      exact (hasSum_fintype _).summable
    · simp_rw [H.grade_tsum _ _ Set.Subset.rfl]
      apply Summable.of_nonneg_of_le (f := fun n : ℕ => (x/z)^n) (fun _ => by positivity)
      · intro n
        change (H.count n : ℝ) * x^n ≤ _
        calc
          (H.count n : ℝ) * x^n = ((H.count n : ℝ)*z^n) * (x/z)^n := by
            rw [div_pow x z n]
            field_simp [pow_ne_zero n hz₀.ne']
          _ ≤ (x/z)^n := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (h₁ n)
              (pow_nonneg (div_nonneg hx₀.le hz₀.le) n)
      · exact summable_geometric_of_lt_one (div_nonneg hx₀.le hz₀.le)
          ((div_lt_one hz₀).mpr hxz)
  have hmem : x ∈ H.conv := ⟨hx₀, hxz.trans hz', hs⟩
  exact hx.not_ge (le_csSup H.conv_bdd hmem)

theorem count_mul_le {i j : ℕ} (hij : i < j) :
    H.count i * H.count j ≤ H.count (i+j) := by
  let M (p : H.grade i × H.grade j) : {m : Multiset A // 2 ≤ m.card} :=
      ⟨p.2.val ::ₘ {p.1.val}, by simp⟩
  let F (p : H.grade i × H.grade j) : H.grade (i+j) := ⟨H.pack (M p), by
    change H.w (H.pack (M p)) = i+j
    rw [H.pack_w]
    have h1 : H.w p.1.val = i := p.1.property
    have h2 : H.w p.2.val = j := p.2.property
    simp [M, mass, h1, h2, add_comm]⟩
  have hI : Injective F := by
    intro p q h
    have he := congrArg Subtype.val (H.pack_inj (congrArg Subtype.val h))
    change p.2.val ::ₘ {p.1.val} = q.2.val ::ₘ {q.1.val} at he
    have split := separate_cons (fun a => i < H.w a) (show i < H.w p.2.val from
      p.2.property.symm ▸ hij) (fun a ha => by
        have eq : a = q.1.val := Multiset.mem_singleton.mp ha
        subst a
        have h1 : H.w q.1.val = i := q.1.property
        rw [h1]
        exact lt_irrefl _) he
    exact Prod.ext (Subtype.ext (Multiset.singleton_inj.mp split.2)) (Subtype.ext split.1)
  have : Finite (H.grade (i+j)) := (H.grade_finite (i+j)).to_subtype
  have hh := Nat.card_le_card_of_injective F hI
  rw [Nat.card_prod] at hh
  exact hh

-- One grade with large weighted count suffices: repeatedly join unequal grades.
theorem lower_count {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) (k : ℕ)
    (hk : 0 < k) (h : 1 < (H.count k : ℝ) * z^k) :
    ∀ n, k < n → z^(2*k) ≤ (H.count n : ℝ) * z^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hbase : n ≤ 2*k
    · have hc : (1 : ℝ) ≤ H.count n := by
        exact_mod_cast (H.count_pos (by omega : 0 < n))
      have hz := pow_le_pow_of_le_one hz₀.le hz₁.le hbase
      exact hz.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (pow_nonneg hz₀.le n))
    · let j := n-k
      have hj : k < j := by dsimp [j]; omega
      have hlt : j < n := by dsimp [j]; omega
      have hn' : k+j = n := by dsimp [j]; omega
      have hh := ih j hlt hj
      calc
        z^(2*k) ≤ (H.count j : ℝ)*z^j := hh
        _ ≤ ((H.count k : ℝ)*z^k) * ((H.count j : ℝ)*z^j) := by
          exact le_mul_of_one_le_left (by positivity) h.le
        _ ≤ (H.count n : ℝ)*z^n := by
          rw [mul_mul_mul_comm, ← pow_add, hn']
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz₀.le n)
          exact_mod_cast hn' ▸ H.count_mul_le hj

theorem avoid_upper {X : Set A} {y : ℝ} (hy : 0 < y)
    (hs : Summable (fun a : X => y ^ H.w a.val)) (n : ℕ) :
    (H.avoidCount X n : ℝ) * y^n ≤ ∑' a : X, y ^ H.w a.val := by
  let G := H.grade n ∩ X
  let e (a : G) : X := ⟨a.val, a.property.2⟩
  have : Fintype G := ((H.grade_finite n).subset (Set.inter_subset_left (s := H.grade n) (t := X))).fintype
  change (G.ncard : ℝ) * y^n ≤ _
  rw [← H.grade_tsum G n Set.inter_subset_left y]
  have he : Injective e := fun _ _ h => Subtype.ext (congrArg (Subtype.val : X → A) h)
  exact Summable.tsum_le_tsum_of_inj e he
    (fun _ _ => pow_nonneg hy.le _) (fun _ => le_rfl) ((hasSum_fintype _).summable) hs

theorem avoid_ratio (X : Set A) (k : A) (hk : k ∉ X)
    (closed : ∀ m, H.pack m ∈ X → ∀ a ∈ m.val, a ∈ X) :
    Tendsto (fun n => (H.avoidCount X n : ℝ) / (H.count n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨y,hy,hy₁,hs⟩ := H.avoids_summable X k hk closed
  let z := (H.radius + y)/2
  have hz : H.radius < z := by dsimp [z]; linarith
  have hzy : z < y := by dsimp [z]; linarith
  have hz₀ := H.radius_pos.trans hz
  have hy₀ := hz₀.trans hzy
  obtain ⟨j,hj,hl⟩ := H.explosive_grade hz (hzy.trans hy₁)
  let C := ∑' a : X, y ^ H.w a.val
  let c := z^(2*j)
  have hc₀ : 0 < c := pow_pos hz₀ _
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity)
    (g := fun n => (C/c)*(z/y)^n)
  · filter_upwards [eventually_gt_atTop j] with n hn
    have h₁ : c ≤ (H.count n : ℝ)*z^n := H.lower_count hz₀ (hzy.trans hy₁) j hj hl n hn
    have h₂ : (H.avoidCount X n : ℝ) * y^n ≤ C := H.avoid_upper hy₀ hs n
    have ht : 0 < (H.count n : ℝ) := by exact_mod_cast H.count_pos (by omega : 0 < n)
    calc
      (H.avoidCount X n : ℝ)/(H.count n : ℝ) =
          ((H.avoidCount X n : ℝ)*y^n / ((H.count n : ℝ)*z^n))*(z/y)^n := by
        rw [div_pow z y n]
        field_simp [ht.ne', pow_ne_zero n hz₀.ne', pow_ne_zero n hy₀.ne']
      _ ≤ (C/c)*(z/y)^n :=
        mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) h₂ hc₀ h₁)
          (pow_nonneg (div_nonneg hz₀.le hy₀.le) _)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hz₀.le hy₀.le) ((div_lt_one hy₀).mpr hzy)).const_mul (C/c)

end TreeSpec

namespace Tree
variable {α β : Type} [Fintype α] [Fintype β]

def shapeOf (P : Tree α) : Shape := Quot.mk SameShape P.toRooted

theorem Iso.shape_eq {P : Tree α} {Q : Tree β} (i : P.Iso Q) : P.shapeOf = Q.shapeOf :=
  Quot.sound ((sameShape_iff _ _).mpr ⟨P.toRootedIso.symm.trans (i.trans Q.toRootedIso)⟩)

theorem shapeOf_ofRooted (T : RTree) : (ofRooted T).shapeOf = Quot.mk SameShape T :=
  Quot.sound ((sameShape_iff _ _).mpr ⟨(toRootedIso (ofRooted T)).symm⟩)

def shapeSetoid : Setoid RTree where
  r := SameShape
  iseqv := ⟨fun _ => (sameShape_iff _ _).mpr ⟨Iso.refl _⟩,
    fun h => (sameShape_iff _ _).mpr ⟨((sameShape_iff _ _).mp h).some.symm⟩,
    fun h h' => (sameShape_iff _ _).mpr
      ⟨((sameShape_iff _ _).mp h).some.trans ((sameShape_iff _ _).mp h').some⟩⟩

theorem sameShape_of_eq {S T : RTree} (h : Quot.mk SameShape S = Quot.mk SameShape T) :
    SameShape S T :=
  @Quotient.exact _ shapeSetoid _ _ h

def isoOfShapeEq {P : Tree α} {Q : Tree β} (h : P.shapeOf = Q.shapeOf) : P.Iso Q :=
  P.toRootedIso.trans (((sameShape_iff _ _).mp (sameShape_of_eq h)).some.trans Q.toRootedIso.symm)

def allowed : Shape → Prop :=
  Quot.lift (fun T => (ofRooted T).permitted) fun _ _ h =>
    propext (((sameShape_iff _ _).mp h).some.permitted_iff)

abbrev ShapeA := {s : Shape // allowed s}

def shapeWeight : Shape → ℕ :=
  Quot.lift (fun T => (ofRooted T).weight) fun _ _ h =>
    ((sameShape_iff _ _).mp h).some.weight_eq

def shapeHas (K : RTree) : Shape → Prop :=
  Quot.lift (fun T => Nonempty ((ofRooted K).Branch (ofRooted T))) fun _ _ h => by
    let e := ((sameShape_iff _ _).mp h).some
    exact propext ⟨fun ⟨f⟩ => ⟨f.trans e.branch⟩, fun ⟨f⟩ => ⟨f.trans e.symm.branch⟩⟩

theorem shapeOf_allowed (P : Tree α) : allowed P.shapeOf ↔ P.permitted :=
  P.toRootedIso.permitted_iff.symm

theorem shapeOf_weight (P : Tree α) : shapeWeight P.shapeOf = P.weight :=
  P.toRootedIso.weight_eq.symm

theorem shapeOf_has (P : Tree α) (K : RTree) :
    shapeHas K P.shapeOf ↔ Nonempty ((ofRooted K).Branch P) :=
  ⟨fun ⟨f⟩ => ⟨f.trans P.toRootedIso.symm.branch⟩,
    fun ⟨f⟩ => ⟨f.trans P.toRootedIso.branch⟩⟩

def ofAllowed (P : Tree α) (h : P.permitted) : ShapeA :=
  ⟨P.shapeOf, (P.shapeOf_allowed).mpr h⟩

def rep (a : ShapeA) := ofRooted a.val.out

theorem rep_shape (a : ShapeA) : (rep a).shapeOf = a.val :=
  (shapeOf_ofRooted a.val.out).trans (Quot.out_eq _)

theorem rep_allowed (a : ShapeA) : (rep a).permitted := by
  apply ((rep a).shapeOf_allowed).mp
  rw [rep_shape]
  exact a.property

theorem rep_weight (a : ShapeA) : (rep a).weight = shapeWeight a.val := by
  rw [← (rep a).shapeOf_weight, rep_shape]

theorem mapped_univ {X : Type} (e : α ≃ β) (f : α → X) (g : β → X)
    (h : ∀ a, f a = g (e a)) : Finset.univ.val.map f = Finset.univ.val.map g :=
  Multiset.map_eq_map_of_bij_of_nodup f g Finset.univ.nodup Finset.univ.nodup
    (fun a _ => e a) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => e.injective h)
    (fun b _ => ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply _⟩) (fun a _ => h a)

def rootCode (P : Tree α) : Multiset Shape :=
  Finset.univ.val.map (fun c : P.Kids P.root => (P.atVertex c.val).shapeOf)

theorem Iso.rootCode_eq {P : Tree α} {Q : Tree β} (i : P.Iso Q) : P.rootCode = Q.rootCode := by
  let e := (i.kids P.root).trans (Equiv.setCongr (by rw [i.atRoot]))
  apply mapped_univ e
  intro c
  exact ((P.vertexBranch c.val).trans i.branch).isoAt.shape_eq

variable {ι : Type} {B : ι → Type} [Fintype ι] [∀ i, Fintype (B i)]

theorem merge_rootCode (P : (i : ι) → Tree (B i)) :
    (merge P).rootCode = Finset.univ.val.map (fun i => (P i).shapeOf) := by
  symm
  apply mapped_univ (mergeKids P)
  intro i
  exact (mergeBranch P i).isoAt.shape_eq

def univEnum (ι : Type) [Fintype ι] [DecidableEq ι] : ι ≃ (Finset.univ : Finset ι).val := by
  have h (i : ι) : (Finset.univ : Finset ι).val.count i = 1 :=
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)
  exact ⟨fun i => ⟨i, ⟨0, by rw [h]; decide⟩⟩, fun i => i.1, fun _ => rfl,
    fun ⟨i,j⟩ => by
      have hj := j.isLt
      have hj' := h i
      have hz : (⟨0, by rw [h]; decide⟩ : Fin ((Finset.univ : Finset ι).val.count i)) = j :=
        Fin.ext (by omega)
      exact congrArg (Sigma.mk i) hz⟩

def assemble (m : Multiset ShapeA) : Tree (Option (Σ a : m, Fin (a : ShapeA).val.out.size)) :=
  merge (fun a : m => rep (a : ShapeA))

theorem assemble_allowed (m : Multiset ShapeA) (hm : 2 ≤ m.card) :
    (assemble m).permitted :=
  merge_permitted _ (fun a => rep_allowed (a : ShapeA)) (by rw [Multiset.card_coe]; omega)

def pack (m : {m : Multiset ShapeA // 2 ≤ m.card}) : ShapeA :=
  (assemble m.val).ofAllowed (assemble_allowed _ m.property)

theorem pack_inj : Injective pack := by
  intro m n h
  have h' : (assemble m.val).shapeOf = (assemble n.val).shapeOf := congrArg Subtype.val h
  have he := (isoOfShapeEq h').rootCode_eq
  rw [assemble, assemble, merge_rootCode, merge_rootCode] at he
  simp only [rep_shape, Multiset.map_univ] at he
  exact Subtype.ext (Multiset.map_injective Subtype.val_injective he)

theorem pack_w (m : {m : Multiset ShapeA // 2 ≤ m.card}) :
    shapeWeight (pack m).val = mass (fun a : ShapeA => shapeWeight a.val) m.val := by
  have : Nonempty (m.val : Type) := Fintype.card_pos_iff.mp (by rw [Multiset.card_coe]; omega)
  change shapeWeight (assemble m.val).shapeOf = _
  rw [shapeOf_weight, assemble, merge_weight]
  simp only [rep_weight]
  change ((Finset.univ : Finset (m.val : Type)).val.map
    (fun a : m.val => shapeWeight (a : ShapeA).val)).sum = _
  exact congrArg Multiset.sum (Multiset.map_univ m.val (fun a : ShapeA => shapeWeight a.val))

def lone : ShapeA := unitTree.ofAllowed unit_permitted

theorem pack_decomp (a : ShapeA) : a = lone ∨ ∃ m, pack m = a := by
  let P := rep a
  let ι := P.Kids P.root
  have hP : P.permitted := rep_allowed a
  by_cases h : (P.Kids P.root).ncard = 0
  · left
    apply Subtype.ext
    exact (rep_shape a).symm.trans ((P.unitIso h).shape_eq)
  · right
    let f (c : ι) : ShapeA :=
      (P.atVertex c.val).ofAllowed (fun v => ((P.vertexBranch c.val).kids_card v) ▸ hP v.val)
    let m : Multiset ShapeA := Finset.univ.val.map f
    have he : (P.Kids P.root).ncard = Fintype.card ι := Nat.card_eq_fintype_card
    have hm : 2 ≤ m.card := by
      change 2 ≤ (Finset.univ.val.map f).card
      rw [Multiset.card_map, ← Finset.card, Finset.card_univ, ← he]
      have h₁ : (P.Kids P.root).ncard ≠ 1 := hP _
      omega
    refine ⟨⟨m,hm⟩, Subtype.ext ?_⟩
    let e : ι ≃ m := (univEnum ι).trans (Finset.univ.val.mapEquiv f)
    have hf (c : ι) : (e c : ShapeA) = f c := by
      change ((Finset.univ.val.mapEquiv f (univEnum ι c)) : ShapeA) = f c
      rw [Multiset.mapEquiv_apply]
      rfl
    let g (c : ι) : (P.atVertex c.val).Iso (rep (e c : ShapeA)) :=
      isoOfShapeEq (by rw [rep_shape, hf]; rfl)
    exact ((mergeIso e g).symm.trans (P.decompose)).shape_eq.trans (rep_shape a)

def spec : TreeSpec ShapeA :=
  ⟨fun a => shapeWeight a.val, fun a => (rep_weight a) ▸ (rep a).weight_pos,
    lone, unitTree.shapeOf_weight.trans unit_weight, pack, pack_inj, pack_w, pack_decomp⟩

theorem avoids_children (K : RTree) (m : {m : Multiset ShapeA // 2 ≤ m.card})
    (h : ¬ shapeHas K (pack m).val) (a : ShapeA) (ha : a ∈ m.val) : ¬ shapeHas K a.val := by
  intro hok
  let i : (m.val : Type) := ⟨a, ⟨0, Multiset.count_pos.mpr ha⟩⟩
  have hr : shapeHas K (rep a).shapeOf := by rwa [rep_shape]
  obtain ⟨b⟩ := ((rep a).shapeOf_has K).mp hr
  have bi := mergeBranch (fun j : m.val => rep (j : ShapeA)) i
  exact h (((assemble m.val).shapeOf_has K).mpr ⟨b.trans bi⟩)

theorem allShapes_eq (n : ℕ) :
    allShapes n = Subtype.val '' {a : ShapeA | shapeWeight a.val = n} := by
  ext s
  change (∃ T : RTree, HasLeaves T n ∧ Quot.mk SameShape T = s) ↔ _
  constructor
  · rintro ⟨T, h, rfl⟩
    exact ⟨⟨Quot.mk SameShape T, h.1⟩, h.2, rfl⟩
  · rintro ⟨a,h,rfl⟩
    refine ⟨a.val.out, ⟨rep_allowed a, ?_⟩, Quot.out_eq _⟩
    exact (rep_weight a).trans h

theorem shapesContaining_eq (n : ℕ) (K : RTree) :
    shapesContaining n K =
      Subtype.val '' {a : ShapeA | shapeWeight a.val = n ∧ shapeHas K a.val} := by
  ext s
  change (∃ T : RTree, HasLeaves T n ∧ Quot.mk SameShape T = s ∧ HasFringe T K) ↔ _
  constructor
  · rintro ⟨T, h, rfl, hf⟩
    exact ⟨⟨Quot.mk SameShape T, h.1⟩, ⟨h.2, (hasFringe_iff T K).mp hf⟩, rfl⟩
  · rintro ⟨a,⟨h,hf⟩,rfl⟩
    refine ⟨a.val.out, ⟨rep_allowed a, (rep_weight a).trans h⟩, Quot.out_eq _, ?_⟩
    apply (hasFringe_iff _ _).mpr
    exact ((rep a).shapeOf_has K).mp (by rwa [rep_shape])

end Tree

end FringeProof

open OMA.S_mo_496514

-- The decomposition is the hierarchy specification of Wang and Huang,
-- Almost all cographs have a cospectral mate, arXiv:2507.16730, Section 3.
-- The estimates above use finite multiset products and a real contraction.

theorem OMA.solution : type_of% @OMA.S_mo_496514.main := by
  classical
  intro K m _ hK
  let H := FringeProof.Tree.spec
  let k : FringeProof.Tree.ShapeA := ⟨Quot.mk SameShape K, hK.1⟩
  let X : Set FringeProof.Tree.ShapeA := {a | ¬ FringeProof.Tree.shapeHas K a.val}
  have hk : k ∉ X := by
    intro h
    exact h ⟨(FringeProof.Tree.Iso.refl (FringeProof.Tree.ofRooted K)).branch⟩
  have hclosed : ∀ M, H.pack M ∈ X → ∀ a ∈ M.val, a ∈ X :=
    FringeProof.Tree.avoids_children K
  have h := H.avoid_ratio X k hk hclosed
  have ht : Tendsto (fun n : ℕ => 1 - (H.avoidCount X n : ℝ) / H.count n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [FringeProof.Tree.allShapes_eq, FringeProof.Tree.shapesContaining_eq,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective]
  let G : Set FringeProof.Tree.ShapeA :=
    {a | FringeProof.Tree.shapeWeight a.val = n ∧ FringeProof.Tree.shapeHas K a.val}
  change 1 - (H.avoidCount X n : ℝ) / H.count n = (G.ncard : ℝ) / H.count n
  have hsub : G ⊆ H.grade n := fun _ ha => ha.1
  have he : H.grade n \ G = H.grade n ∩ X := by
    ext a
    change (FringeProof.Tree.shapeWeight a.val = n ∧
      ¬ (FringeProof.Tree.shapeWeight a.val = n ∧ FringeProof.Tree.shapeHas K a.val)) ↔
      (FringeProof.Tree.shapeWeight a.val = n ∧ ¬ FringeProof.Tree.shapeHas K a.val)
    tauto
  have hncard := Set.ncard_sdiff_add_ncard_of_subset hsub (H.grade_finite n)
  rw [he] at hncard
  have hc : (H.avoidCount X n : ℝ) + (G.ncard : ℝ) = H.count n := by exact_mod_cast hncard
  have hpos : 0 < (H.count n : ℝ) := by exact_mod_cast H.count_pos hn
  field_simp [hpos.ne']
  linarith only [hc]
