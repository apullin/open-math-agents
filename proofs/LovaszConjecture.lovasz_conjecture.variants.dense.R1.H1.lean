import OMAReductions.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1

/-!
Step LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1.

Adapted for this statement and Lean 4.33.1 from the independent formalizations
by Juan Pablo Traverso Gianini, released under Apache-2.0:
* https://github.com/jtraverso/dense-vertex-transitive-hamiltonicity/tree/ec4ba5d3c380d73889c17dfc35a397427718756b
* https://github.com/jtraverso/overfull-criteria/tree/ce7f10c99acd753956f214fa93f1b9f48ecba654
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
License: https://www.apache.org/licenses/LICENSE-2.0

Theorem 2 of Christofides, Hladký and Máthé, Hamilton cycles in dense
vertex-transitive graphs, JCTB 109 (2014), 34–72, https://arxiv.org/abs/1008.2193.

The graph is partitioned into isomorphic iron-connected blocks, which stay
connected after small simultaneous deletions of vertices and edges. Robust
expansion inside a block gives spanning paths for prescribed terminal pairs;
near-bipartite blocks use balanced pairs and matching contraction. The final
assembly chooses crossing edges and joins the block paths into one cycle.
-/

-- From DenseLovasz.Islands
section

namespace DenseLovasz.Islands

open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def crossSet (G : SimpleGraph V) (c : V → Bool) (v : V) : Finset V :=
  univ.filter fun w => G.Adj v w ∧ c v ≠ c w

noncomputable def crossDegree (G : SimpleGraph V) (c : V → Bool) (v : V) : ℕ :=
  (crossSet G c v).card

def LowCut (G : SimpleGraph V) (l : ℕ) (c : V → Bool) : Prop :=
  ∀ v, crossDegree G c v ≤ l

def SameIsland (G : SimpleGraph V) (l : ℕ) (x y : V) : Prop :=
  ∀ c : V → Bool, LowCut G l c → c x = c y

theorem sameIsland_refl (G : SimpleGraph V) (l : ℕ) (x : V) :
    SameIsland G l x x := fun _ _ => rfl

theorem sameIsland_symm (G : SimpleGraph V) (l : ℕ) {x y : V}
    (h : SameIsland G l x y) : SameIsland G l y x :=
  fun c hc => (h c hc).symm

theorem sameIsland_trans (G : SimpleGraph V) (l : ℕ) {x y z : V}
    (hxy : SameIsland G l x y) (hyz : SameIsland G l y z) :
    SameIsland G l x z :=
  fun c hc => (hxy c hc).trans (hyz c hc)

def islandSetoid (G : SimpleGraph V) (l : ℕ) : Setoid V where
  r := SameIsland G l
  iseqv := ⟨sameIsland_refl G l, sameIsland_symm G l, sameIsland_trans G l⟩

noncomputable def island (G : SimpleGraph V) (l : ℕ) (x : V) : Finset V :=
  univ.filter fun y => SameIsland G l x y

theorem mem_island (G : SimpleGraph V) (l : ℕ) (x y : V) :
    y ∈ island G l x ↔ SameIsland G l x y := by
  simp [island]

theorem separating_cut (G : SimpleGraph V) (l : ℕ) {x y : V}
    (h : ¬ SameIsland G l x y) :
    ∃ c : V → Bool, LowCut G l c ∧ c x ≠ c y := by
  classical
  by_contra hNone
  apply h
  intro c hc
  by_contra hSep
  exact hNone ⟨c, hc, hSep⟩

theorem crossDegree_pullback (G : SimpleGraph V) (e : Equiv.Perm V)
    (hAdj : ∀ a b, G.Adj (e a) (e b) ↔ G.Adj a b)
    (c : V → Bool) (v : V) :
    crossDegree G (fun w => c (e w)) v = crossDegree G c (e v) := by
  classical
  unfold crossDegree crossSet
  apply card_bij (fun w _ => e w)
  · intro w hw
    obtain ⟨_, hw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, (hAdj v w).mpr hw.1, hw.2⟩
  · intro a _ b _ hab
    exact e.injective hab
  · intro z hz
    obtain ⟨_, hz⟩ := mem_filter.mp hz
    refine ⟨e.symm z, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, e.apply_symm_apply z⟩
    · exact (hAdj v (e.symm z)).mp (by simpa using hz.1)
    · simpa using hz.2

theorem sameIsland_map (G : SimpleGraph V) (l : ℕ) (e : Equiv.Perm V)
    (hAdj : ∀ a b, G.Adj (e a) (e b) ↔ G.Adj a b)
    {x y : V} (h : SameIsland G l x y) : SameIsland G l (e x) (e y) := by
  intro c hc
  apply h (fun w => c (e w))
  intro v
  rw [crossDegree_pullback G e hAdj]
  exact hc (e v)

theorem sameIsland_map_iff (G : SimpleGraph V) (l : ℕ) (e : Equiv.Perm V)
    (hAdj : ∀ a b, G.Adj (e a) (e b) ↔ G.Adj a b)
    (x y : V) : SameIsland G l (e x) (e y) ↔ SameIsland G l x y := by
  constructor
  · intro h
    have hInv (a b : V) : G.Adj (e.symm a) (e.symm b) ↔ G.Adj a b := by
      simpa using (hAdj (e.symm a) (e.symm b)).symm
    simpa using sameIsland_map G l e.symm hInv h
  · exact sameIsland_map G l e hAdj

theorem external_degree_le (G : SimpleGraph V) (l : ℕ) (x y : V)
    (h : y ∉ island G l x) :
    ((island G l x).filter (G.Adj y)).card ≤ l := by
  classical
  have hSep : ¬ SameIsland G l x y := fun hxy => h ((mem_island G l x y).mpr hxy)
  obtain ⟨c, hc, hxy⟩ := separating_cut G l hSep
  apply (card_le_card (s := (island G l x).filter (G.Adj y))
    (t := crossSet G c y) ?_).trans (hc y)
  intro z hz
  obtain ⟨hzI, hzAdj⟩ := mem_filter.mp hz
  have heq : c x = c z := (mem_island G l x z).mp hzI c hc
  exact mem_filter.mpr ⟨mem_univ _, hzAdj, fun hyz => hxy (heq.trans hyz.symm)⟩

noncomputable def codeg (G : SimpleGraph V) (x y : V) : ℕ :=
  (univ.filter fun z => G.Adj x z ∧ G.Adj z y).card

noncomputable def vertexDegree (G : SimpleGraph V) (x : V) : ℕ :=
  (univ.filter (G.Adj x)).card

theorem codeg_le_card (G : SimpleGraph V) (x y : V) :
    codeg G x y ≤ Fintype.card V := by
  unfold codeg
  exact card_le_univ _

theorem codeg_le_of_cut (G : SimpleGraph V) (l : ℕ) (c : V → Bool)
    (hc : LowCut G l c) {x y : V} (hxy : c x ≠ c y) :
    codeg G x y ≤ 2*l := by
  classical
  have hSub : (univ.filter fun z => G.Adj x z ∧ G.Adj z y) ⊆
      crossSet G c x ∪ crossSet G c y := by
    intro z hz
    have ha := (mem_filter.mp hz).2
    apply mem_union.mpr
    by_cases h : c x = c z
    · right
      exact mem_filter.mpr ⟨mem_univ _, ha.2.symm,
        fun hy => hxy (h.trans hy.symm)⟩
    · left
      exact mem_filter.mpr ⟨mem_univ _, ha.1, h⟩
  have hCard := card_le_card hSub
  have hUnion := card_union_le (crossSet G c x) (crossSet G c y)
  have hx := hc x
  have hy := hc y
  unfold crossDegree at hx hy
  unfold codeg
  omega

theorem codeg_le_of_different (G : SimpleGraph V) (l : ℕ) {x y : V}
    (h : ¬ SameIsland G l x y) : codeg G x y ≤ 2*l := by
  obtain ⟨c, hc, hxy⟩ := separating_cut G l h
  exact codeg_le_of_cut G l c hc hxy

theorem sum_codeg_regular (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ v, vertexDegree G v = d) (x : V) :
    (∑ y : V, codeg G x y) = d*d := by
  classical
  simp only [codeg, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ z : V, (if G.Adj x z then d else 0) := by
      apply sum_congr rfl
      intro z _
      by_cases hz : G.Adj x z
      · simp only [hz, true_and, if_true]
        simpa only [vertexDegree, card_filter] using hreg z
      · simp [hz]
    _ = ∑ z : V, (if G.Adj x z then 1 else 0) * d := by
      apply sum_congr rfl
      intro z _
      by_cases hz : G.Adj x z <;> simp [hz]
    _ = d*d := by
      rw [← sum_mul, ← card_filter]
      exact congrArg (fun a : ℕ => a*d) (hreg x)

theorem island_codeg_bound (G : SimpleGraph V) (l d : ℕ)
    (hreg : ∀ v, vertexDegree G v = d) (x : V) :
    d*d ≤ ((island G l x).card + 2*l)*Fintype.card V := by
  classical
  let I := island G l x
  let n := Fintype.card V
  have hi : (∑ y ∈ I, codeg G x y) ≤ I.card*n := by
    calc
      _ ≤ ∑ _y ∈ I, n := sum_le_sum (fun y _ => codeg_le_card G x y)
      _ = _ := by simp
  have ho : (∑ y ∈ Iᶜ, codeg G x y) ≤ Iᶜ.card*(2*l) := by
    calc
      _ ≤ ∑ _y ∈ Iᶜ, 2*l := by
        apply sum_le_sum
        intro y hy
        apply codeg_le_of_different G l
        intro hxy
        exact (mem_compl.mp hy) ((mem_island G l x y).mpr hxy)
      _ = _ := by simp
  have hcomp : Iᶜ.card ≤ n := card_le_univ _
  have hmul := Nat.mul_le_mul_right (2*l) hcomp
  calc
    d*d = ∑ y : V, codeg G x y := (sum_codeg_regular G d hreg x).symm
    _ = (∑ y ∈ I, codeg G x y) + ∑ y ∈ Iᶜ, codeg G x y :=
      (sum_add_sum_compl (f := codeg G x) I).symm
    _ ≤ I.card*n + Iᶜ.card*(2*l) := Nat.add_le_add hi ho
    _ ≤ I.card*n + n*(2*l) := Nat.add_le_add_left hmul _
    _ = _ := by dsimp only [I, n]; ring

end DenseLovasz.Islands

end

-- From DenseLovasz.Refinement
section

namespace DenseLovasz.Refinement
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cell (P : Setoid V) (x : V) : Finset V :=
  univ.filter (P.r x)

theorem mem_cell (P : Setoid V) (x y : V) :
    y ∈ cell P x ↔ P.r x y := by
  simp [cell]

theorem self_mem_cell (P : Setoid V) (x : V) : x ∈ cell P x :=
  (mem_cell P x x).mpr (P.iseqv.refl x)

theorem cell_eq_of_rel (P : Setoid V) {x y : V} (h : P.r x y) :
    cell P x = cell P y := by
  ext z
  simp only [mem_cell]
  exact ⟨fun hz => P.iseqv.trans (P.iseqv.symm h) hz,
    fun hz => P.iseqv.trans h hz⟩

noncomputable def blocks (P : Setoid V) : Finset (Finset V) :=
  univ.image (cell P)

theorem cell_mem_blocks (P : Setoid V) (x : V) : cell P x ∈ blocks P :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

theorem exists_cell_of_mem (P : Setoid V) {B : Finset V} (hB : B ∈ blocks P) :
    ∃ x, cell P x = B := by
  obtain ⟨x,_,hx⟩ := mem_image.mp hB
  exact ⟨x,hx⟩

theorem mem_block_iff (P : Setoid V) {B : Finset V} (hB : B ∈ blocks P) (x : V) :
    x ∈ B ↔ B = cell P x := by
  obtain ⟨y,rfl⟩ := exists_cell_of_mem P hB
  exact ⟨fun hx => cell_eq_of_rel P ((mem_cell P y x).mp hx),
    fun h => h.symm ▸ self_mem_cell P x⟩

theorem sum_fiber_card (P : Setoid V) (T : Finset V) :
    (∑ B ∈ blocks P, (T.filter fun v => v ∈ B).card) = T.card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ T, (1 : ℕ) := by
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single (cell P x)]
      · simp [self_mem_cell]
      · intro B hB hne
        have hNot : x ∉ B := fun hx => hne ((mem_block_iff P hB x).mp hx)
        simp [hNot]
      · exact fun h => False.elim (h (cell_mem_blocks P x))
    _ = _ := by simp

theorem sum_block_card (P : Setoid V) :
    (∑ B ∈ blocks P, B.card) = Fintype.card V := by
  classical
  simpa only [filter_mem_eq_inter, univ_inter, card_univ] using
    (sum_fiber_card P (univ : Finset V))

def Refines (Q P : Setoid V) : Prop :=
  ∀ x y, Q.r x y → P.r x y

theorem cell_subset (P Q : Setoid V) (h : Refines Q P) (x : V) :
    cell Q x ⊆ cell P x := by
  intro y hy
  exact (mem_cell P x y).mpr (h x y ((mem_cell Q x y).mp hy))

noncomputable def children (Q : Setoid V) (B : Finset V) : Finset (Finset V) :=
  (blocks Q).filter fun C => C ⊆ B

theorem children_nonempty (P Q : Setoid V) (h : Refines Q P)
    {B : Finset V} (hB : B ∈ blocks P) : (children Q B).Nonempty := by
  obtain ⟨x,rfl⟩ := exists_cell_of_mem P hB
  exact ⟨cell Q x,mem_filter.mpr ⟨cell_mem_blocks Q x,cell_subset P Q h x⟩⟩

theorem child_parent_iff (P Q : Setoid V) (h : Refines Q P)
    {C : Finset V} {B : Finset V} (hB : B ∈ blocks P)
    (x : V) (hx : cell Q x = C) :
    C ⊆ B ↔ B = cell P x := by
  constructor
  · intro hs
    apply (mem_block_iff P hB x).mp
    exact hs (hx ▸ self_mem_cell Q x)
  · rintro rfl
    exact hx ▸ cell_subset P Q h x

theorem sum_children_card (P Q : Setoid V) (h : Refines Q P) :
    (∑ B ∈ blocks P, (children Q B).card) = (blocks Q).card := by
  classical
  simp only [children,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ C ∈ blocks Q, (1 : ℕ) := by
      apply sum_congr rfl
      intro C hC
      obtain ⟨x,hx⟩ := exists_cell_of_mem Q hC
      rw [sum_eq_single (cell P x)]
      · have hSub : C ⊆ cell P x := hx ▸ cell_subset P Q h x
        simp [hSub]
      · intro B hB hne
        have hn : ¬ C ⊆ B := fun hs =>
          hne ((child_parent_iff P Q h hB x hx).mp hs)
        simp [hn]
      · exact fun hn => False.elim (hn (cell_mem_blocks P x))
    _ = _ := by simp

theorem children_budget (P Q : Setoid V) (h : Refines Q P)
    {B : Finset V} (hB : B ∈ blocks P) :
    (children Q B).card + (blocks P).card ≤ (blocks Q).card + 1 := by
  classical
  have hRest : ((blocks P).erase B).card ≤
      ∑ A ∈ (blocks P).erase B, (children Q A).card := by
    calc
      _ = ∑ _A ∈ (blocks P).erase B, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro A hA
        exact card_pos.mpr (children_nonempty P Q h (mem_erase.mp hA).2)
  have hSum := sum_erase_add (s := blocks P) (f := fun A => (children Q A).card) hB
  have hCard := card_erase_add_one hB
  have hTot := sum_children_card P Q h
  omega

theorem strict_refinement_card (P Q : Setoid V) (h : Refines Q P)
    (x y : V) (hxy : P.r x y) (hNot : ¬ Q.r x y) :
    (blocks P).card < (blocks Q).card := by
  classical
  let B := cell P x
  have hB : B ∈ blocks P := cell_mem_blocks P x
  have hx : cell Q x ∈ children Q B :=
    mem_filter.mpr ⟨cell_mem_blocks Q x,cell_subset P Q h x⟩
  have hy : cell Q y ∈ children Q B := by
    refine mem_filter.mpr ⟨cell_mem_blocks Q y,?_⟩
    change cell Q y ⊆ cell P x
    rw [cell_eq_of_rel P hxy]
    exact cell_subset P Q h y
  have hNe : cell Q x ≠ cell Q y := by
    intro he
    apply hNot
    apply (mem_cell Q x y).mp
    rw [he]
    exact self_mem_cell Q y
  have hTwo : 2 ≤ (children Q B).card := by
    have hSub : {cell Q x,cell Q y} ⊆ children Q B := by
      intro C hC
      simp only [mem_insert,mem_singleton] at hC
      rcases hC with rfl|rfl
      · exact hx
      · exact hy
    have hc := card_le_card hSub
    simpa [hNe] using hc
  have hBud := children_budget P Q h hB
  omega

theorem fiber_loss (P Q : Setoid V) (h : Refines Q P) (x : V)
    (T : Finset V) (l : ℕ)
    (hCap : ∀ C ∈ children Q (cell P x), C ≠ cell Q x →
      (T.filter fun v => v ∈ C).card ≤ l) :
    (T.filter fun v => v ∈ cell P x).card ≤
      (T.filter fun v => v ∈ cell Q x).card +
      ((blocks Q).card - (blocks P).card)*l := by
  classical
  let B := cell P x
  let D := cell Q x
  let Cs := children Q B
  have hD : D ∈ Cs := mem_filter.mpr ⟨cell_mem_blocks Q x,cell_subset P Q h x⟩
  have hEq : (T.filter fun v => v ∈ B).card =
      ∑ C ∈ Cs, (T.filter fun v => v ∈ C).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    by_cases hvB : v ∈ B
    · have hC : cell Q v ∈ Cs := by
        apply mem_filter.mpr
        refine ⟨cell_mem_blocks Q v,?_⟩
        change cell Q v ⊆ cell P x
        have he := cell_eq_of_rel P ((mem_cell P x v).mp hvB)
        rw [he]
        exact cell_subset P Q h v
      rw [sum_eq_single (cell Q v)]
      · simp [hvB,self_mem_cell]
      · intro C hC' hn
        have hBlock : C ∈ blocks Q := (mem_filter.mp hC').1
        have hn' : v ∉ C := fun hvC => hn ((mem_block_iff Q hBlock v).mp hvC)
        simp [hn']
      · exact fun hn => False.elim (hn hC)
    · have hz : ∀ C ∈ Cs, (if v ∈ C then 1 else 0 : ℕ) = 0 := by
        intro C hC
        have hs : C ⊆ B := (mem_filter.mp hC).2
        simp [show v ∉ C from fun hvC => hvB (hs hvC)]
      simp [hvB, sum_eq_zero hz]
  have hRest : (∑ C ∈ Cs.erase D, (T.filter fun v => v ∈ C).card) ≤
      (Cs.erase D).card*l := by
    calc
      _ ≤ ∑ _C ∈ Cs.erase D,l := by
        apply sum_le_sum
        intro C hC
        exact hCap C (mem_erase.mp hC).2 (mem_erase.mp hC).1
      _ = _ := by simp
  have hSplit := sum_erase_add (s := Cs) (f := fun C => (T.filter fun v => v ∈ C).card) hD
  have hSize := card_erase_add_one hD
  have hBudget := children_budget P Q h (cell_mem_blocks P x)
  have hCount : (Cs.erase D).card ≤ (blocks Q).card - (blocks P).card := by
    change (Cs.erase D).card ≤ _
    change Cs.card + (blocks P).card ≤ (blocks Q).card + 1 at hBudget
    omega
  have hMul := Nat.mul_le_mul_right l hCount
  change (T.filter fun v => v ∈ B).card ≤
      (T.filter fun v => v ∈ D).card + _
  omega

theorem exists_terminal {X : Type*} (m : X → ℕ) (cap : ℕ)
    (hCap : ∀ x, m x ≤ cap) (terminal : X → Prop)
    (step : ∀ x, ¬ terminal x → ∃ y, m x < m y)
    (x : X) : ∃ y, terminal y := by
  classical
  have go : ∀ k : ℕ, ∀ z : X, cap - m z = k → ∃ y, terminal y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hz
      by_cases ht : terminal z
      · exact ⟨z,ht⟩
      · obtain ⟨w,hw⟩ := step z ht
        have hLess : cap - m w < k := by
          have hz' := hCap z
          have hw' := hCap w
          omega
        exact ih (cap - m w) hLess w rfl
  exact go (cap - m x) x rfl

end DenseLovasz.Refinement

end

-- From DenseLovasz.IslandStep
section

namespace DenseLovasz.IslandStep
open Finset Islands Refinement
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def inside (G : SimpleGraph V) (P : Setoid V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ P.r x y
  symm.symm _ _ h := ⟨h.1.symm,P.iseqv.symm h.2⟩
  loopless.irrefl _ h := G.irrefl h.1

theorem degree_inside (G : SimpleGraph V) (P : Setoid V) (x : V) :
    vertexDegree (inside G P) x =
      ((univ.filter (G.Adj x)).filter fun y => y ∈ cell P x).card := by
  classical
  have he : (univ.filter ((inside G P).Adj x)) =
      ((univ.filter (G.Adj x)).filter fun y => y ∈ cell P x) := by
    apply Finset.ext
    intro y
    constructor
    · intro hy
      have h : (inside G P).Adj x y := (Finset.mem_filter.mp hy).2
      change G.Adj x y ∧ P.r x y at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _,h.1⟩,
        (mem_cell P x y).mpr h.2⟩
    · intro hy
      have h := Finset.mem_filter.mp hy
      have hadj : G.Adj x y := (Finset.mem_filter.mp h.1).2
      have hrel : P.r x y := (mem_cell P x y).mp h.2
      exact Finset.mem_filter.mpr ⟨mem_univ _,show (inside G P).Adj x y from ⟨hadj,hrel⟩⟩
  exact congrArg Finset.card he

theorem low_old_cell_cut (G : SimpleGraph V) (P : Setoid V) (l : ℕ) (x : V) :
    LowCut (inside G P) l (fun y => decide (P.r x y)) := by
  classical
  intro v
  have hEmpty : crossSet (inside G P) (fun y => decide (P.r x y)) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have he := (mem_filter.mp hw).2
    have hrel : P.r v w := he.1.2
    have hiff : P.r x v ↔ P.r x w :=
      ⟨fun h => P.iseqv.trans h hrel,
        fun h => P.iseqv.trans h (P.iseqv.symm hrel)⟩
    exact he.2 (by simp [hiff])
  simp [crossDegree,hEmpty]

def next (G : SimpleGraph V) (P : Setoid V) (l : ℕ) : Setoid V :=
  islandSetoid (inside G P) l

theorem next_refines (G : SimpleGraph V) (P : Setoid V) (l : ℕ) :
    Refines (next G P l) P := by
  classical
  intro x y h
  change SameIsland (inside G P) l x y at h
  have hEq := h (fun v => decide (P.r x v)) (low_old_cell_cut G P l x)
  have hx : P.r x x := P.iseqv.refl x
  simpa [hx] using hEq.symm

theorem next_cell (G : SimpleGraph V) (P : Setoid V) (l : ℕ) (x : V) :
    cell (next G P l) x = island (inside G P) l x := rfl

theorem next_degree_loss (G : SimpleGraph V) (P : Setoid V) (l : ℕ) (x : V) :
    vertexDegree (inside G P) x ≤
      vertexDegree (inside G (next G P l)) x +
      ((blocks (next G P l)).card - (blocks P).card)*l := by
  classical
  let Q := next G P l
  let T := univ.filter (G.Adj x)
  have hRef : Refines Q P := next_refines G P l
  rw [degree_inside,degree_inside]
  apply fiber_loss P Q hRef x T l
  intro C hC hNe
  have hBlock : C ∈ blocks Q := (mem_filter.mp hC).1
  have hSub : C ⊆ cell P x := (mem_filter.mp hC).2
  obtain ⟨y,hy⟩ := exists_cell_of_mem Q hBlock
  have hxC : x ∉ C := fun hx => hNe ((mem_block_iff Q hBlock x).mp hx)
  have hI : C = island (inside G P) l y := by
    rw [← hy]
    exact next_cell G P l y
  have hExternal := external_degree_le (inside G P) l y x
    (show x ∉ island (inside G P) l y by rwa [← hI])
  have hFilt : (T.filter fun v => v ∈ C) ⊆ C.filter ((inside G P).Adj x) := by
    intro v hv
    have hc := (mem_filter.mp hv).2
    have ha := (mem_filter.mp (mem_filter.mp hv).1).2
    exact mem_filter.mpr ⟨hc,ha,(mem_cell P x v).mp (hSub hc)⟩
  apply (card_le_card hFilt).trans
  rwa [hI]

theorem next_strict (G : SimpleGraph V) (P : Setoid V) (l : ℕ)
    (x y : V) (hxy : P.r x y)
    (hn : ¬ (next G P l).r x y) :
    (blocks P).card < (blocks (next G P l)).card :=
  strict_refinement_card P _ (next_refines G P l) x y hxy hn

end DenseLovasz.IslandStep

end

-- From DenseLovasz.GlobalIslands
section

namespace DenseLovasz.GlobalIslands
open Finset Islands Refinement IslandStep
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def IsAut (G : SimpleGraph V) (e : Equiv.Perm V) : Prop :=
  ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y

def Transitive (G : SimpleGraph V) : Prop :=
  ∀ x y : V, ∃ e : Equiv.Perm V, IsAut G e ∧ e x = y

def Invariant (G : SimpleGraph V) (P : Setoid V) : Prop :=
  ∀ e : Equiv.Perm V, IsAut G e →
    ∀ x y, P.r (e x) (e y) ↔ P.r x y

theorem inside_aut (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (e : Equiv.Perm V) (he : IsAut G e) :
    IsAut (inside G P) e := by
  intro x y
  change (G.Adj (e x) (e y) ∧ P.r (e x) (e y)) ↔
    (G.Adj x y ∧ P.r x y)
  exact and_congr (he x y) (hP e he x y)

theorem next_invariant (G : SimpleGraph V) (P : Setoid V) (l : ℕ)
    (hP : Invariant G P) : Invariant G (next G P l) := by
  intro e he x y
  change SameIsland (inside G P) l (e x) (e y) ↔
    SameIsland (inside G P) l x y
  exact sameIsland_map_iff (inside G P) l e (inside_aut G P hP e he) x y

theorem degree_aut (G : SimpleGraph V) (e : Equiv.Perm V)
    (he : IsAut G e) (x : V) :
    vertexDegree G x = vertexDegree G (e x) := by
  classical
  unfold vertexDegree
  apply card_bij (fun y _ => e y)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (he x y).mpr (mem_filter.mp hy).2⟩
  · intro y _ z _ h
    exact e.injective h
  · intro z hz
    refine ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply z⟩
    exact (he x (e.symm z)).mp (by simpa using (mem_filter.mp hz).2)

theorem inside_regular (G : SimpleGraph V) (P : Setoid V)
    (hG : Transitive G) (hP : Invariant G P) (x y : V) :
    vertexDegree (inside G P) y = vertexDegree (inside G P) x := by
  obtain ⟨e,he,hxy⟩ := hG x y
  simpa [hxy] using (degree_aut (inside G P) e (inside_aut G P hP e he) x).symm

def indiscrete (V : Type u) : Setoid V where
  r := fun _ _ => True
  iseqv := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩

theorem indiscrete_invariant (G : SimpleGraph V) :
    Invariant G (indiscrete V) := by
  intro e he x y
  exact Iff.rfl

theorem indiscrete_cell (x : V) : cell (indiscrete V) x = univ := by
  classical
  ext y
  simp [mem_cell,indiscrete]

theorem indiscrete_blocks [Nonempty V] :
    (blocks (indiscrete V)).card = 1 := by
  classical
  have hEq : blocks (indiscrete V) = {(univ : Finset V)} := by
    ext C
    constructor
    · intro hC
      obtain ⟨x,hx⟩ := exists_cell_of_mem (indiscrete V) hC
      rw [indiscrete_cell] at hx
      simpa using hx.symm
    · intro hC
      have hC' : C = (univ : Finset V) := by simpa using hC
      obtain ⟨x⟩ := ‹Nonempty V›
      rw [hC',← indiscrete_cell x]
      exact cell_mem_blocks _ x
  rw [hEq,card_singleton]

theorem indiscrete_degree (G : SimpleGraph V) (x : V) :
    vertexDegree (inside G (indiscrete V)) x = vertexDegree G x := by
  classical
  have he : inside G (indiscrete V) = G := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    change (G.Adj a b ∧ True) ↔ G.Adj a b
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  rw [he]

structure Admissible (G : SimpleGraph V) (l R d0 : ℕ) where
  P : Setoid V
  invariant : Invariant G P
  count : (blocks P).card ≤ R
  budget : ∀ v, d0 ≤ vertexDegree (inside G P) v + ((blocks P).card-1)*l

theorem initial (G : SimpleGraph V) [Nonempty V] (l R d0 : ℕ)
    (hR : 1 ≤ R) (hDeg : ∀ x, d0 ≤ vertexDegree G x) :
    Nonempty (Admissible G l R d0) := by
  refine ⟨⟨indiscrete V,indiscrete_invariant G,?_,?_⟩⟩
  · rw [indiscrete_blocks]
    exact hR
  · intro x
    rw [indiscrete_blocks,indiscrete_degree]
    simpa using hDeg x

theorem next_min_size (G : SimpleGraph V) (l R d0 D M : ℕ)
    [Nonempty V] (hG : Transitive G)
    (hReserve : D + (R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (s : Admissible G l R d0) (x : V) :
    M ≤ (cell (next G s.P l) x).card := by
  classical
  let H := inside G s.P
  let d := vertexDegree H x
  let n := Fintype.card V
  have hN : 0 < n := Fintype.card_pos
  have hLoss : ((blocks s.P).card-1)*l ≤ (R-1)*l :=
    Nat.mul_le_mul_right l (Nat.sub_le_sub_right s.count 1)
  have hBudget := s.budget x
  change d0 ≤ d + ((blocks s.P).card-1)*l at hBudget
  have hD : D ≤ d := by omega
  have hDD : D*D ≤ d*d := Nat.mul_le_mul hD hD
  have hReg : ∀ y, vertexDegree H y = d :=
    fun y => inside_regular G s.P hG s.invariant x y
  have hCodeg := island_codeg_bound H l d hReg x
  rw [← next_cell G s.P l] at hCodeg
  change d*d ≤ ((cell (next G s.P l) x).card+2*l)*n at hCodeg
  have hIneq : (M+2*l)*n ≤ ((cell (next G s.P l) x).card+2*l)*n :=
    hScale.trans (hDD.trans hCodeg)
  by_contra! h
  have hh := Nat.mul_le_mul_right n (show (cell (next G s.P l) x).card+2*l+1 ≤ M+2*l by omega)
  rw [Nat.add_mul] at hh
  omega

theorem next_count (G : SimpleGraph V) (l R d0 D M : ℕ)
    [Nonempty V] (hG : Transitive G)
    (hReserve : D+(R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (hCap : Fintype.card V < (R+1)*M)
    (s : Admissible G l R d0) :
    (blocks (next G s.P l)).card ≤ R := by
  classical
  let Q := next G s.P l
  have hLower : (blocks Q).card*M ≤ ∑ B ∈ blocks Q, B.card := by
    calc
      _ = ∑ _B ∈ blocks Q,M := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro B hB
        obtain ⟨x,hx⟩ := exists_cell_of_mem Q hB
        rw [← hx]
        exact next_min_size G l R d0 D M hG hReserve hScale s x
  rw [sum_block_card] at hLower
  change (blocks Q).card ≤ R
  by_contra! h
  have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
  exact (not_le_of_gt hCap) (hh.trans hLower)

noncomputable def advance (G : SimpleGraph V) (l R d0 D M : ℕ)
    [Nonempty V] (hG : Transitive G)
    (hReserve : D+(R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (hCap : Fintype.card V < (R+1)*M)
    (s : Admissible G l R d0) : Admissible G l R d0 where
  P := next G s.P l
  invariant := next_invariant G s.P l s.invariant
  count := next_count G l R d0 D M hG hReserve hScale hCap s
  budget := by
    intro x
    let r := (blocks s.P).card
    let r' := (blocks (next G s.P l)).card
    have hR : 0 < r := card_pos.mpr ⟨cell s.P x,cell_mem_blocks s.P x⟩
    have hC := children_budget s.P (next G s.P l) (next_refines G s.P l)
      (cell_mem_blocks s.P x)
    have hChild : 0 < (children (next G s.P l) (cell s.P x)).card :=
      card_pos.mpr (children_nonempty s.P _ (next_refines G s.P l) (cell_mem_blocks s.P x))
    change (children (next G s.P l) (cell s.P x)).card+r ≤ r'+1 at hC
    have hMon : r ≤ r' := by omega
    have hTel : (r'-r)+(r-1) = r'-1 := by omega
    have hLoss := next_degree_loss G s.P l x
    change vertexDegree (inside G s.P) x ≤ vertexDegree (inside G (next G s.P l)) x+(r'-r)*l at hLoss
    have hb := s.budget x
    change d0 ≤ vertexDegree (inside G s.P) x+(r-1)*l at hb
    have hMul := congrArg (fun t : ℕ => t*l) hTel
    rw [Nat.add_mul] at hMul
    change d0 ≤ vertexDegree (inside G (next G s.P l)) x+(r'-1)*l
    omega

def Stable (G : SimpleGraph V) (P : Setoid V) (l : ℕ) : Prop :=
  ∀ x y, P.r x y → (next G P l).r x y

theorem exists_stable (G : SimpleGraph V) (l R d0 D M : ℕ)
    [Nonempty V] (hG : Transitive G) (hR : 1 ≤ R)
    (hDeg : ∀ x, d0 ≤ vertexDegree G x)
    (hReserve : D+(R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (hCap : Fintype.card V < (R+1)*M) :
    ∃ s : Admissible G l R d0, Stable G s.P l := by
  classical
  obtain ⟨s0⟩ := initial G l R d0 hR hDeg
  let measure : Admissible G l R d0 → ℕ := fun s => (blocks s.P).card
  apply exists_terminal measure R (fun s => s.count)
    (fun s => Stable G s.P l) ?_ s0
  intro s hs
  let s' := advance G l R d0 D M hG hReserve hScale hCap s
  refine ⟨s',?_⟩
  unfold Stable at hs
  push_neg at hs
  obtain ⟨x,y,hxy,hn⟩ := hs
  change (blocks s.P).card < (blocks (next G s.P l)).card
  exact next_strict G s.P l x y hxy hn

end DenseLovasz.GlobalIslands

end

-- From DenseLovasz.IronCut
section

namespace DenseLovasz.IronCut

open Finset Islands
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def survivingCross (G : SimpleGraph V) (c : V → Bool)
    (U : Finset V) (v : V) : Finset V :=
  (crossSet G c v).filter fun w => w ∉ U

def IsIron (G : SimpleGraph V) (L : ℝ) : Prop :=
  ∀ (c : V → Bool) (U : Finset V), (U.card : ℝ) ≤ L →
    (∃ a, a ∉ U ∧ c a = false) →
    (∃ b, b ∉ U ∧ c b = true) →
    ∃ v, v ∉ U ∧ L < ((survivingCross G c U v).card : ℝ)

noncomputable def cutMass (G : SimpleGraph V) (c : V → Bool) : ℝ :=
  ∑ v : V, (crossDegree G c v : ℝ)

noncomputable def side (c : V → Bool) (b : Bool) : Finset V :=
  univ.filter fun v => c v = b

theorem survivingCross_le (G : SimpleGraph V) (c : V → Bool)
    (U : Finset V) (v : V) :
    (survivingCross G c U v).card ≤ crossDegree G c v := by
  unfold survivingCross crossDegree
  exact card_le_card (filter_subset _ _)

theorem exists_side_outside (c : V → Bool) (b : Bool) (U : Finset V)
    (h : U.card < (side c b).card) :
    ∃ v, v ∉ U ∧ c v = b := by
  classical
  by_contra hNone
  have hSub : side c b ⊆ U := by
    intro v hv
    by_contra hvU
    exact hNone ⟨v, hvU, (mem_filter.mp hv).2⟩
  exact (not_le_of_gt h) (card_le_card hSub)

theorem iron_cutMass_lower (G : SimpleGraph V) (L s : ℝ)
    (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (hIron : IsIron G L) (c : V → Bool)
    (h0 : s ≤ ((side c false).card : ℝ))
    (h1 : s ≤ ((side c true).card : ℝ)) :
    L*s/2 < cutMass G c := by
  classical
  by_contra! hCut
  let U : Finset V := univ.filter fun v => L < (crossDegree G c v : ℝ)
  have hProd : (U.card : ℝ)*L ≤ cutMass G c := by
    calc
      _ = ∑ _v ∈ U, L := by simp
      _ ≤ ∑ v ∈ U, (crossDegree G c v : ℝ) := by
        apply sum_le_sum
        intro v hv
        exact ((mem_filter.mp hv).2).le
      _ ≤ _ := by
        unfold cutMass
        exact sum_le_sum_of_subset_of_nonneg (subset_univ U)
          (fun v _ _ => by positivity)
  have hCard : (U.card : ℝ) ≤ s/2 := by
    by_contra! h
    have hMul := mul_lt_mul_of_pos_right h hL
    linarith only [hMul, hProd, hCut]
  have hU : (U.card : ℝ) ≤ L := by linarith
  have hu0 : U.card < (side c false).card := by
    exact_mod_cast (show (U.card : ℝ) < ((side c false).card : ℝ) by linarith)
  have hu1 : U.card < (side c true).card := by
    exact_mod_cast (show (U.card : ℝ) < ((side c true).card : ℝ) by linarith)
  obtain ⟨v, hv, hLarge⟩ := hIron c U hU
    (exists_side_outside c false U hu0) (exists_side_outside c true U hu1)
  have hSmall : (crossDegree G c v : ℝ) ≤ L := by
    apply le_of_not_gt
    intro h
    exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hSurv : ((survivingCross G c U v).card : ℝ) ≤ (crossDegree G c v : ℝ) := by
    exact_mod_cast survivingCross_le G c U v
  exact (not_lt_of_ge (hSurv.trans hSmall)) hLarge

end DenseLovasz.IronCut

end

-- From DenseLovasz.IronUpgrade
section

namespace DenseLovasz.IronUpgrade
open Finset Islands IronCut GlobalIslands
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def EdgeResilient (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∀ c : V → Bool, LowCut G l c → ∀ x y, c x = c y

noncomputable def out (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V :=
  univ.filter fun w => G.Adj v w ∧ w ∉ A

noncomputable def into (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V :=
  A.filter (G.Adj v)

noncomputable def holes (A B : Finset V) : Finset V := (A ∪ B)ᶜ

structure Separator (G : SimpleGraph V) (b : ℕ) where
  A : Finset V
  B : Finset V
  a_nonempty : A.Nonempty
  b_nonempty : B.Nonempty
  disjoint : Disjoint A B
  hole_bound : (holes A B).card ≤ b
  outA : ∀ v ∈ A, (out G A v).card ≤ b
  outB : ∀ v ∈ B, (out G B v).card ≤ b

noncomputable def transport (e : Equiv.Perm V) (A : Finset V) : Finset V :=
  A.map e.toEmbedding

theorem mem_transport (e : Equiv.Perm V) (A : Finset V) (v : V) :
    v ∈ transport e A ↔ e.symm v ∈ A := by
  classical
  unfold transport
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_map.mp h
    have he' : e x = v := he
    rw [← he']
    simpa using hx
  · intro h
    exact mem_map.mpr ⟨e.symm v,h,e.apply_symm_apply v⟩

theorem apply_mem_transport (e : Equiv.Perm V) (A : Finset V) {v : V}
    (hv : v ∈ A) : e v ∈ transport e A := by
  apply (mem_transport e A (e v)).mpr
  simpa using hv

theorem transport_card (e : Equiv.Perm V) (A : Finset V) :
    (transport e A).card = A.card := by
  simp [transport]

theorem transport_holes (e : Equiv.Perm V) (A B : Finset V) :
    holes (transport e A) (transport e B) = transport e (holes A B) := by
  ext v
  simp [holes,mem_transport]

theorem out_transport (G : SimpleGraph V) (e : Equiv.Perm V)
    (he : IsAut G e) (A : Finset V) (v : V) :
    (out G (transport e A) (e v)).card = (out G A v).card := by
  classical
  symm
  unfold out
  apply card_bij (fun w _ => e w)
  · intro w hw
    have hh := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,(he v w).mpr hh.1,?_⟩
    simpa [mem_transport] using hh.2
  · intro w _ z _ hwz
    exact e.injective hwz
  · intro z hz
    have hh := (mem_filter.mp hz).2
    refine ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,e.apply_symm_apply z⟩
    · exact (he v (e.symm z)).mp (by simpa using hh.1)
    · exact fun h => hh.2 ((mem_transport e A z).mpr h)

noncomputable def Separator.map {G : SimpleGraph V} {b : ℕ} (s : Separator G b)
    (e : Equiv.Perm V) (he : IsAut G e) : Separator G b where
  A := transport e s.A
  B := transport e s.B
  a_nonempty := by
    obtain ⟨x,hx⟩ := s.a_nonempty
    exact ⟨e x,apply_mem_transport e s.A hx⟩
  b_nonempty := by
    obtain ⟨x,hx⟩ := s.b_nonempty
    exact ⟨e x,apply_mem_transport e s.B hx⟩
  disjoint := by
    apply disjoint_left.mpr
    intro v hv hw
    exact disjoint_left.mp s.disjoint ((mem_transport e s.A v).mp hv)
      ((mem_transport e s.B v).mp hw)
  hole_bound := by
    rw [transport_holes,transport_card]
    exact s.hole_bound
  outA := by
    intro v hv
    have hh := s.outA (e.symm v) ((mem_transport e s.A v).mp hv)
    have hEq := out_transport G e he s.A (e.symm v)
    simpa using hEq.trans_le hh
  outB := by
    intro v hv
    have hh := s.outB (e.symm v) ((mem_transport e s.B v).mp hv)
    have hEq := out_transport G e he s.B (e.symm v)
    simpa using hEq.trans_le hh

theorem out_mono {G : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) (v : V) :
    out G B v ⊆ out G A v := by
  intro w hw
  obtain ⟨_,hw⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ _,hw.1,fun ha => hw.2 (h ha)⟩

theorem out_inter_subset (G : SimpleGraph V) (A C : Finset V) (v : V) :
    out G (A ∩ C) v ⊆ out G A v ∪ out G C v := by
  classical
  intro w hw
  have hh := (mem_filter.mp hw).2
  by_cases hA : w ∈ A
  · exact mem_union.mpr (Or.inr (mem_filter.mpr
      ⟨mem_univ _,hh.1,fun hC => hh.2 (mem_inter.mpr ⟨hA,hC⟩)⟩))
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hh.1,hA⟩))

theorem holes_shrink_subset (A B C D : Finset V) :
    holes (A ∩ C) (B ∪ D) ⊆ holes A B ∪ holes C D := by
  intro v hv
  simp only [holes,mem_compl,mem_union,mem_inter] at hv ⊢
  tauto

theorem inter_card_lower (G : SimpleGraph V) (A C : Finset V) (v : V)
    (d b : ℕ) (hDeg : d ≤ vertexDegree G v)
    (ha : (out G A v).card ≤ b) (hc : (out G C v).card ≤ b) :
    d ≤ (A ∩ C).card + 2*b := by
  classical
  have hs : (univ.filter (G.Adj v)) ⊆
      (A ∩ C) ∪ (out G A v ∪ out G C v) := by
    intro w hw
    have hAdj := (mem_filter.mp hw).2
    by_cases hA : w ∈ A
    · by_cases hC : w ∈ C
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hA,hC⟩))
      · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
          (mem_filter.mpr ⟨mem_univ _,hAdj,hC⟩))))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
        (mem_filter.mpr ⟨mem_univ _,hAdj,hA⟩))))
  have hCard := card_le_card hs
  have h1 := card_union_le (A ∩ C) (out G A v ∪ out G C v)
  have h2 := card_union_le (out G A v) (out G C v)
  unfold vertexDegree at hDeg
  omega

theorem shrink {G : SimpleGraph V} {b : ℕ} (s t : Separator G b)
    (hMeet : (s.A ∩ t.A).Nonempty) (hMixed : (s.A ∩ t.B).Nonempty)
    (d q : ℕ) (hDeg : ∀ v, d ≤ vertexDegree G v)
    (hGap : q+2*b ≤ d) :
    ∃ u : Separator G (2*b), u.A.card+q ≤ s.A.card := by
  classical
  obtain ⟨w,hw⟩ := hMixed
  have hwA := (mem_inter.mp hw).1
  have hwB := (mem_inter.mp hw).2
  have hMass := inter_card_lower G s.A t.B w d b (hDeg w)
    (s.outA w hwA) (t.outB w hwB)
  have hq : q ≤ (s.A ∩ t.B).card := by omega
  let u : Separator G (2*b) :=
    { A := s.A ∩ t.A
      B := s.B ∪ t.B
      a_nonempty := hMeet
      b_nonempty := by
        obtain ⟨v,hv⟩ := s.b_nonempty
        exact ⟨v,mem_union.mpr (Or.inl hv)⟩
      disjoint := by
        apply disjoint_left.mpr
        intro v ha hb
        rcases mem_union.mp hb with hb|hb
        · exact disjoint_left.mp s.disjoint (mem_inter.mp ha).1 hb
        · exact disjoint_left.mp t.disjoint (mem_inter.mp ha).2 hb
      hole_bound := by
        have hh := card_le_card (holes_shrink_subset s.A s.B t.A t.B)
        have hu := card_union_le (holes s.A s.B) (holes t.A t.B)
        have hs := s.hole_bound
        have ht := t.hole_bound
        omega
      outA := by
        intro v hv
        have hh := card_le_card (out_inter_subset G s.A t.A v)
        have hu := card_union_le (out G s.A v) (out G t.A v)
        have hs := s.outA v (mem_inter.mp hv).1
        have ht := t.outA v (mem_inter.mp hv).2
        omega
      outB := by
        intro v hv
        rcases mem_union.mp hv with hv|hv
        · have hh := card_le_card (out_mono (G := G)
            (subset_union_left : s.B ⊆ s.B ∪ t.B) v)
          have hs := s.outB v hv
          omega
        · have hh := card_le_card (out_mono (G := G)
            (subset_union_right : t.B ⊆ s.B ∪ t.B) v)
          have ht := t.outB v hv
          omega }
  have hDis : Disjoint (s.A ∩ t.A) (s.A ∩ t.B) := by
    apply disjoint_left.mpr
    intro v ha hb
    exact disjoint_left.mp t.disjoint (mem_inter.mp ha).2 (mem_inter.mp hb).2
  have hs : (s.A ∩ t.A) ∪ (s.A ∩ t.B) ⊆ s.A :=
    union_subset inter_subset_left inter_subset_left
  have hc := card_le_card hs
  rw [card_union_of_disjoint hDis] at hc
  refine ⟨u,?_⟩
  change (s.A ∩ t.A).card+q ≤ s.A.card
  omega

theorem hit_of_large_into (G : SimpleGraph V) (e : Equiv.Perm V)
    (he : IsAut G e) (x : V) (A T : Finset V) (b : ℕ)
    (hIn : b < (into G T x).card) (hOut : (out G A (e x)).card ≤ b) :
    (A ∩ transport e T).Nonempty := by
  classical
  by_contra hNone
  have hSub : transport e (into G T x) ⊆ out G A (e x) := by
    intro v hv
    have hh := mem_filter.mp ((mem_transport e (into G T x) v).mp hv)
    have hAdj : G.Adj (e x) v := by
      have h := (he x (e.symm v)).mpr hh.2
      simpa using h
    have hn : v ∉ A := by
      intro ha
      exact hNone ⟨v,mem_inter.mpr ⟨ha,(mem_transport e T v).mpr hh.1⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,hAdj,hn⟩
  have hCard := card_le_card hSub
  rw [transport_card] at hCard
  omega

def Mixed {G : SimpleGraph V} {b : ℕ} (s : Separator G b) : Prop :=
  ∃ e : Equiv.Perm V, IsAut G e ∧
    (s.A ∩ transport e s.A).Nonempty ∧ (s.A ∩ transport e s.B).Nonempty

theorem hole_small_side {G : SimpleGraph V} {b : ℕ} (s : Separator G b)
    (hG : Transitive G) (hMix : ¬ Mixed s) (u : V) :
    (into G s.A u).card ≤ b ∨ (into G s.B u).card ≤ b := by
  by_contra! hn
  obtain ⟨a,ha⟩ := s.a_nonempty
  obtain ⟨e,he,hea⟩ := hG u a
  have hOut : (out G s.A (e u)).card ≤ b := by
    rw [hea]
    exact s.outA a ha
  exact hMix ⟨e,he,hit_of_large_into G e he u s.A s.A b hn.1 hOut,
    hit_of_large_into G e he u s.A s.B b hn.2 hOut⟩

theorem finish_cut {G : SimpleGraph V} {b : ℕ} (s : Separator G b)
    (hG : Transitive G) (hMix : ¬ Mixed s) :
    ∃ c : V → Bool, LowCut G (2*b) c ∧ ∃ x y, c x ≠ c y := by
  classical
  let U := holes s.A s.B
  let A' := s.A ∪ U.filter (fun u => (into G s.B u).card ≤ b)
  let c : V → Bool := fun v => decide (v ∈ A')
  have hA : ∀ v ∈ s.A, v ∈ A' := fun v hv => mem_union.mpr (Or.inl hv)
  have hB : ∀ v ∈ s.B, v ∉ A' := by
    intro v hv h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp s.disjoint h hv
    · have hu : v ∈ U := (mem_filter.mp h).1
      exact (mem_compl.mp hu) (mem_union.mpr (Or.inr hv))
  have hU : ∀ v, v ∉ s.A → v ∉ s.B → v ∈ U := by
    intro v ha hb
    exact mem_compl.mpr (fun h => (mem_union.mp h).elim ha hb)
  have hLabelEq (v w : V) (hv : v ∈ A' ↔ w ∈ A') : c v = c w := by
    simp [c,hv]
  refine ⟨c,?_,?_⟩
  · intro v
    unfold crossDegree
    by_cases ha : v ∈ s.A
    · have hSub : crossSet G c v ⊆ out G s.A v := by
        intro w hw
        have hh := (mem_filter.mp hw).2
        exact mem_filter.mpr ⟨mem_univ _,hh.1,fun hwA =>
          hh.2 (hLabelEq v w ⟨fun _ => hA w hwA,fun _ => hA v ha⟩)⟩
      have hh := card_le_card hSub
      have hOut := s.outA v ha
      omega
    · by_cases hb : v ∈ s.B
      · have hSub : crossSet G c v ⊆ out G s.B v := by
          intro w hw
          have hh := (mem_filter.mp hw).2
          exact mem_filter.mpr ⟨mem_univ _,hh.1,fun hwB =>
            hh.2 (hLabelEq v w ⟨fun h => False.elim (hB v hb h),
              fun h => False.elim (hB w hwB h)⟩)⟩
        have hh := card_le_card hSub
        have hOut := s.outB v hb
        omega
      · have hvU := hU v ha hb
        by_cases hIn : (into G s.B v).card ≤ b
        · have hv' : v ∈ A' := mem_union.mpr (Or.inr (mem_filter.mpr ⟨hvU,hIn⟩))
          have hSub : crossSet G c v ⊆ into G s.B v ∪ U := by
            intro w hw
            have hh := (mem_filter.mp hw).2
            by_cases hwA : w ∈ s.A
            · exact False.elim (hh.2 (hLabelEq v w ⟨fun _ => hA w hwA,fun _ => hv'⟩))
            · by_cases hwB : w ∈ s.B
              · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hwB,hh.1⟩))
              · exact mem_union.mpr (Or.inr (hU w hwA hwB))
          have hc := card_le_card hSub
          have hu := card_union_le (into G s.B v) U
          have hbnd : U.card ≤ b := s.hole_bound
          omega
        · have hInA : (into G s.A v).card ≤ b :=
            (hole_small_side s hG hMix v).resolve_right hIn
          have hv' : v ∉ A' := by
            intro h
            rcases mem_union.mp h with h|h
            · exact ha h
            · exact hIn (mem_filter.mp h).2
          have hSub : crossSet G c v ⊆ into G s.A v ∪ U := by
            intro w hw
            have hh := (mem_filter.mp hw).2
            by_cases hwA : w ∈ s.A
            · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hwA,hh.1⟩))
            · by_cases hwB : w ∈ s.B
              · exact False.elim (hh.2 (hLabelEq v w
                  ⟨fun h => False.elim (hv' h),fun h => False.elim (hB w hwB h)⟩))
              · exact mem_union.mpr (Or.inr (hU w hwA hwB))
          have hc := card_le_card hSub
          have hu := card_union_le (into G s.A v) U
          have hbnd : U.card ≤ b := s.hole_bound
          omega
  · obtain ⟨x,hx⟩ := s.a_nonempty
    obtain ⟨y,hy⟩ := s.b_nonempty
    refine ⟨x,y,?_⟩
    simp [c,hA x hx,hB y hy]

theorem force_cut (G : SimpleGraph V) (hG : Transitive G)
    (d q l : ℕ) (hDeg : ∀ v, d ≤ vertexDegree G v)
    (hGap : q+l ≤ d) :
    ∀ K b : ℕ, ∀ s : Separator G b,
      s.A.card < (K+1)*q → 2^(K+1)*b ≤ l →
      ∃ c : V → Bool, LowCut G l c ∧ ∃ x y, c x ≠ c y := by
  intro K
  induction K with
  | zero =>
    intro b s hSize hBud
    have hTwo : 2*b ≤ l := by simpa using hBud
    by_cases hMix : Mixed s
    · obtain ⟨e,he,hMeet,hMixed⟩ := hMix
      obtain ⟨t,ht⟩ := shrink s (s.map e he) hMeet hMixed d q hDeg (by omega)
      simp at hSize
      omega
    · obtain ⟨c,hc,hNot⟩ := finish_cut s hG hMix
      exact ⟨c,fun v => (hc v).trans hTwo,hNot⟩
  | succ K ih =>
    intro b s hSize hBud
    have hPow : 2 ≤ 2^(K+1+1) := by
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^(K+1) := by positivity
      omega
    have hTwo := (Nat.mul_le_mul_right b hPow).trans hBud
    by_cases hMix : Mixed s
    · obtain ⟨e,he,hMeet,hMixed⟩ := hMix
      obtain ⟨t,ht⟩ := shrink s (s.map e he) hMeet hMixed d q hDeg (by omega)
      have hSize' : t.A.card < (K+1)*q := by
        change s.A.card < ((K+1)+1)*q at hSize
        rw [Nat.add_mul,one_mul] at hSize
        omega
      have hBud' : 2^(K+1)*(2*b) ≤ l := by
        rw [← Nat.mul_assoc,← pow_succ]
        exact hBud
      exact ih (2*b) t hSize' hBud'
    · obtain ⟨c,hc,hNot⟩ := finish_cut s hG hMix
      exact ⟨c,fun v => (hc v).trans hTwo,hNot⟩

noncomputable def from_iron_failure (G : SimpleGraph V) (b : ℕ)
    (c : V → Bool) (U : Finset V) (hU : U.card ≤ b)
    (hA : ∃ a, a ∉ U ∧ c a = false)
    (hB : ∃ a, a ∉ U ∧ c a = true)
    (hCross : ∀ v, v ∉ U → (survivingCross G c U v).card ≤ b) :
    Separator G (2*b) where
  A := univ.filter fun v => v ∉ U ∧ c v = false
  B := univ.filter fun v => v ∉ U ∧ c v = true
  a_nonempty := by
    obtain ⟨a,ha,hc⟩ := hA
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha,hc⟩⟩
  b_nonempty := by
    obtain ⟨a,ha,hc⟩ := hB
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha,hc⟩⟩
  disjoint := by
    apply disjoint_left.mpr
    intro v hv hw
    have h1 := (mem_filter.mp hv).2.2
    have h2 := (mem_filter.mp hw).2.2
    simp [h1] at h2
  hole_bound := by
    have hSub : holes (univ.filter fun v => v ∉ U ∧ c v = false)
        (univ.filter fun v => v ∉ U ∧ c v = true) ⊆ U := by
      intro v hv
      by_contra hn
      apply (mem_compl.mp hv)
      cases hc : c v
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hn,hc⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hn,hc⟩))
    have h := card_le_card hSub
    omega
  outA := by
    intro v hv
    have hv' := (mem_filter.mp hv).2
    have hSub : out G (univ.filter fun w => w ∉ U ∧ c w = false) v ⊆
        survivingCross G c U v ∪ U := by
      intro w hw
      have hh := (mem_filter.mp hw).2
      by_cases hu : w ∈ U
      · exact mem_union.mpr (Or.inr hu)
      · apply mem_union.mpr
        left
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _,hh.1,?_⟩,hu⟩
        intro he
        exact hh.2 (mem_filter.mpr ⟨mem_univ _,hu,he.symm.trans hv'.2⟩)
    have h := card_le_card hSub
    have h1 := card_union_le (survivingCross G c U v) U
    have h2 := hCross v hv'.1
    omega
  outB := by
    intro v hv
    have hv' := (mem_filter.mp hv).2
    have hSub : out G (univ.filter fun w => w ∉ U ∧ c w = true) v ⊆
        survivingCross G c U v ∪ U := by
      intro w hw
      have hh := (mem_filter.mp hw).2
      by_cases hu : w ∈ U
      · exact mem_union.mpr (Or.inr hu)
      · apply mem_union.mpr
        left
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _,hh.1,?_⟩,hu⟩
        intro he
        exact hh.2 (mem_filter.mpr ⟨mem_univ _,hu,he.symm.trans hv'.2⟩)
    have h := card_le_card hSub
    have h1 := card_union_le (survivingCross G c U v) U
    have h2 := hCross v hv'.1
    omega

theorem iron_of_edge_resilient (G : SimpleGraph V)
    (hG : Transitive G) (d q l b K : ℕ)
    (hDeg : ∀ v, d ≤ vertexDegree G v)
    (hGap : q+l ≤ d) (hSize : Fintype.card V < (K+1)*q)
    (hBudget : 2^(K+1)*(2*b) ≤ l)
    (hRes : EdgeResilient G l) : IsIron G (b : ℝ) := by
  classical
  intro c U hU hA hB
  by_contra hNone
  have hUnat : U.card ≤ b := by exact_mod_cast hU
  have hCross : ∀ v, v ∉ U → (survivingCross G c U v).card ≤ b := by
    intro v hv
    by_contra! h
    have hr : (b:ℝ) < ((survivingCross G c U v).card:ℝ) := by exact_mod_cast h
    exact hNone ⟨v,hv,hr⟩
  let s := from_iron_failure G b c U hUnat hA hB hCross
  have hs : s.A.card < (K+1)*q := (card_le_univ s.A).trans_lt hSize
  obtain ⟨cut,hCut,x,y,hNe⟩ := force_cut G hG d q l hDeg hGap K (2*b) s hs hBudget
  exact hNe (hRes cut hCut x y)

end DenseLovasz.IronUpgrade

end

-- From DenseLovasz.CellBridge
section

namespace DenseLovasz.CellBridge
open Finset Islands Refinement IslandStep GlobalIslands IronUpgrade IronCut
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable def cellGraph (G : SimpleGraph V) (P : Setoid V) (x : V) :
    SimpleGraph (cell P x) where
  Adj v w := G.Adj v.val w.val
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := G.irrefl h

theorem cell_relation (P : Setoid V) (x : V) (a b : cell P x) :
    P.r a.val b.val :=
  P.iseqv.trans (P.iseqv.symm ((mem_cell P x a.val).mp a.property))
    ((mem_cell P x b.val).mp b.property)

theorem automorphism_preserves_cell (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (x : V) (e : Equiv.Perm V) (he : IsAut G e)
    (a : cell P x) (ha : e a.val ∈ cell P x) (v : V) :
    v ∈ cell P x ↔ e v ∈ cell P x := by
  have hxa := (mem_cell P x a.val).mp a.property
  have hxea := (mem_cell P x (e a.val)).mp ha
  simp only [mem_cell]
  constructor
  · intro hxv
    have hav := P.iseqv.trans (P.iseqv.symm hxa) hxv
    exact P.iseqv.trans hxea ((hP e he a.val v).mpr hav)
  · intro hxev
    have heav := P.iseqv.trans (P.iseqv.symm hxea) hxev
    exact P.iseqv.trans hxa ((hP e he a.val v).mp heav)

noncomputable def restrictPerm (P : Setoid V) (x : V) (e : Equiv.Perm V)
    (h : ∀ v, v ∈ cell P x ↔ e v ∈ cell P x) :
    Equiv.Perm (cell P x) where
  toFun v := ⟨e v.val,(h v.val).mp v.property⟩
  invFun v := ⟨e.symm v.val,(h (e.symm v.val)).mpr (by simpa using v.property)⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)

theorem cell_transitive (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (hG : Transitive G) (x : V) :
    Transitive (cellGraph G P x) := by
  classical
  intro a b
  obtain ⟨e,he,hab⟩ := hG a.val b.val
  have ha : e a.val ∈ cell P x := by rw [hab]; exact b.property
  let f := restrictPerm P x e (automorphism_preserves_cell G P hP x e he a ha)
  refine ⟨f,?_,?_⟩
  · intro v w
    exact he v.val w.val
  · exact Subtype.ext hab

theorem cell_degree (G : SimpleGraph V) (P : Setoid V) (x : V)
    (a : cell P x) :
    vertexDegree (cellGraph G P x) a = vertexDegree (inside G P) a.val := by
  classical
  unfold vertexDegree
  apply card_bij (fun w _ => w.val)
  · intro w hw
    have hadj := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,hadj,cell_relation P x a w⟩
  · intro v _ w _ h
    exact Subtype.ext h
  · intro w hw
    have hh := (mem_filter.mp hw).2
    have hw' : w ∈ cell P x := (mem_cell P x w).mpr
      (P.iseqv.trans ((mem_cell P x a.val).mp a.property) hh.2)
    exact ⟨⟨w,hw'⟩,mem_filter.mpr ⟨mem_univ _,hh.1⟩,rfl⟩

noncomputable def extendCut (P : Setoid V) (x : V)
    (c : cell P x → Bool) (v : V) : Bool :=
  if h : v ∈ cell P x then c ⟨v,h⟩ else false

theorem extendCut_inside (P : Setoid V) (x : V) (c : cell P x → Bool)
    (a : cell P x) : extendCut P x c a.val = c a := by
  simp [extendCut,a.property]

theorem extendCut_outside (P : Setoid V) (x : V) (c : cell P x → Bool)
    {v : V} (hv : v ∉ cell P x) : extendCut P x c v = false := by
  simp [extendCut,hv]

theorem cross_extend_inside (G : SimpleGraph V) (P : Setoid V) (x : V)
    (c : cell P x → Bool) (a : cell P x) :
    crossDegree (cellGraph G P x) c a =
      crossDegree (inside G P) (extendCut P x c) a.val := by
  classical
  unfold crossDegree crossSet
  apply card_bij (fun w _ => w.val)
  · intro w hw
    have hh := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,⟨hh.1,cell_relation P x a w⟩,?_⟩
    rw [extendCut_inside,extendCut_inside]
    exact hh.2
  · intro v _ w _ h
    exact Subtype.ext h
  · intro w hw
    have hh := (mem_filter.mp hw).2
    have hw' : w ∈ cell P x := (mem_cell P x w).mpr
      (P.iseqv.trans ((mem_cell P x a.val).mp a.property) hh.1.2)
    let b : cell P x := ⟨w,hw'⟩
    refine ⟨b,mem_filter.mpr ⟨mem_univ _,hh.1.1,?_⟩,rfl⟩
    have hNe := hh.2
    change extendCut P x c a.val ≠ extendCut P x c b.val at hNe
    rw [extendCut_inside,extendCut_inside] at hNe
    exact hNe

theorem cross_extend_outside (G : SimpleGraph V) (P : Setoid V) (x : V)
    (c : cell P x → Bool) {v : V} (hv : v ∉ cell P x) :
    crossDegree (inside G P) (extendCut P x c) v = 0 := by
  classical
  have hEmpty : crossSet (inside G P) (extendCut P x c) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh := (mem_filter.mp hw).2
    have hw' : w ∉ cell P x := by
      intro hwIn
      apply hv
      apply (mem_cell P x v).mpr
      exact P.iseqv.trans ((mem_cell P x w).mp hwIn) (P.iseqv.symm hh.1.2)
    exact hh.2 (by rw [extendCut_outside P x c hv,extendCut_outside P x c hw'])
  simp [crossDegree,hEmpty]

theorem cell_edge_resilient (G : SimpleGraph V) (P : Setoid V) (l : ℕ)
    (hStable : Stable G P l) (x : V) :
    EdgeResilient (cellGraph G P x) l := by
  classical
  intro c hc a b
  let C := extendCut P x c
  have hLow : LowCut (inside G P) l C := by
    intro v
    by_cases hv : v ∈ cell P x
    · let w : cell P x := ⟨v,hv⟩
      have he := cross_extend_inside G P x c w
      change crossDegree (inside G P) C w.val ≤ l
      rw [← he]
      exact hc w
    · change crossDegree (inside G P) (extendCut P x c) v ≤ l
      rw [cross_extend_outside G P x c hv]
      exact Nat.zero_le _
  have hSame := hStable a.val b.val (cell_relation P x a b)
  change SameIsland (inside G P) l a.val b.val at hSame
  have he := hSame C hLow
  change extendCut P x c a.val = extendCut P x c b.val at he
  simpa only [extendCut_inside] using he

theorem exists_iron_partition (G : SimpleGraph V) [Nonempty V]
    (l R d0 D M q b K : ℕ)
    (hG : Transitive G) (hR : 1 ≤ R)
    (hDeg : ∀ v, d0 ≤ vertexDegree G v)
    (hReserve : D+(R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (hCap : Fintype.card V < (R+1)*M)
    (hGap : q+l ≤ D)
    (hSize : Fintype.card V < (K+1)*q)
    (hBudget : 2^(K+1)*(2*b) ≤ l) :
    ∃ s : Admissible G l R d0, Stable G s.P l ∧
      ∀ x : V,
        Transitive (cellGraph G s.P x) ∧
        (∀ v, D ≤ vertexDegree (cellGraph G s.P x) v) ∧
        IsIron (cellGraph G s.P x) (b : ℝ) := by
  classical
  obtain ⟨s,hs⟩ := exists_stable G l R d0 D M hG hR hDeg hReserve hScale hCap
  refine ⟨s,hs,?_⟩
  intro x
  have hTr := cell_transitive G s.P s.invariant hG x
  have hD : ∀ v, D ≤ vertexDegree (cellGraph G s.P x) v := by
    intro v
    rw [cell_degree]
    have hLoss : ((blocks s.P).card-1)*l ≤ (R-1)*l :=
      Nat.mul_le_mul_right l (Nat.sub_le_sub_right s.count 1)
    have hb := s.budget v.val
    omega
  have hLocal : Fintype.card (cell s.P x) < (K+1)*q := by
    rw [Fintype.card_coe]
    exact (card_le_univ (cell s.P x)).trans_lt hSize
  exact ⟨hTr,hD,iron_of_edge_resilient (cellGraph G s.P x)
    hTr D q l b K hD hGap hLocal hBudget (cell_edge_resilient G s.P l hs x)⟩

end DenseLovasz.CellBridge

end

-- From DenseLovasz.Parameters
section

namespace DenseLovasz.Parameters
open Finset Islands Refinement GlobalIslands CellBridge IronCut
open scoped Classical

def scale (k : ℕ) : ℕ := 128*k^3
def ironScale (k : ℕ) : ℕ := 2^(8*k+2)
def threshold (k : ℕ) : ℕ := scale k*(2*ironScale k)

theorem division_bounds (n a : ℕ) (ha : 0 < a) :
    a*(n/a) ≤ n ∧ n < a*(n/a+1) := by
  have hd := Nat.mod_add_div n a
  have hm := Nat.mod_lt n ha
  constructor
  · omega
  · rw [Nat.mul_add,Nat.mul_one]
    omega

structure Params (n k : ℕ) where
  l : ℕ
  R : ℕ
  d0 : ℕ
  D : ℕ
  M : ℕ
  q : ℕ
  b : ℕ
  K : ℕ
  count : R = 16*k^2
  posR : 1 ≤ R
  sourceDegree : k*d0 ≤ n
  reserve : D+(R-1)*l ≤ d0
  codegree : (M+2*l)*n ≤ D*D
  cap : n < (R+1)*M
  gap : q+l ≤ D
  size : n < (K+1)*q
  budget : 2^(K+1)*(2*b) ≤ l
  degreeLinear : n ≤ 3*k*D
  ironLinear : n ≤ (384*k^3*ironScale k)*b
  positiveIron : 0 < b

theorem exists_params (n k : ℕ) (hk : 2 ≤ k) (hn : threshold k ≤ n) :
    Nonempty (Params n k) := by
  let a := scale k
  let p := ironScale k
  let m := n/a
  let b := m/p
  have hkPos : 0 < k := by omega
  have ha : 0 < a := by dsimp [a,scale]; positivity
  have hp : 0 < p := by dsimp [p,ironScale]; positivity
  have haEq : a = 128*k^3 := rfl
  have hpEq : p = 2^(8*k+2) := rfl
  obtain ⟨hLow,hHigh⟩ := division_bounds n a ha
  change a*m ≤ n at hLow
  change n < a*(m+1) at hHigh
  change a*(2*p) ≤ n at hn
  have hm : 2*p ≤ m := by
    by_contra! h
    have h' : m+1 ≤ 2*p := by omega
    have hMul := Nat.mul_le_mul_left a h'
    omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hbLow,hbHigh⟩ := division_bounds m p hp
  change p*b ≤ m at hbLow
  change m < p*(b+1) at hbHigh
  have hbPos : 0 < b := by
    by_cases hz : b = 0
    · rw [hz,zero_add,Nat.mul_one] at hbHigh
      omega
    · exact Nat.pos_of_ne_zero hz
  have h192 : n < 192*k^3*m := by
    have hMul := Nat.mul_le_mul_right (k^3)
      (show 128*(m+1) ≤ 192*m by omega)
    calc
      n < a*(m+1) := hHigh
      _ = (128*(m+1))*k^3 := by rw [haEq]; ring
      _ ≤ (192*m)*k^3 := hMul
      _ = 192*k^3*m := by ring
  have hk2 : 1 ≤ k^2 := by
    have h : 0 < k^2 := by positivity
    omega
  have hk3 : 0 < k^3 := by positivity
  refine ⟨{ l := m
            R := 16*k^2
            d0 := 128*k^2*m
            D := 64*k^2*m
            M := 16*k*m
            q := 32*k^2*m
            b := b
            K := 8*k
            count := rfl
            posR := by omega
            sourceDegree := ?_
            reserve := ?_
            codegree := ?_
            cap := ?_
            gap := ?_
            size := ?_
            budget := ?_
            degreeLinear := ?_
            ironLinear := ?_
            positiveIron := hbPos }⟩
  · calc
      k*(128*k^2*m) = a*m := by rw [haEq]; ring
      _ ≤ n := hLow
  · have hMul := Nat.mul_le_mul_right m (Nat.sub_le (16*k^2) 1)
    calc
      64*k^2*m+(16*k^2-1)*m ≤ 64*k^2*m+(16*k^2)*m :=
        Nat.add_le_add_left hMul _
      _ = 80*k^2*m := by ring
      _ ≤ 128*k^2*m := by
        have h := Nat.mul_le_mul_right (k^2*m) (show 80 ≤ 128 by norm_num)
        simpa only [Nat.mul_assoc] using h
  · have hM : 16*k*m+2*m ≤ 17*k*m := by
      calc
        _ = (16*k+2)*m := by ring
        _ ≤ (17*k)*m := Nat.mul_le_mul_right m (by omega)
        _ = _ := rfl
    calc
      _ ≤ (17*k*m)*(192*k^3*m) :=
        Nat.mul_le_mul hM h192.le
      _ = 3264*(k^2*m)^2 := by ring
      _ ≤ 4096*(k^2*m)^2 := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  · calc
      n < 192*k^3*m := h192
      _ ≤ 256*k^3*m := by
        have h := Nat.mul_le_mul_right (k^3*m) (show 192 ≤ 256 by norm_num)
        simpa only [Nat.mul_assoc] using h
      _ ≤ (16*k^2+1)*(16*k*m) := by
        have h := Nat.mul_le_mul_right (16*k*m) (show 16*k^2 ≤ 16*k^2+1 by omega)
        calc
          _ = (16*k^2)*(16*k*m) := by ring
          _ ≤ _ := h
  · calc
      32*k^2*m+m ≤ 32*k^2*m+k^2*m :=
        Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right m hk2) _
      _ = 33*k^2*m := by ring
      _ ≤ 64*k^2*m := by
        have h := Nat.mul_le_mul_right (k^2*m) (show 33 ≤ 64 by norm_num)
        simpa only [Nat.mul_assoc] using h
  · calc
      n < 192*k^3*m := h192
      _ ≤ 256*k^3*m := by
        have h := Nat.mul_le_mul_right (k^3*m) (show 192 ≤ 256 by norm_num)
        simpa only [Nat.mul_assoc] using h
      _ ≤ (8*k+1)*(32*k^2*m) := by
        have h := Nat.mul_le_mul_right (32*k^2*m) (show 8*k ≤ 8*k+1 by omega)
        calc
          _ = (8*k)*(32*k^2*m) := by ring
          _ ≤ _ := h
  · calc
      2^(8*k+1)*(2*b) = p*b := by rw [hpEq,pow_succ]; ring
      _ ≤ m := hbLow
  · calc
      n ≤ 192*k^3*m := h192.le
      _ = 3*k*(64*k^2*m) := by ring
  · have hmBound : m ≤ 2*p*b := by
      have h' : b+1 ≤ 2*b := by omega
      have hMul := Nat.mul_le_mul_left p h'
      have hEq : p*(2*b) = 2*p*b := by ring
      omega
    calc
      n ≤ 192*k^3*m := h192.le
      _ ≤ (192*k^3)*(2*p*b) := by
        exact Nat.mul_le_mul_left (192*k^3) hmBound
      _ = (384*k^3*ironScale k)*b := by change _ = (384*k^3*p)*b; ring

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem eventual_iron_partition (G : SimpleGraph V) [Nonempty V]
    (k : ℕ) (hk : 2 ≤ k) (hG : Transitive G)
    (hn : threshold k ≤ Fintype.card V)
    (hDense : ∀ v, Fintype.card V ≤ k*vertexDegree G v) :
    ∃ (P : Setoid V) (b : ℕ),
      Invariant G P ∧ (blocks P).card ≤ 16*k^2 ∧
      0 < b ∧ Fintype.card V ≤ (384*k^3*ironScale k)*b ∧
      ∀ x : V, Transitive (cellGraph G P x) ∧
        (∀ v, Fintype.card V ≤ 3*k*vertexDegree (cellGraph G P x) v) ∧
        IsIron (cellGraph G P x) (b : ℝ) := by
  classical
  obtain ⟨p⟩ := exists_params (Fintype.card V) k hk hn
  have hDeg : ∀ v, p.d0 ≤ vertexDegree G v := by
    intro v
    have h := p.sourceDegree.trans (hDense v)
    by_contra! hnot
    have hm := Nat.mul_le_mul_left k (show vertexDegree G v+1 ≤ p.d0 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega
  obtain ⟨s,_,hs⟩ := exists_iron_partition G p.l p.R p.d0 p.D p.M p.q p.b p.K
    hG p.posR hDeg p.reserve p.codegree p.cap p.gap p.size p.budget
  refine ⟨s.P,p.b,s.invariant,?_,p.positiveIron,p.ironLinear,?_⟩
  · exact s.count.trans_eq p.count
  · intro x
    obtain ⟨hTr,hMin,hIron⟩ := hs x
    refine ⟨hTr,?_,hIron⟩
    intro v
    exact p.degreeLinear.trans (Nat.mul_le_mul_left (3*k) (hMin v))

end DenseLovasz.Parameters

end

-- From DenseLovasz.Incidence
section

namespace DenseLovasz.Incidence
open Finset Islands IronCut
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def bit (G : SimpleGraph V) (x y : V) : ℝ :=
  if G.Adj x y then 1 else 0

noncomputable def rect (G : SimpleGraph V) (S T : Finset V) (x y : V) : ℝ :=
  if x ∈ S ∧ y ∈ T then bit G x y else 0

noncomputable def mass (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  ∑ x : V, ∑ y : V, rect G S T x y

noncomputable def localCount (G : SimpleGraph V) (S : Finset V) (x : V) : ℝ :=
  ((S.filter (G.Adj x)).card : ℝ)

theorem bit_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ bit G x y := by
  unfold bit
  split <;> norm_num

theorem bit_symm (G : SimpleGraph V) (x y : V) :
    bit G x y = bit G y x := by
  simp [bit,G.adj_comm x y]

theorem sum_bit (G : SimpleGraph V) (S : Finset V) (x : V) :
    (∑ y ∈ S, bit G x y) = localCount G S x := by
  simp only [bit,localCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem mass_eq_sum (G : SimpleGraph V) (S T : Finset V) :
    mass G S T = ∑ x ∈ S, localCount G T x := by
  classical
  unfold mass
  have h (x : V) : (∑ y : V, rect G S T x y) =
      if x ∈ S then localCount G T x else 0 := by
    by_cases hx : x ∈ S
    · simp only [rect,hx,true_and,if_true,← sum_filter,sum_bit]
      have hT : (univ.filter fun y => y ∈ T) = T := by
        ext y
        simp only [mem_filter,mem_univ,true_and]
      rw [hT]
    · simp [rect,hx]
  simp_rw [h]
  rw [← sum_filter]
  simp

theorem mass_comm (G : SimpleGraph V) (S T : Finset V) :
    mass G S T = mass G T S := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp [rect,bit_symm G x y,and_comm]

theorem localCount_le (G : SimpleGraph V) (S : Finset V) (x : V) :
    localCount G S x ≤ (S.card : ℝ) := by
  unfold localCount
  exact_mod_cast card_le_card (filter_subset (G.Adj x) S)

theorem mass_le_product (G : SimpleGraph V) (S T : Finset V) :
    mass G S T ≤ (S.card : ℝ)*(T.card : ℝ) := by
  rw [mass_eq_sum]
  calc
    _ ≤ ∑ _x ∈ S, (T.card : ℝ) :=
      sum_le_sum fun x _ => localCount_le G T x
    _ = _ := by simp

theorem mass_compl (G : SimpleGraph V) (S T : Finset V) :
    mass G S T + mass G S Tᶜ = mass G S univ := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [rect,hx,hy]

theorem mass_regular (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, vertexDegree G x = d) (S : Finset V) :
    mass G S univ = (S.card : ℝ)*d := by
  rw [mass_eq_sum]
  have h (x : V) : localCount G univ x = (d : ℝ) := by
    change (vertexDegree G x : ℝ) = (d : ℝ)
    exact_mod_cast hreg x
  simp [h]

theorem mass_small_non_neighbours (G : SimpleGraph V) (S T : Finset V)
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ v ∈ T, localCount G S v ≤ a) :
    mass G S T ≤ a*(Fintype.card V : ℝ) := by
  rw [mass_comm G S T,mass_eq_sum]
  calc
    _ ≤ ∑ _v ∈ T,a := sum_le_sum h
    _ = (T.card : ℝ)*a := by simp
    _ ≤ _ := by
      have hc : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
      simpa only [mul_comm a] using mul_le_mul_of_nonneg_right hc ha

noncomputable def cutLabel (S : Finset V) (x : V) : Bool := decide (x ∈ S)

theorem side_cutLabel_true (S : Finset V) : side (cutLabel S) true = S := by
  ext x
  simp [side,cutLabel]

theorem side_cutLabel_false (S : Finset V) : side (cutLabel S) false = Sᶜ := by
  ext x
  simp [side,cutLabel]

theorem cutMass_eq (G : SimpleGraph V) (c : V → Bool) :
    cutMass G c = ∑ x : V, ∑ y : V, if c x ≠ c y then bit G x y else 0 := by
  unfold cutMass crossDegree crossSet
  apply sum_congr rfl
  intro x _
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_congr rfl
  intro y _
  by_cases ha : G.Adj x y <;> by_cases hc : c x ≠ c y <;> simp [bit,ha,hc]

theorem cutMass_set (G : SimpleGraph V) (S : Finset V) :
    cutMass G (cutLabel S) = 2*mass G S Sᶜ := by
  rw [cutMass_eq]
  have h (x y : V) : (if cutLabel S x ≠ cutLabel S y then bit G x y else 0) =
      rect G S Sᶜ x y + rect G Sᶜ S x y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [rect,cutLabel,hx,hy]
  simp_rw [h,sum_add_distrib]
  change mass G S Sᶜ + mass G Sᶜ S = _
  rw [mass_comm G Sᶜ S]
  ring

noncomputable def internalMass (G : SimpleGraph V) (c : V → Bool) : ℝ :=
  ∑ x : V, ∑ y : V, if c x = c y then bit G x y else 0

theorem internalMass_set (G : SimpleGraph V) (S : Finset V) :
    internalMass G (cutLabel S) = mass G S S + mass G Sᶜ Sᶜ := by
  unfold internalMass mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [rect,cutLabel,hx,hy]

theorem diagonal_cut_bounds (G : SimpleGraph V) (S R : Finset V) :
    mass G (S∩R) (S∩R)ᶜ ≤ mass G S Rᶜ + mass G R Sᶜ ∧
    mass G (S∪R)ᶜ (S∪R) ≤ mass G Rᶜ S + mass G Sᶜ R := by
  classical
  unfold mass
  constructor <;> rw [← sum_add_distrib] <;> apply sum_le_sum <;> intro x _ <;>
    rw [← sum_add_distrib] <;> apply sum_le_sum <;> intro y _ <;>
    by_cases hxS : x ∈ S <;> by_cases hxR : x ∈ R <;>
    by_cases hyS : y ∈ S <;> by_cases hyR : y ∈ R <;>
    simp [rect,hxS,hxR,hyS,hyR,bit_nonneg G x y]

theorem internal_bound (G : SimpleGraph V) (S R : Finset V) :
    internalMass G (cutLabel S) ≤ mass G S Rᶜ + mass G R Sᶜ +
      2*(mass G (S∩R) univ + mass G (S∪R)ᶜ univ) := by
  classical
  rw [internalMass_set]
  have h (x y : V) : rect G S S x y + rect G Sᶜ Sᶜ x y ≤
      rect G S Rᶜ x y + rect G R Sᶜ x y +
      (rect G (S∩R) univ x y + rect G univ (S∩R) x y +
       rect G (S∪R)ᶜ univ x y + rect G univ (S∪R)ᶜ x y) := by
    by_cases hxS : x ∈ S <;> by_cases hxR : x ∈ R <;>
    by_cases hyS : y ∈ S <;> by_cases hyR : y ∈ R <;>
    simp [rect,hxS,hxR,hyS,hyR] <;> linarith [bit_nonneg G x y]
  have hs : (∑ x : V, ∑ y : V, (rect G S S x y + rect G Sᶜ Sᶜ x y)) ≤
      ∑ x : V, ∑ y : V, (rect G S Rᶜ x y + rect G R Sᶜ x y +
      (rect G (S∩R) univ x y + rect G univ (S∩R) x y +
       rect G (S∪R)ᶜ univ x y + rect G univ (S∪R)ᶜ x y)) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
  simp only [sum_add_distrib] at hs
  change mass G S S + mass G Sᶜ Sᶜ ≤ mass G S Rᶜ + mass G R Sᶜ +
    (mass G (S∩R) univ + mass G univ (S∩R) +
      mass G (S∪R)ᶜ univ + mass G univ (S∪R)ᶜ) at hs
  rw [mass_comm G univ (S∩R),mass_comm G univ (S∪R)ᶜ] at hs
  linarith

end DenseLovasz.Incidence

end

-- From DenseLovasz.RobustTransfer
section

namespace DenseLovasz.RobustTransfer
open Finset Islands IronCut Incidence
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def robustN (G : SimpleGraph V) (nu : ℝ) (S : Finset V) : Finset V :=
  univ.filter fun v => nu*(Fintype.card V : ℝ) ≤ localCount G S v

def Robust (G : SimpleGraph V) (nu tau : ℝ) : Prop :=
  ∀ S : Finset V, tau*(Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-tau)*(Fintype.card V : ℝ) →
    (S.card : ℝ)+nu*(Fintype.card V : ℝ) ≤ ((robustN G nu S).card : ℝ)

def FarBipartite (G : SimpleGraph V) (eta : ℝ) : Prop :=
  ∀ c : V → Bool, eta*(Fintype.card V : ℝ)^2 ≤ internalMass G c

theorem iron_mono (G : SimpleGraph V) (a b : ℝ) (hab : a ≤ b)
    (h : IsIron G b) : IsIron G a := by
  intro c U hU hA hB
  obtain ⟨v,hv,hc⟩ := h c U (hU.trans hab) hA hB
  exact ⟨v,hv,hab.trans_lt hc⟩

theorem card_cast_le (S : Finset V) : (S.card : ℝ) ≤ Fintype.card V := by
  exact_mod_cast card_le_univ S

theorem card_cast_compl (S : Finset V) :
    (S.card : ℝ)+(Sᶜ.card : ℝ) = Fintype.card V := by
  exact_mod_cast card_add_card_compl S

theorem degree_le_order (G : SimpleGraph V) (d : ℕ) (x : V)
    (hreg : ∀ v, vertexDegree G v = d) :
    (d : ℝ) ≤ Fintype.card V := by
  rw [← hreg x]
  exact card_cast_le (univ.filter (G.Adj x))

theorem robust_of_iron_far (G : SimpleGraph V) [Nonempty V]
    (d : ℕ) (hreg : ∀ v, vertexDegree G v = d)
    (kappa eta nu tau t : ℝ)
    (hk : 0 < kappa) (ht : 0 < t) (hn : 0 < nu)
    (htt : t ≤ tau) (htk : t ≤ kappa)
    (hcut : 6*nu < kappa*t/2)
    (hfarPay : 4*t+3*nu < eta)
    (hIron : IsIron G (kappa*(Fintype.card V : ℝ)))
    (hFar : FarBipartite G eta) :
    Robust G nu tau := by
  classical
  intro S hlo hhi
  by_contra! hFail
  let n : ℝ := Fintype.card V
  let R := robustN G nu S
  let X := S∩R
  let W := (S∪R)ᶜ
  have hnPos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have hdn : (d : ℝ) ≤ n := degree_le_order G d (Classical.choice ‹Nonempty V›) hreg
  have hA : mass G S Rᶜ ≤ nu*n^2 := by
    have hLocal : ∀ v ∈ Rᶜ, localCount G S v ≤ nu*n := by
      intro v hv
      apply le_of_lt
      apply lt_of_not_ge
      intro h
      exact (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h := mass_small_non_neighbours G S Rᶜ (nu*n) (by positivity) hLocal
    change mass G S Rᶜ ≤ (nu*n)*n at h
    nlinarith only [h]
  have hEq : mass G R Sᶜ =
      (d : ℝ)*((R.card : ℝ)-(S.card : ℝ)) + mass G S Rᶜ := by
    have h1 := mass_compl G S R
    have h2 := mass_compl G R S
    rw [mass_regular G d hreg,mass_comm G R S] at h2
    rw [mass_regular G d hreg] at h1
    linarith only [h1,h2]
  have hB : mass G R Sᶜ ≤ 2*nu*n^2 := by
    change (R.card : ℝ) < (S.card : ℝ)+nu*n at hFail
    have hm := mul_le_mul_of_nonneg_left
      (show (R.card : ℝ)-(S.card : ℝ) ≤ nu*n by linarith) hd0
    have hm' := mul_le_mul_of_nonneg_right hdn (by positivity : 0 ≤ nu*n)
    nlinarith only [hEq,hA,hm,hm']
  have hCuts := diagonal_cut_bounds G S R
  have hX : cutMass G (cutLabel X) ≤ 6*nu*n^2 := by
    rw [cutMass_set]
    have hh := hCuts.1
    change mass G X Xᶜ ≤ mass G S Rᶜ + mass G R Sᶜ at hh
    linarith only [hh,hA,hB]
  have hW : cutMass G (cutLabel W) ≤ 6*nu*n^2 := by
    rw [cutMass_set]
    have hh := hCuts.2
    rw [mass_comm G Rᶜ S,mass_comm G Sᶜ R] at hh
    simpa only [W,compl_compl] using (show 2*mass G (S∪R)ᶜ (S∪R) ≤ 6*nu*n^2 by linarith only [hh,hA,hB])

  have htPos : 0 < t*n := mul_pos ht hnPos
  have htLe : t*n ≤ kappa*n := mul_le_mul_of_nonneg_right htk hnPos.le
  have hStrict : 6*nu*n^2 < (kappa*n)*(t*n)/2 := by
    have h := mul_lt_mul_of_pos_right hcut (sq_pos_of_pos hnPos)
    nlinarith only [h]
  have hScomp : tau*n ≤ (Sᶜ.card : ℝ) := by
    have h := card_cast_compl S
    change (S.card : ℝ) ≤ (1-tau)*n at hhi
    change (S.card : ℝ)+(Sᶜ.card : ℝ)=n at h
    linarith
  have hXcomp : t*n ≤ (Xᶜ.card : ℝ) := by
    have hSub : Sᶜ ⊆ Xᶜ := by
      intro v hv
      exact mem_compl.mpr fun hx => (mem_compl.mp hv) (mem_inter.mp hx).1
    have hc : (Sᶜ.card : ℝ) ≤ (Xᶜ.card : ℝ) := by exact_mod_cast card_le_card hSub
    exact (mul_le_mul_of_nonneg_right htt hnPos.le).trans (hScomp.trans hc)
  have hWcomp : t*n ≤ (Wᶜ.card : ℝ) := by
    have hSub : S ⊆ Wᶜ := by simp [W,subset_union_left]
    have hc : (S.card : ℝ) ≤ (Wᶜ.card : ℝ) := by exact_mod_cast card_le_card hSub
    exact (mul_le_mul_of_nonneg_right htt hnPos.le).trans (hlo.trans hc)
  have small (T : Finset V) (hcomp : t*n ≤ (Tᶜ.card : ℝ))
      (hcutT : cutMass G (cutLabel T) ≤ 6*nu*n^2) :
      (T.card : ℝ) < t*n := by
    by_contra! hT
    have h := iron_cutMass_lower G (kappa*n) (t*n)
      (mul_pos hk hnPos) htPos htLe hIron (cutLabel T)
      (by rwa [side_cutLabel_false]) (by rwa [side_cutLabel_true])
    exact (not_lt_of_ge (hcutT.trans hStrict.le)) h
  have hsX := small X hXcomp hX
  have hsW := small W hWcomp hW
  have hInternal := internal_bound G S R
  have hXmass := mass_le_product G X univ
  have hWmass := mass_le_product G W univ
  rw [card_univ] at hXmass hWmass
  have hpX := mul_lt_mul_of_pos_right hsX hnPos
  have hpW := mul_lt_mul_of_pos_right hsW hnPos
  have hEta := mul_lt_mul_of_pos_right hfarPay (sq_pos_of_pos hnPos)
  have hFar' := hFar (cutLabel S)
  change eta*n^2 ≤ internalMass G (cutLabel S) at hFar'
  change internalMass G (cutLabel S) ≤ mass G S Rᶜ + mass G R Sᶜ +
    2*(mass G X univ + mass G W univ) at hInternal
  change mass G X univ ≤ (X.card : ℝ)*n at hXmass
  change mass G W univ ≤ (W.card : ℝ)*n at hWmass
  nlinarith only [hInternal,hXmass,hWmass,hpX,hpW,hEta,hFar',hA,hB]

end DenseLovasz.RobustTransfer

end

-- From DenseLovasz.CanonicalCut
section

namespace DenseLovasz.CanonicalCut
open Finset Islands IronCut Incidence RobustTransfer GlobalIslands
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def relabel (b x : Bool) : Bool := if b then !x else x

theorem relabel_eq_iff (b x y : Bool) :
    relabel b x = relabel b y ↔ x = y := by
  cases b <;> cases x <;> cases y <;> decide

theorem relabel_ne_iff (b x y : Bool) :
    relabel b x ≠ relabel b y ↔ x ≠ y :=
  not_congr (relabel_eq_iff b x y)

noncomputable def mismatch (c f : V → Bool) : Finset V :=
  univ.filter fun v => c v ≠ f v

noncomputable def labelCount (G : SimpleGraph V) (c : V → Bool)
    (v : V) (i : Bool) : ℝ := localCount G (side c i) v

noncomputable def intDegree (G : SimpleGraph V) (c : V → Bool) (v : V) : ℝ :=
  labelCount G c v (c v)

theorem labelCount_nonneg (G : SimpleGraph V) (c : V → Bool) (v : V) (i : Bool) :
    0 ≤ labelCount G c v i := by
  unfold labelCount localCount
  positivity

theorem labelCount_eq_sum (G : SimpleGraph V) (c : V → Bool)
    (v : V) (i : Bool) :
    labelCount G c v i = ∑ w : V, if c w = i then bit G v w else 0 := by
  classical
  unfold labelCount side
  rw [← sum_bit, sum_filter]

theorem labelCount_total (G : SimpleGraph V) (c : V → Bool) (v : V) :
    labelCount G c v false + labelCount G c v true = (vertexDegree G v : ℝ) := by
  rw [labelCount_eq_sum,labelCount_eq_sum,← sum_add_distrib]
  have h (w : V) : (if c w = false then bit G v w else 0) +
      (if c w = true then bit G v w else 0) = bit G v w := by
    cases hc : c w <;> simp [hc]
  simp_rw [h]
  exact sum_bit G univ v

theorem labelCount_opposite (G : SimpleGraph V) (c : V → Bool) (v : V) (i : Bool) :
    labelCount G c v i + labelCount G c v (!i) = (vertexDegree G v : ℝ) := by
  cases i
  · exact labelCount_total G c v
  · change labelCount G c v true + labelCount G c v false = (vertexDegree G v : ℝ)
    rw [add_comm]
    exact labelCount_total G c v

theorem internal_eq_sum (G : SimpleGraph V) (c : V → Bool) :
    internalMass G c = ∑ v : V, intDegree G c v := by
  unfold internalMass intDegree
  apply sum_congr rfl
  intro v _
  rw [labelCount_eq_sum]
  apply sum_congr rfl
  intro w _
  simp [eq_comm]

theorem intDegree_nonneg (G : SimpleGraph V) (c : V → Bool) (v : V) :
    0 ≤ intDegree G c v := labelCount_nonneg G c v (c v)

theorem labelCount_close (G : SimpleGraph V) (c f : V → Bool)
    (v : V) (i : Bool) :
    labelCount G c v i ≤ labelCount G f v i + ((mismatch c f).card : ℝ) := by
  classical
  rw [labelCount_eq_sum,labelCount_eq_sum]
  have hCard : ((mismatch c f).card : ℝ) =
      ∑ w : V, if c w ≠ f w then (1 : ℝ) else 0 := by
    simp only [mismatch,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [hCard,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  cases hc : c w <;> cases hf : f w <;> cases i <;>
    by_cases ha : G.Adj v w <;> simp [hc,hf,bit,ha]

theorem mismatch_symm (c f : V → Bool) : mismatch c f = mismatch f c := by
  ext v
  simp [mismatch,ne_comm]

theorem mismatch_cut_bound (G : SimpleGraph V) (c f : V → Bool) :
    cutMass G (cutLabel (mismatch c f)) ≤ internalMass G c + internalMass G f := by
  classical
  rw [cutMass_eq]
  unfold internalMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  cases cx : c x <;> cases cy : c y <;> cases fx : f x <;> cases fy : f y <;>
    simp [cutLabel,mismatch,cx,cy,fx,fy] <;> linarith [bit_nonneg G x y]

def twist (c : V → Bool) (e : Equiv.Perm V) (b : Bool) (v : V) : Bool :=
  relabel b (c (e v))

theorem labelCount_twist (G : SimpleGraph V) (c : V → Bool) (e : Equiv.Perm V)
    (he : IsAut G e) (b : Bool) (v : V) (i : Bool) :
    labelCount G (twist c e b) v (relabel b i) = labelCount G c (e v) i := by
  classical
  unfold labelCount localCount
  have hNat : ((side (twist c e b) (relabel b i)).filter (G.Adj v)).card =
      ((side c i).filter (G.Adj (e v))).card := by
    apply card_bij (fun w _ => e w)
    · intro w hw
      have hh := mem_filter.mp hw
      have hc := (mem_filter.mp hh.1).2
      change relabel b (c (e w)) = relabel b i at hc
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (relabel_eq_iff b (c (e w)) i).mp hc⟩,(he v w).mpr hh.2⟩
    · intro w _ z _ hwz
      exact e.injective hwz
    · intro z hz
      have hh := mem_filter.mp hz
      have hc := (mem_filter.mp hh.1).2
      refine ⟨e.symm z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,
        e.apply_symm_apply z⟩
      · change relabel b (c (e (e.symm z))) = relabel b i
        rw [e.apply_symm_apply,hc]
      · exact (he v (e.symm z)).mp (by simpa using hh.2)
  exact_mod_cast hNat

theorem intDegree_twist (G : SimpleGraph V) (c : V → Bool) (e : Equiv.Perm V)
    (he : IsAut G e) (b : Bool) (v : V) :
    intDegree G (twist c e b) v = intDegree G c (e v) :=
  labelCount_twist G c e he b v (c (e v))

theorem internal_twist (G : SimpleGraph V) (c : V → Bool) (e : Equiv.Perm V)
    (he : IsAut G e) (b : Bool) :
    internalMass G (twist c e b) = internalMass G c := by
  rw [internal_eq_sum,internal_eq_sum]
  simp_rw [intDegree_twist G c e he b]
  exact Equiv.sum_comp e (intDegree G c)

theorem mismatch_flip (c f : V → Bool) :
    mismatch c (fun v => !f v) = (mismatch c f)ᶜ := by
  ext v
  cases hc : c v <;> cases hf : f v <;> simp [mismatch,hc,hf]

theorem align (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (kappa eta t : ℝ) (hk : 0 < kappa) (ht : 0 < t)
    (htk : t ≤ kappa) (hPay : 2*eta < kappa*t/2)
    (hIron : IsIron G (kappa*(Fintype.card V : ℝ)))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2)
    (e : Equiv.Perm V) (he : IsAut G e) :
    ∃ b : Bool, ((mismatch c (twist c e b)).card : ℝ) < t*(Fintype.card V : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  let f := twist c e false
  let D := mismatch c f
  by_cases hSmall : (D.card : ℝ) < t*n
  · exact ⟨false,hSmall⟩
  by_cases hComp : (Dᶜ.card : ℝ) < t*n
  · refine ⟨true,?_⟩
    have hEq : twist c e true = fun v => !f v := by
      funext v
      rfl
    rw [hEq,mismatch_flip]
    exact hComp
  have hLower := iron_cutMass_lower G (kappa*n) (t*n) (mul_pos hk hn)
    (mul_pos ht hn) (mul_le_mul_of_nonneg_right htk hn.le)
    hIron (cutLabel D) (by rw [side_cutLabel_false]; exact le_of_not_gt hComp)
    (by rw [side_cutLabel_true]; exact le_of_not_gt hSmall)
  have hUpper := mismatch_cut_bound G c f
  change cutMass G (cutLabel D) ≤ internalMass G c + internalMass G f at hUpper
  rw [show f = twist c e false by rfl,internal_twist G c e he false] at hUpper
  have hGap := mul_lt_mul_of_pos_right hPay (sq_pos_of_pos hn)
  change internalMass G c ≤ eta*n^2 at hSparse
  nlinarith only [hLower,hUpper,hGap,hSparse]

noncomputable def repair (G : SimpleGraph V) (c : V → Bool) (v : V) : Bool :=
  decide ((vertexDegree G v : ℝ) < 2*labelCount G c v false)

theorem repair_eq_of_small (G : SimpleGraph V) (c : V → Bool)
    (v : V) (i : Bool)
    (h : 2*labelCount G c v i < (vertexDegree G v : ℝ)) :
    repair G c v = i := by
  classical
  cases i
  · unfold repair
    have hn : ¬ (vertexDegree G v : ℝ) < 2*labelCount G c v false := by linarith
    simp [hn]
  · have ht := labelCount_total G c v
    have hp : (vertexDegree G v : ℝ) < 2*labelCount G c v false := by linarith
    simp [repair,hp]

theorem exists_low_vertex (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (eta : ℝ) (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ∃ v : V, intDegree G c v ≤ eta*(Fintype.card V : ℝ) := by
  classical
  by_contra! h
  have hs : (∑ _v : V, eta*(Fintype.card V : ℝ)) < ∑ v : V, intDegree G c v :=
    sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset V).Nonempty) (fun v _ => h v)
  rw [← internal_eq_sum] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  nlinarith only [hs,hSparse]

theorem repair_minority (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (hG : Transitive G) (kappa eta t : ℝ)
    (hD : ∀ v, kappa*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hMargin : 2*(eta+t) < kappa)
    (hk : 0 < kappa) (ht : 0 < t) (htk : t ≤ kappa)
    (hPay : 2*eta < kappa*t/2)
    (hIron : IsIron G (kappa*(Fintype.card V : ℝ)))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ∀ v, labelCount G c v (repair G c v) ≤ (eta+t)*(Fintype.card V : ℝ) := by
  classical
  obtain ⟨u,hu⟩ := exists_low_vertex G c eta hSparse
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  intro v
  obtain ⟨e,he,hev⟩ := hG v u
  obtain ⟨b,hb⟩ := align G c kappa eta t hk ht htk hPay hIron hSparse e he
  let f := twist c e b
  have hLow : labelCount G f v (f v) ≤ eta*n := by
    change intDegree G f v ≤ eta*n
    rw [show f = twist c e b by rfl,intDegree_twist G c e he b,hev]
    exact hu
  have hClose := labelCount_close G c f v (f v)
  have hBound : labelCount G c v (f v) ≤ (eta+t)*n := by
    change ((mismatch c f).card : ℝ) < t*n at hb
    linarith
  have hM := mul_lt_mul_of_pos_right hMargin hn
  have heq := repair_eq_of_small G c v (f v) (by
    have hd := hD v
    change kappa*n ≤ (vertexDegree G v : ℝ) at hd
    nlinarith only [hM,hBound,hd])
  rw [heq]
  exact hBound

theorem repair_invariant (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (hG : Transitive G) (kappa eta t : ℝ)
    (hD : ∀ v, kappa*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hMargin : 2*(eta+2*t) < kappa)
    (hk : 0 < kappa) (ht : 0 < t) (htk : t ≤ kappa)
    (hPay : 2*eta < kappa*t/2)
    (hIron : IsIron G (kappa*(Fintype.card V : ℝ)))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ∀ e : Equiv.Perm V, IsAut G e →
      ∃ b : Bool, ∀ v, repair G c v = relabel b (repair G c (e v)) := by
  classical
  have hMinor := repair_minority G c hG kappa eta t hD
    (by linarith) hk ht htk hPay hIron hSparse
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  intro e he
  obtain ⟨b,hb⟩ := align G c kappa eta t hk ht htk hPay hIron hSparse e he
  refine ⟨b,?_⟩
  intro v
  let f := twist c e b
  let i := relabel b (repair G c (e v))
  have h1 : labelCount G f v i ≤ (eta+t)*n := by
    change labelCount G (twist c e b) v (relabel b (repair G c (e v))) ≤ _
    rw [labelCount_twist G c e he b]
    exact hMinor (e v)
  have h2 := labelCount_close G c f v i
  have hBound : labelCount G c v i ≤ (eta+2*t)*n := by
    change ((mismatch c f).card : ℝ) < t*n at hb
    linarith
  apply repair_eq_of_small G c v i
  have hd := hD v
  change kappa*n ≤ (vertexDegree G v : ℝ) at hd
  have hM := mul_lt_mul_of_pos_right hMargin hn
  nlinarith only [hBound,hd,hM]

theorem repair_mismatch_bound (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (kappa eta t : ℝ)
    (hD : ∀ v, kappa*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hk : 0 < kappa) (hMargin : 2*(eta+t) ≤ kappa)
    (hMinor : ∀ v, labelCount G c v (repair G c v) ≤ (eta+t)*(Fintype.card V : ℝ))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ((mismatch c (repair G c)).card : ℝ) ≤
      (2*eta/kappa)*(Fintype.card V : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  let J := mismatch c (repair G c)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hLow : ∀ v ∈ J, kappa*n/2 ≤ intDegree G c v := by
    intro v hv
    have hne : c v ≠ repair G c v := (mem_filter.mp hv).2
    have heq : repair G c v = !(c v) := by
      cases hc : c v <;> cases hr : repair G c v <;> simp_all
    have hTot := labelCount_opposite G c v (c v)
    have hSmall := hMinor v
    rw [heq] at hSmall
    have hd := hD v
    change kappa*n ≤ (vertexDegree G v : ℝ) at hd
    change labelCount G c v (!(c v)) ≤ (eta+t)*n at hSmall
    have hm := mul_le_mul_of_nonneg_right hMargin hn.le
    unfold intDegree
    nlinarith only [hTot,hSmall,hd,hm]
  have hSum : (J.card : ℝ)*(kappa*n/2) ≤ internalMass G c := by
    calc
      _ = ∑ _v ∈ J, kappa*n/2 := by simp
      _ ≤ ∑ v ∈ J, intDegree G c v := sum_le_sum hLow
      _ ≤ ∑ v : V, intDegree G c v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun v _ _ => intDegree_nonneg G c v)
      _ = _ := (internal_eq_sum G c).symm
  have hScaled : (J.card : ℝ)*kappa ≤ 2*eta*n := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_right h hn
    change internalMass G c ≤ eta*n^2 at hSparse
    nlinarith only [hm,hSum,hSparse]
  change (J.card : ℝ) ≤ (2*eta/kappa)*n
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hk).mpr hScaled

theorem repair_internal_bound (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (kappa eta t : ℝ)
    (hD : ∀ v, kappa*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hk : 0 < kappa) (hMargin : 2*(eta+t) ≤ kappa)
    (hMinor : ∀ v, labelCount G c v (repair G c v) ≤ (eta+t)*(Fintype.card V : ℝ))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ∀ v, intDegree G (repair G c) v ≤
      (eta+t+2*eta/kappa)*(Fintype.card V : ℝ) := by
  have hJ := repair_mismatch_bound G c kappa eta t hD hk hMargin hMinor hSparse
  intro v
  have hClose := labelCount_close G (repair G c) c v (repair G c v)
  rw [mismatch_symm (repair G c) c] at hClose
  unfold intDegree
  have hM := hMinor v
  linarith only [hClose,hJ,hM]

end DenseLovasz.CanonicalCut

end

-- From DenseLovasz.BipartiteCore
section

namespace DenseLovasz.BipartiteCore
open Finset Islands IronCut Incidence RobustTransfer GlobalIslands CanonicalCut
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def CutInvariant (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ e : Equiv.Perm V, IsAut G e → ∃ b : Bool, ∀ v, c v = relabel b (c (e v))

def crossing (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := G.irrefl h.1

theorem crossing_transitive (G : SimpleGraph V) (c : V → Bool)
    (hG : Transitive G) (hc : CutInvariant G c) :
    Transitive (crossing G c) := by
  intro x y
  obtain ⟨e,he,hxy⟩ := hG x y
  obtain ⟨b,hb⟩ := hc e he
  refine ⟨e,?_,hxy⟩
  intro v w
  change (G.Adj (e v) (e w) ∧ c (e v) ≠ c (e w)) ↔
    (G.Adj v w ∧ c v ≠ c w)
  have hNe : c v ≠ c w ↔ c (e v) ≠ c (e w) := by
    rw [hb v,hb w,relabel_ne_iff]
  exact and_congr (he v w) hNe.symm

theorem exists_other_label (G : SimpleGraph V) (c : V → Bool)
    (h : ∀ v, intDegree G c v < (vertexDegree G v : ℝ)) (v : V) :
    ∃ w : V, c v ≠ c w := by
  classical
  by_contra! hn
  have hAll : side c (c v) = univ := by
    ext w
    simp [side,hn w]
  have hh := h v
  unfold intDegree labelCount at hh
  rw [hAll] at hh
  change (vertexDegree G v : ℝ) < (vertexDegree G v : ℝ) at hh
  exact (lt_irrefl _) hh

theorem both_sides (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (h : ∀ v, intDegree G c v < (vertexDegree G v : ℝ)) :
    (side c false).Nonempty ∧ (side c true).Nonempty := by
  classical
  let v : V := Classical.choice ‹Nonempty V›
  obtain ⟨w,hw⟩ := exists_other_label G c h v
  cases hv : c v <;> cases hw' : c w
  · simp [hv,hw'] at hw
  · exact ⟨⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩,
      ⟨w,mem_filter.mpr ⟨mem_univ _,hw'⟩⟩⟩
  · exact ⟨⟨w,mem_filter.mpr ⟨mem_univ _,hw'⟩⟩,
      ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩⟩
  · simp [hv,hw'] at hw

theorem balanced (G : SimpleGraph V) (c : V → Bool)
    (hG : Transitive G) (hc : CutInvariant G c)
    (h0 : (side c false).Nonempty) (h1 : (side c true).Nonempty) :
    (side c false).card = (side c true).card := by
  classical
  obtain ⟨x,hx⟩ := h0
  obtain ⟨y,hy⟩ := h1
  obtain ⟨e,he,hxy⟩ := hG x y
  obtain ⟨b,hb⟩ := hc e he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hSwap : b = true := by
    cases b
    · have h := hb x
      rw [hxy,hx',hy'] at h
      simp [relabel] at h
    · rfl
  subst b
  apply card_bij (fun v _ => e v)
  · intro v hv
    have hh := hb v
    rw [(mem_filter.mp hv).2] at hh
    have hv' : c (e v) = true := by
      cases h : c (e v) <;> simp [relabel,h] at hh ⊢
    exact mem_filter.mpr ⟨mem_univ _,hv'⟩
  · intro v _ w _ h
    exact e.injective h
  · intro w hw
    have hh := hb (e.symm w)
    rw [e.apply_symm_apply,(mem_filter.mp hw).2] at hh
    have hw' : c (e.symm w) = false := by simpa [relabel] using hh
    exact ⟨e.symm w,mem_filter.mpr ⟨mem_univ _,hw'⟩,e.apply_symm_apply w⟩

theorem crossing_degree (G : SimpleGraph V) (c : V → Bool) (v : V) :
    (vertexDegree G v : ℝ) =
      (vertexDegree (crossing G c) v : ℝ) + intDegree G c v := by
  classical
  have hSplit := card_filter_add_card_filter_not
    (s := univ.filter (G.Adj v)) (fun w => c v ≠ c w)
  have hCross : (univ.filter (G.Adj v)).filter (fun w => c v ≠ c w) =
      univ.filter ((crossing G c).Adj v) := by
    apply Finset.ext
    intro w
    constructor
    · intro hw
      have h := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h.1).2,h.2⟩
    · intro hw
      have h : G.Adj v w ∧ c v ≠ c w := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,h.2⟩
  have hInt : (univ.filter (G.Adj v)).filter (fun w => ¬ c v ≠ c w) =
      (side c (c v)).filter (G.Adj v) := by
    ext w
    simp [side,eq_comm,and_comm]
  rw [hCross,hInt] at hSplit
  unfold vertexDegree intDegree labelCount localCount
  exact_mod_cast hSplit.symm

theorem crossing_iron (G : SimpleGraph V) (c : V → Bool) (L a : ℝ)
    (ha : a ≤ L) (hIron : IsIron G L)
    (hLoss : ∀ v, intDegree G c v ≤ L-a) :
    IsIron (crossing G c) a := by
  classical
  intro f U hU h0 h1
  obtain ⟨v,hv,hBig⟩ := hIron f U (hU.trans ha) h0 h1
  have hSub : survivingCross G f U v ⊆
      survivingCross (crossing G c) f U v ∪ (side c (c v)).filter (G.Adj v) := by
    intro w hw
    have hh := mem_filter.mp hw
    have hEdge := (mem_filter.mp hh.1).2
    by_cases hc : c v = c w
    · exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hc.symm⟩,hEdge.1⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,⟨hEdge.1,hc⟩,hEdge.2⟩,hh.2⟩))
  have hCard := card_le_card hSub
  have hUnion := card_union_le (survivingCross (crossing G c) f U v)
    ((side c (c v)).filter (G.Adj v))
  have hBoundNat := hCard.trans hUnion
  have hBound : ((survivingCross G f U v).card : ℝ) ≤
      ((survivingCross (crossing G c) f U v).card : ℝ) + intDegree G c v := by
    unfold intDegree labelCount localCount
    exact_mod_cast hBoundNat
  exact ⟨v,hv,by linarith only [hBound,hLoss v,hBig]⟩

theorem dichotomy (G : SimpleGraph V) [Nonempty V]
    (hG : Transitive G) (k : ℝ) (hk : 0 < k) (hkSmall : k ≤ 1/4)
    (hD : ∀ v, k*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hIron : IsIron G (k*(Fintype.card V : ℝ))) :
    Robust G (k^3/32768) (k/1024) ∨
      ∃ c : V → Bool, CutInvariant G c ∧
        (side c false).Nonempty ∧ (side c true).Nonempty ∧
        (side c false).card = (side c true).card ∧
        Transitive (crossing G c) ∧
        (∀ v, (k/2)*(Fintype.card V : ℝ) ≤ (vertexDegree (crossing G c) v : ℝ)) ∧
        IsIron (crossing G c) ((k/2)*(Fintype.card V : ℝ)) := by
  classical
  let eta := k^2/128
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hk2 : k^2 ≤ k := by
    have h := mul_le_mul_of_nonneg_left (show k ≤ 1 by linarith) hk.le
    nlinarith only [h]
  have hk3 : k^3 ≤ k^2 := by
    have h := mul_le_mul_of_nonneg_left (show k ≤ 1 by linarith) (sq_nonneg k)
    nlinarith only [h]
  by_cases hFar : FarBipartite G eta
  · left
    let x : V := Classical.choice ‹Nonempty V›
    let d := vertexDegree G x
    have hReg : ∀ v, vertexDegree G v = d := by
      intro v
      obtain ⟨e,he,hev⟩ := hG v x
      simpa [d,hev] using degree_aut G e he v
    have hCut : 6*(k^3/32768) < k*(k^2/2048)/2 := by
      have hp : 0 < k^3 := by positivity
      nlinarith only [hp]
    have hPay : 4*(k^2/2048)+3*(k^3/32768) < eta := by
      dsimp [eta]
      have hp : 0 < k^2 := by positivity
      nlinarith only [hp,hk3]
    exact robust_of_iron_far G d hReg k eta (k^3/32768) (k/1024)
      (k^2/2048) hk (by positivity) (by positivity)
      (by linarith only [hk2,hk]) (by linarith only [hk2,hk])
      hCut hPay hIron hFar
  · right
    unfold FarBipartite at hFar
    push_neg at hFar
    obtain ⟨f,hf⟩ := hFar
    let t := k/16
    let c := repair G f
    have hMargin : 2*(eta+2*t) < k := by
      dsimp [eta,t]
      linarith only [hk2,hk]
    have hPay : 2*eta < k*t/2 := by
      dsimp [eta,t]
      have hp : 0 < k^2 := by positivity
      nlinarith only [hp]
    have ht : 0 < t := by dsimp [t]; positivity
    have htk : t ≤ k := by dsimp [t]; linarith
    have hMin := repair_minority G f hG k eta t hD
      (by linarith) hk ht htk hPay hIron hf.le
    have hInv : CutInvariant G c := repair_invariant G f hG k eta t hD
      hMargin hk ht htk hPay hIron hf.le
    have hBound := repair_internal_bound G f k eta t hD hk
      (by linarith) hMin hf.le
    have hDiv : 2*eta/k = k/64 := by
      dsimp [eta]
      field_simp [ne_of_gt hk] <;> ring
    have hSmall : eta+t+2*eta/k < k/2 := by
      rw [hDiv]
      dsimp [eta,t]
      linarith only [hk2,hk]
    have hLoss : ∀ v, intDegree G c v < (k/2)*n := by
      intro v
      exact (hBound v).trans_lt (mul_lt_mul_of_pos_right hSmall hn)
    have hStrict : ∀ v, intDegree G c v < (vertexDegree G v : ℝ) := by
      intro v
      have hd := hD v
      have h := hLoss v
      have hp := mul_pos hk hn
      nlinarith only [hd,h,hp]
    obtain ⟨h0,h1⟩ := both_sides G c hStrict
    refine ⟨c,hInv,h0,h1,balanced G c hG hInv h0 h1,
      crossing_transitive G c hG hInv,?_,?_⟩
    · intro v
      have hd := hD v
      have h := hLoss v
      have he := crossing_degree G c v
      change k*n ≤ (vertexDegree G v : ℝ) at hd
      linarith only [hd,h,he]
    · apply crossing_iron G c (k*n) ((k/2)*n)
      · have hp := mul_pos hk hn
        linarith
      · exact hIron
      · intro v
        have h := hLoss v
        linarith

end DenseLovasz.BipartiteCore

end

-- From DenseLovasz.BipartiteExpansion
section

namespace DenseLovasz.BipartiteExpansion
open Finset Islands IronCut Incidence RobustTransfer GlobalIslands BipartiteCore
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def Bipartite (H : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ x y, H.Adj x y → c x ≠ c y

theorem side_compl (c : V → Bool) (i : Bool) :
    (side c i)ᶜ = side c (!i) := by
  ext v
  cases i <;> cases hv : c v <;> simp [side,hv]

theorem side_disjoint (c : V → Bool) (i : Bool) :
    Disjoint (side c i) (side c (!i)) := by
  rw [← side_compl]
  exact disjoint_compl_right

theorem mass_same_side_zero (H : SimpleGraph V) (c : V → Bool)
    (hB : Bipartite H c) (i : Bool) (S T : Finset V)
    (hS : S ⊆ side c i) (hT : T ⊆ side c i) :
    mass H S T = 0 := by
  rw [mass_eq_sum]
  apply sum_eq_zero
  intro v hv
  have hEmpty : T.filter (H.Adj v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh := mem_filter.mp hw
    exact hB v w hh.2
      (((mem_filter.mp (hS hv)).2).trans ((mem_filter.mp (hT hh.1)).2).symm)
  simp [localCount,hEmpty]

theorem mass_sdiff (H : SimpleGraph V) (S B R : Finset V) (hR : R ⊆ B) :
    mass H S R + mass H S (B \ R) = mass H S B := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ R <;> by_cases hb : y ∈ B
  all_goals try simp [rect,hx,hy,hb]
  all_goals exact False.elim (hb (hR hy))

theorem mass_opposite (H : SimpleGraph V) (c : V → Bool)
    (hB : Bipartite H c) (i : Bool) (S : Finset V) (hS : S ⊆ side c i) :
    mass H S (side c (!i)) = mass H S univ := by
  have h := mass_compl H S (side c i)
  rw [mass_same_side_zero H c hB i S (side c i) hS (subset_refl _),
    zero_add,side_compl] at h
  exact h

theorem bip_cut (H : SimpleGraph V) (c : V → Bool) (hB : Bipartite H c)
    (i : Bool) (S R : Finset V)
    (hS : S ⊆ side c i) (hR : R ⊆ side c (!i)) :
    mass H (S ∪ R) (S ∪ R)ᶜ =
      mass H S (side c (!i) \ R) + mass H R (side c i \ S) := by
  classical
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have hxS : x ∈ S → c x = i := fun h => (mem_filter.mp (hS h)).2
  have hxR : x ∈ R → c x = !i := fun h => (mem_filter.mp (hR h)).2
  have hyS : y ∈ S → c y = i := fun h => (mem_filter.mp (hS h)).2
  have hyR : y ∈ R → c y = !i := fun h => (mem_filter.mp (hR h)).2
  by_cases hAdj : H.Adj x y
  · have hn := hB x y hAdj
    cases i <;> cases cx : c x <;> cases cy : c y <;>
      by_cases xs : x ∈ S <;> by_cases xr : x ∈ R <;>
      by_cases ys : y ∈ S <;> by_cases yr : y ∈ R <;>
      simp_all [rect,bit,side]
  · simp [rect,bit,hAdj]

noncomputable def bipRN (H : SimpleGraph V) (B S : Finset V) (a : ℝ) : Finset V :=
  B.filter fun v => a*(B.card : ℝ) ≤ localCount H S v

def BipRobust (H : SimpleGraph V) (A B : Finset V) (nu tau : ℝ) : Prop :=
  ∀ S : Finset V, S ⊆ A → tau*(A.card : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-tau)*(A.card : ℝ) →
    (S.card : ℝ)+nu*(A.card : ℝ) ≤ ((bipRN H B S nu).card : ℝ)

theorem bip_robust_of_iron (H : SimpleGraph V) (c : V → Bool)
    (hB : Bipartite H c) (i : Bool)
    (hEq : (side c i).card = (side c (!i)).card)
    (hPos : (side c i).Nonempty) (d : ℕ)
    (hReg : ∀ v, vertexDegree H v = d)
    (kappa nu tau : ℝ) (hk : 0 < kappa) (hv : 0 < nu)
    (ht : 0 < tau) (htk : tau ≤ kappa) (hPay : 6*nu < kappa*tau/2)
    (hIron : IsIron H (kappa*((side c i).card : ℝ))) :
    BipRobust H (side c i) (side c (!i)) nu tau := by
  classical
  let A := side c i
  let B := side c (!i)
  let m : ℝ := A.card
  have hBcard : (B.card : ℝ) = m := by
    change ((side c (!i)).card : ℝ) = ((side c i).card : ℝ)
    exact_mod_cast hEq.symm
  have hm : 0 < m := by
    change (0 : ℝ) < ((side c i).card : ℝ)
    exact_mod_cast card_pos.mpr hPos
  have hAB : Aᶜ = B := side_compl c i
  have hBA : Bᶜ = A := by rw [← hAB,compl_compl]
  intro S hS hlo hhi
  by_contra! hFail
  let R := bipRN H B S nu
  have hR : R ⊆ B := filter_subset _ _
  have hD : (d : ℝ) ≤ m := by
    obtain ⟨x,hx⟩ := hPos
    have hSub : (univ.filter (H.Adj x)) ⊆ B := by
      intro y hy
      have hNe := hB x y (mem_filter.mp hy).2
      have hxi := (mem_filter.mp hx).2
      have hyi : c y = !i := by
        cases i <;> cases hc : c y <;> simp_all
      exact mem_filter.mpr ⟨mem_univ _,hyi⟩
    have hCard : (d : ℝ) ≤ (B.card : ℝ) := by
      rw [← hReg x]
      exact_mod_cast card_le_card hSub
    linarith only [hCard,hBcard]
  have hBad : mass H S (B \ R) ≤ nu*m^2 := by
    rw [mass_comm H S (B \ R),mass_eq_sum]
    calc
      _ ≤ ∑ _v ∈ B \ R,nu*m := by
        apply sum_le_sum
        intro v hv'
        have hMem := mem_sdiff.mp hv'
        have hn : ¬ nu*(B.card : ℝ) ≤ localCount H S v :=
          fun hh => hMem.2 (mem_filter.mpr ⟨hMem.1,hh⟩)
        rw [hBcard] at hn
        exact (lt_of_not_ge hn).le
      _ = ((B \ R).card : ℝ)*(nu*m) := by simp
      _ ≤ _ := by
        have hc : ((B \ R).card : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast card_le_card (sdiff_subset : B \ R ⊆ B)
        rw [hBcard] at hc
        have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hv.le hm.le)
        nlinarith only [hh]
  have h1 := mass_sdiff H S B R hR
  have h2 := mass_sdiff H R A S hS
  rw [mass_opposite H c hB i S hS,mass_regular H d hReg] at h1
  have ho : mass H R A = mass H R univ := by
    have hh := mass_opposite H c hB (!i) R hR
    simpa only [Bool.not_not] using hh
  rw [ho,mass_regular H d hReg,mass_comm H R S] at h2
  have hRev : mass H R (A \ S) ≤ 2*nu*m^2 := by
    change (R.card : ℝ) < (S.card : ℝ)+nu*m at hFail
    have hDiff : (R.card : ℝ)-(S.card : ℝ) ≤ nu*m := by linarith
    have hMul := mul_le_mul_of_nonneg_left hDiff (Nat.cast_nonneg d : (0:ℝ) ≤ _)
    have hMul' := mul_le_mul_of_nonneg_right hD (mul_nonneg hv.le hm.le)
    nlinarith only [h1,h2,hBad,hMul,hMul']
  let T := S ∪ R
  have hCut := bip_cut H c hB i S R hS hR
  have hUpper : cutMass H (cutLabel T) ≤ 6*nu*m^2 := by
    rw [cutMass_set]
    change mass H T Tᶜ = _ at hCut
    linarith only [hCut,hBad,hRev]
  have hLo : tau*m ≤ (T.card : ℝ) := by
    have hCard : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast card_le_card (subset_union_left : S ⊆ T)
    exact hlo.trans hCard
  have hHi : tau*m ≤ (Tᶜ.card : ℝ) := by
    have hSub : A \ S ⊆ Tᶜ := by
      intro v hv'
      have hh := mem_sdiff.mp hv'
      apply mem_compl.mpr
      intro hu
      rcases mem_union.mp hu with hu|hu
      · exact hh.2 hu
      · exact disjoint_left.mp (side_disjoint c i) hh.1 (hR hu)
    have hCard : ((A \ S).card : ℝ) ≤ (Tᶜ.card : ℝ) := by exact_mod_cast card_le_card hSub
    have hs : ((A \ S).card : ℝ)+(S.card : ℝ) = m := by
      have hh := card_sdiff_add_card_inter A S
      rw [inter_eq_right.mpr hS] at hh
      dsimp only [m]
      exact_mod_cast hh
    change (S.card : ℝ) ≤ (1-tau)*m at hhi
    linarith only [hCard,hs,hhi]
  have hLower := iron_cutMass_lower H (kappa*m) (tau*m)
    (mul_pos hk hm) (mul_pos ht hm) (mul_le_mul_of_nonneg_right htk hm.le)
    hIron (cutLabel T) (by rwa [side_cutLabel_false]) (by rwa [side_cutLabel_true])
  have hp := mul_lt_mul_of_pos_right hPay (sq_pos_of_pos hm)
  nlinarith only [hLower,hUpper,hp]

theorem crossing_is_bipartite (G : SimpleGraph V) (c : V → Bool) :
    Bipartite (crossing G c) c := fun _ _ h => h.2

end DenseLovasz.BipartiteExpansion

end

-- From DenseLovasz.MatchingContraction
section

namespace DenseLovasz.MatchingContraction
open Finset
open scoped Classical
universe u v
variable {A : Type u} {B : Type v}
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def countTo (r : A → B → Prop) (S : Finset A) (b : B) : ℕ :=
  (S.filter fun a => r a b).card

noncomputable def countFrom (r : A → B → Prop) (T : Finset B) (a : A) : ℕ :=
  (T.filter (r a)).card

noncomputable def rn (r : A → B → Prop) (nu : ℝ) (S : Finset A) : Finset B :=
  univ.filter fun b => nu*(Fintype.card A : ℝ) ≤ (countTo r S b : ℝ)

def RelRobust (r : A → B → Prop) (nu tau : ℝ) : Prop :=
  ∀ S : Finset A, tau*(Fintype.card A : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-tau)*(Fintype.card A : ℝ) →
    (S.card : ℝ)+nu*(Fintype.card A : ℝ) ≤ ((rn r nu S).card : ℝ)

noncomputable def nbrs (r : A → B → Prop) (S : Finset A) : Finset B :=
  univ.filter fun b => ∃ a ∈ S, r a b

theorem matching_of_robust (r : A → B → Prop) (nu tau alpha : ℝ)
    [Nonempty A] (hEq : Fintype.card A = Fintype.card B)
    (hNu : 0 < nu) (hTa : tau ≤ alpha)
    (hR : RelRobust r nu tau)
    (hA : ∀ a, alpha*(Fintype.card A : ℝ) ≤ (countFrom r univ a : ℝ))
    (hB : ∀ b, alpha*(Fintype.card A : ℝ) ≤ (countTo r univ b : ℝ)) :
    ∃ M : A ≃ B, ∀ a, r a (M a) := by
  classical
  let m : ℝ := Fintype.card A
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hall : ∀ S : Finset A, S.card ≤ (nbrs r S).card := by
    intro S
    by_cases hEmpty : S = ∅
    · simp [hEmpty]
    by_cases hSmall : (S.card : ℝ) < tau*m
    · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hEmpty
      have hs : univ.filter (r a) ⊆ nbrs r S := by
        intro b hb
        exact mem_filter.mpr ⟨mem_univ _,a,ha,(mem_filter.mp hb).2⟩
      have hCard := card_le_card hs
      change countFrom r univ a ≤ (nbrs r S).card at hCard
      have hh : (S.card : ℝ) ≤ (countFrom r univ a : ℝ) :=
        hSmall.le.trans ((mul_le_mul_of_nonneg_right hTa hm.le).trans (hA a))
      exact (by exact_mod_cast hh : S.card ≤ countFrom r univ a).trans hCard
    by_cases hLarge : (1-tau)*m < (S.card : ℝ)
    · have hAll : nbrs r S = univ := by
        apply eq_univ_of_forall
        intro b
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        by_contra hn
        have hSub : univ.filter (fun a => r a b) ⊆ Sᶜ := by
          intro a ha
          exact mem_compl.mpr (fun h => hn ⟨a,h,(mem_filter.mp ha).2⟩)
        have hCard : (countTo r univ b : ℝ) ≤ (Sᶜ.card : ℝ) := by
          exact_mod_cast card_le_card hSub
        have hComp : (Sᶜ.card : ℝ)+(S.card : ℝ) = m := by
          dsimp only [m]
          exact_mod_cast (show Sᶜ.card+S.card = Fintype.card A by
            rw [add_comm]; exact card_add_card_compl S)
        have hPay := mul_le_mul_of_nonneg_right hTa hm.le
        linarith only [hCard,hComp,hPay,hB b,hLarge]
      rw [hAll,card_univ,← hEq]
      exact card_le_univ S
    · have hRob := hR S (le_of_not_gt hSmall) (le_of_not_gt hLarge)
      have hSub : rn r nu S ⊆ nbrs r S := by
        intro b hb
        have hCount := (mem_filter.mp hb).2
        have hPos : 0 < (countTo r S b : ℝ) :=
          (mul_pos hNu hm).trans_le hCount
        have hNat : 0 < countTo r S b := by exact_mod_cast hPos
        obtain ⟨a,ha⟩ := card_pos.mp hNat
        have hMem := mem_filter.mp ha
        exact mem_filter.mpr ⟨mem_univ _,a,hMem.1,hMem.2⟩
      have hCard : ((rn r nu S).card : ℝ) ≤ ((nbrs r S).card : ℝ) :=
        by exact_mod_cast card_le_card hSub
      exact_mod_cast (show (S.card : ℝ) ≤ ((nbrs r S).card : ℝ) by
        linarith only [hRob,hCard,mul_pos hNu hm])
  obtain ⟨f,hf,hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hEq⟩),hr⟩

theorem filter_loss {X : Type*} [DecidableEq X] (S F : Finset X)
    (p q : X → Prop) (h : ∀ x, p x → x ∉ F → q x) :
    (S.filter p).card ≤ (S.filter q).card + F.card := by
  classical
  have hSub : S.filter p ⊆ S.filter q ∪ F := by
    intro x hx
    have hh := mem_filter.mp hx
    by_cases hxF : x ∈ F
    · exact mem_union.mpr (Or.inr hxF)
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hh.1,h x hh.2 hxF⟩))
  exact (card_le_card hSub).trans (card_union_le _ _)

def trim (r : A → B → Prop) (X : Finset A) (Y : Finset B) (a : A) (b : B) : Prop :=
  r a b ∧ ¬ (a ∈ X ∧ b ∈ Y)

theorem trim_to_loss (r : A → B → Prop) (X : Finset A) (Y : Finset B)
    (S : Finset A) (b : B) :
    countTo r S b ≤ countTo (trim r X Y) S b + X.card := by
  apply filter_loss S X (fun a => r a b) (fun a => trim r X Y a b)
  exact fun a ha hx => ⟨ha,fun h => hx h.1⟩

theorem trim_from_loss (r : A → B → Prop) (X : Finset A) (Y : Finset B)
    (T : Finset B) (a : A) :
    countFrom r T a ≤ countFrom (trim r X Y) T a + Y.card := by
  apply filter_loss T Y (r a) (trim r X Y a)
  exact fun b hb hy => ⟨hb,fun h => hy h.2⟩

theorem trim_robust (r : A → B → Prop) (X : Finset A) (Y : Finset B)
    (nu tau : ℝ) (hNu : 0 ≤ nu)
    (hBudget : (X.card : ℝ) ≤ nu*(Fintype.card A : ℝ)/2)
    (hR : RelRobust r nu tau) :
    RelRobust (trim r X Y) (nu/2) tau := by
  classical
  intro S hlo hhi
  have hSub : rn r nu S ⊆ rn (trim r X Y) (nu/2) S := by
    intro b hb
    have hc := (mem_filter.mp hb).2
    have hl : (countTo r S b : ℝ) ≤
        (countTo (trim r X Y) S b : ℝ)+(X.card : ℝ) :=
      by exact_mod_cast trim_to_loss r X Y S b
    exact mem_filter.mpr ⟨mem_univ _,by linarith only [hc,hl,hBudget]⟩
  have hCard : ((rn r nu S).card : ℝ) ≤ ((rn (trim r X Y) (nu/2) S).card : ℝ) :=
    by exact_mod_cast card_le_card hSub
  have h := hR S hlo hhi
  have hp := mul_nonneg hNu (Nat.cast_nonneg (Fintype.card A) : (0:ℝ) ≤ _)
  linarith only [h,hCard,hp]

def contract (r : A → B → Prop) (M : A ≃ B) : Digraph A where
  Adj x y := r x (M y) ∧ x ≠ y

noncomputable def inCount (D : Digraph A) (S : Finset A) (v : A) : ℕ :=
  (S.filter fun x => D.Adj x v).card

noncomputable def outCount (D : Digraph A) (v : A) : ℕ :=
  (univ.filter fun y => D.Adj v y).card

noncomputable def dirRN (D : Digraph A) (nu : ℝ) (S : Finset A) : Finset A :=
  univ.filter fun v => nu*(Fintype.card A : ℝ) ≤ (inCount D S v : ℝ)

def DirRobust (D : Digraph A) (nu tau : ℝ) : Prop :=
  ∀ S : Finset A, tau*(Fintype.card A : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-tau)*(Fintype.card A : ℝ) →
    (S.card : ℝ)+nu*(Fintype.card A : ℝ) ≤ ((dirRN D nu S).card : ℝ)

theorem contract_in_loss (r : A → B → Prop) (M : A ≃ B)
    (S : Finset A) (v : A) :
    countTo r S (M v) ≤ inCount (contract r M) S v + 1 := by
  classical
  have h := filter_loss S {v} (fun x => r x (M v)) (fun x => (contract r M).Adj x v)
    (fun x hx hne => ⟨hx,by simpa using hne⟩)
  simpa only [countTo,inCount,card_singleton] using h

theorem contract_out_loss (r : A → B → Prop) (M : A ≃ B) (v : A) :
    countFrom r univ v ≤ outCount (contract r M) v + 1 := by
  classical
  have he : (univ.filter (r v)).card = (univ.filter fun x => r v (M x)).card := by
    symm
    apply card_bij (fun x _ => M x)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact M.injective h
    · intro y hy
      exact ⟨M.symm y,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hy).2⟩,M.apply_symm_apply y⟩
  have h := filter_loss (univ : Finset A) {v} (fun x => r v (M x))
    (fun x => (contract r M).Adj v x) (fun x hx hn => ⟨hx,by
      have h' : x ≠ v := by simpa using hn
      exact h'.symm⟩)
  unfold countFrom outCount
  rw [he]
  simpa only [card_singleton] using h

theorem contract_robust (r : A → B → Prop) (M : A ≃ B)
    (nu tau : ℝ) (hNu : 0 ≤ nu)
    (hBudget : 1 ≤ nu*(Fintype.card A : ℝ)/2)
    (hR : RelRobust r nu tau) :
    DirRobust (contract r M) (nu/2) tau := by
  classical
  intro S hlo hhi
  let T := rn r nu S
  have hSub : T.map M.symm.toEmbedding ⊆ dirRN (contract r M) (nu/2) S := by
    intro v hv
    obtain ⟨b,hb,hbv⟩ := mem_map.mp hv
    have he : M.symm b = v := hbv
    have hMb : M v = b := by rw [← he,M.apply_symm_apply]
    have hCount := (mem_filter.mp hb).2
    have hl : (countTo r S (M v) : ℝ) ≤ (inCount (contract r M) S v : ℝ)+1 :=
      by exact_mod_cast contract_in_loss r M S v
    rw [hMb] at hl
    exact mem_filter.mpr ⟨mem_univ _,by linarith only [hCount,hl,hBudget]⟩
  have hc := card_le_card hSub
  rw [card_map] at hc
  have hCard : (T.card : ℝ) ≤ ((dirRN (contract r M) (nu/2) S).card : ℝ) :=
    by exact_mod_cast hc
  have hGrow := hR S hlo hhi
  have hp := mul_nonneg hNu (Nat.cast_nonneg (Fintype.card A) : (0:ℝ) ≤ _)
  linarith only [hCard,hGrow,hp]

theorem exists_contraction (r : A → B → Prop) [Nonempty A]
    (X : Finset A) (Y : Finset B) (nu tau alpha : ℝ)
    (hEq : Fintype.card A = Fintype.card B)
    (hNu : 0 < nu) (hTau : tau ≤ alpha/2)
    (hR : RelRobust r nu tau)
    (hA : ∀ a, alpha*(Fintype.card A : ℝ) ≤ (countFrom r univ a : ℝ))
    (hB : ∀ b, alpha*(Fintype.card A : ℝ) ≤ (countTo r univ b : ℝ))
    (hX : (X.card : ℝ) ≤ nu*(Fintype.card A : ℝ)/2)
    (hXA : (X.card : ℝ) ≤ alpha*(Fintype.card A : ℝ)/2)
    (hYA : (Y.card : ℝ) ≤ alpha*(Fintype.card A : ℝ)/2)
    (hOneN : 1 ≤ nu*(Fintype.card A : ℝ)/2)
    (hOneA : 1 ≤ alpha*(Fintype.card A : ℝ)/2) :
    ∃ M : A ≃ B, (∀ a, r a (M a)) ∧
      (∀ a ∈ X, M a ∉ Y) ∧ DirRobust (contract r M) (nu/2) tau ∧
      (∀ a, (alpha/2)*(Fintype.card A : ℝ) ≤ (inCount (contract r M) univ a : ℝ)) ∧
      (∀ a, (alpha/2)*(Fintype.card A : ℝ) ≤ (outCount (contract r M) a : ℝ)) := by
  classical
  let q := trim r X Y
  have hRA : ∀ a, (alpha/2)*(Fintype.card A : ℝ) ≤ (countFrom q univ a : ℝ) := by
    intro a
    have hl : (countFrom r univ a : ℝ) ≤ (countFrom q univ a : ℝ)+(Y.card : ℝ) :=
      by exact_mod_cast trim_from_loss r X Y univ a
    linarith only [hl,hA a,hYA]
  have hRB : ∀ b, (alpha/2)*(Fintype.card A : ℝ) ≤ (countTo q univ b : ℝ) := by
    intro b
    have hl : (countTo r univ b : ℝ) ≤ (countTo q univ b : ℝ)+(X.card : ℝ) :=
      by exact_mod_cast trim_to_loss r X Y univ b
    linarith only [hl,hB b,hXA]
  obtain ⟨M,hM⟩ := matching_of_robust q (nu/2) tau (alpha/2) hEq
    (by positivity) hTau (trim_robust r X Y nu tau hNu.le hX hR) hRA hRB
  refine ⟨M,fun a => (hM a).1,fun a ha hb => (hM a).2 ⟨ha,hb⟩,
    contract_robust r M nu tau hNu.le hOneN hR,?_,?_⟩
  · intro a
    have hl : (countTo r univ (M a) : ℝ) ≤ (inCount (contract r M) univ a : ℝ)+1 :=
      by exact_mod_cast contract_in_loss r M univ a
    linarith only [hl,hB (M a),hOneA]
  · intro a
    have hl : (countFrom r univ a : ℝ) ≤ (outCount (contract r M) a : ℝ)+1 :=
      by exact_mod_cast contract_out_loss r M a
    linarith only [hl,hA a,hOneA]

end DenseLovasz.MatchingContraction

end

-- From DenseLovasz.RelationBridge
section

namespace DenseLovasz.RelationBridge
open Finset
open DenseLovasz.Islands DenseLovasz.IronCut DenseLovasz.Incidence
open DenseLovasz.BipartiteExpansion DenseLovasz.MatchingContraction
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def valEmb (A : Finset V) : A ↪ V :=
  ⟨Subtype.val,Subtype.val_injective⟩

def rel (H : SimpleGraph V) (A B : Finset V) (a : A) (b : B) : Prop :=
  H.Adj a.val b.val

theorem map_subset (A : Finset V) (S : Finset A) :
    S.map (valEmb A) ⊆ A := by
  intro v hv
  obtain ⟨a,ha,he⟩ := mem_map.mp hv
  have h : a.val = v := he
  exact h ▸ a.property

theorem univ_map (A : Finset V) :
    (univ : Finset A).map (valEmb A) = A := by
  ext v
  constructor
  · exact fun h => map_subset A univ h
  · intro hv
    exact mem_map.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩

theorem filter_map_count (A : Finset V) (S : Finset A) (p : V → Prop) :
    (S.filter fun a => p a.val).card =
      ((S.map (valEmb A)).filter p).card := by
  classical
  apply card_bij (fun a _ => a.val)
  · intro a ha
    have hh := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_map.mpr ⟨a,hh.1,rfl⟩,hh.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro v hv
    have hh := mem_filter.mp hv
    obtain ⟨a,ha,he⟩ := mem_map.mp hh.1
    have he' : a.val = v := he
    exact ⟨a,mem_filter.mpr ⟨ha,he'.symm ▸ hh.2⟩,he'⟩

theorem count_to (H : SimpleGraph V) (A B : Finset V) (S : Finset A) (b : B) :
    (countTo (rel H A B) S b : ℝ) = localCount H (S.map (valEmb A)) b.val := by
  classical
  have h := filter_map_count A S (H.Adj b.val)
  have he : (S.filter fun a => rel H A B a b) =
      S.filter (fun a => H.Adj b.val a.val) := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      have hh := mem_filter.mp ha
      exact mem_filter.mpr ⟨hh.1, (H.adj_comm a.val b.val).mp hh.2⟩
    · intro ha
      have hh := mem_filter.mp ha
      exact mem_filter.mpr ⟨hh.1, (H.adj_comm a.val b.val).mpr hh.2⟩
  unfold countTo localCount
  rw [he,h]

theorem count_from (H : SimpleGraph V) (A B : Finset V) (T : Finset B) (a : A) :
    (countFrom (rel H A B) T a : ℝ) = localCount H (T.map (valEmb B)) a.val := by
  classical
  unfold countFrom localCount rel
  exact_mod_cast filter_map_count B T (H.Adj a.val)

theorem rn_map (H : SimpleGraph V) (A B : Finset V) (hEq : A.card = B.card)
    (nu : ℝ) (S : Finset A) :
    (rn (rel H A B) nu S).map (valEmb B) = bipRN H B (S.map (valEmb A)) nu := by
  classical
  have hCard : (Fintype.card A : ℝ) = (B.card : ℝ) := by
    rw [Fintype.card_coe,hEq]
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,he⟩ := mem_map.mp hv
    have h' : b.val = v := he
    have hc := (mem_filter.mp hb).2
    rw [count_to H A B S b,hCard,h'] at hc
    exact mem_filter.mpr ⟨h' ▸ b.property,hc⟩
  · intro hv
    have hh := mem_filter.mp hv
    let b : B := ⟨v,hh.1⟩
    refine mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [count_to H A B S b,hCard]
    exact hh.2

theorem relation_robust (H : SimpleGraph V) (A B : Finset V) (hEq : A.card = B.card)
    (nu tau : ℝ) (h : BipRobust H A B nu tau) :
    RelRobust (rel H A B) nu tau := by
  classical
  intro S hlo hhi
  have hlo' : tau*(A.card : ℝ) ≤ ((S.map (valEmb A)).card : ℝ) := by
    simpa only [card_map,Fintype.card_coe] using hlo
  have hhi' : ((S.map (valEmb A)).card : ℝ) ≤ (1-tau)*(A.card : ℝ) := by
    simpa only [card_map,Fintype.card_coe] using hhi
  have hg := h (S.map (valEmb A)) (map_subset A S) hlo' hhi'
  rw [← rn_map H A B hEq nu S,card_map,card_map] at hg
  simpa only [Fintype.card_coe] using hg

theorem localCount_full (H : SimpleGraph V) (T : Finset V) (x : V)
    (h : ∀ y, H.Adj x y → y ∈ T) :
    localCount H T x = (vertexDegree H x : ℝ) := by
  classical
  have he : T.filter (H.Adj x) = univ.filter (H.Adj x) := by
    ext y
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hh => hh.2,fun hh => ⟨h y hh,hh⟩⟩
  simp only [localCount,vertexDegree,he]

theorem degree_from (H : SimpleGraph V) (A B : Finset V)
    (h : ∀ a ∈ A, ∀ v, H.Adj a v → v ∈ B) (a : A) :
    (countFrom (rel H A B) univ a : ℝ) = (vertexDegree H a.val : ℝ) := by
  rw [count_from,univ_map]
  exact localCount_full H B a.val (h a.val a.property)

theorem degree_to (H : SimpleGraph V) (A B : Finset V)
    (h : ∀ b ∈ B, ∀ v, H.Adj b v → v ∈ A) (b : B) :
    (countTo (rel H A B) univ b : ℝ) = (vertexDegree H b.val : ℝ) := by
  rw [count_to,univ_map]
  exact localCount_full H A b.val (h b.val b.property)

theorem neighbors_opposite (H : SimpleGraph V) (c : V → Bool)
    (hB : Bipartite H c) (i : Bool) {x y : V}
    (hx : x ∈ side c i) (hy : H.Adj x y) :
    y ∈ side c (!i) := by
  have hx' := (mem_filter.mp hx).2
  have hn := hB x y hy
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  cases i <;> cases h : c y <;> simp_all

theorem sides_cover (c : V → Bool) (i : Bool) :
    side c i ∪ side c (!i) = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  apply mem_union.mpr
  by_cases hx : c x = i
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hx⟩)
  · right
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    cases i <;> cases hc : c x <;> simp_all

end DenseLovasz.RelationBridge

end

-- From DenseLovasz.PathDecode
section

namespace DenseLovasz.PathDecode

universe u v w
variable {A : Type u} {B : Type v} {V : Type w}

def expand (M : A ≃ B) (left : A → V) (right : B → V) : List A → List V
  | [] => []
  | x :: xs => right (M x) :: left x :: expand M left right xs

theorem mem_expand (M : A ≃ B) (left : A → V) (right : B → V)
    (l : List A) (v : V) :
    v ∈ expand M left right l ↔
      ∃ x ∈ l, v = right (M x) ∨ v = left x := by
  induction l with
  | nil => simp [expand]
  | cons x xs ih =>
    simp only [expand,List.mem_cons,ih]
    constructor
    · rintro (h|h|h)
      · exact ⟨x,Or.inl rfl,Or.inl h⟩
      · exact ⟨x,Or.inl rfl,Or.inr h⟩
      · obtain ⟨y,hy,he⟩ := h
        exact ⟨y,Or.inr hy,he⟩
    · rintro ⟨y,hy,he⟩
      rcases hy with rfl|hy
      · exact he.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr ⟨y,hy,he⟩)

theorem same_source (M : A ≃ B) (left : A → V) (right : B → V)
    (hL : Function.Injective left) (hR : Function.Injective right)
    (hDis : ∀ a b, left a ≠ right b)
    {x y : A} {v : V}
    (hx : v = right (M x) ∨ v = left x)
    (hy : v = right (M y) ∨ v = left y) : x = y := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact M.injective (hR (hx.symm.trans hy))
  · exact False.elim (hDis y (M x) (hy.symm.trans hx))
  · exact False.elim (hDis x (M y) (hx.symm.trans hy))
  · exact hL (hx.symm.trans hy)

theorem expand_nodup (M : A ≃ B) (left : A → V) (right : B → V)
    (hL : Function.Injective left) (hR : Function.Injective right)
    (hDis : ∀ a b, left a ≠ right b) (l : List A) (hl : l.Nodup) :
    (expand M left right l).Nodup := by
  induction l with
  | nil => simp [expand]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hl
    have hnL : left x ∉ expand M left right xs := by
      intro h
      obtain ⟨y,hy,he⟩ := (mem_expand M left right xs (left x)).mp h
      have hxy := same_source M left right hL hR hDis (Or.inr rfl) he
      exact hx (hxy.symm ▸ hy)
    have hnR : right (M x) ∉ expand M left right xs := by
      intro h
      obtain ⟨y,hy,he⟩ := (mem_expand M left right xs (right (M x))).mp h
      have hxy := same_source M left right hL hR hDis (Or.inl rfl) he
      exact hx (hxy.symm ▸ hy)
    change (right (M x) :: left x :: expand M left right xs).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨hnL,ih hxs⟩⟩
    intro h
    rcases List.mem_cons.mp h with h|h
    · exact hDis x (M x) h.symm
    · exact hnR h

theorem expand_disjoint (M : A ≃ B) (left : A → V) (right : B → V)
    (hL : Function.Injective left) (hR : Function.Injective right)
    (hDis : ∀ a b, left a ≠ right b) (l m : List A)
    (h : List.Disjoint l m) :
    List.Disjoint (expand M left right l) (expand M left right m) := by
  intro v hv hw
  obtain ⟨x,hx,he⟩ := (mem_expand M left right l v).mp hv
  obtain ⟨y,hy,hf⟩ := (mem_expand M left right m v).mp hw
  have hxy := same_source M left right hL hR hDis he hf
  exact h hx (hxy.symm ▸ hy)

theorem expand_head (M : A ≃ B) (left : A → V) (right : B → V)
    (x : A) (xs : List A) :
    (expand M left right (x :: xs)).head? = some (right (M x)) := rfl

theorem expand_last (M : A ≃ B) (left : A → V) (right : B → V)
    (l : List A) :
    (expand M left right l).getLast? = l.getLast?.map left := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (right (M x) :: left x :: right (M y) :: left y ::
        expand M left right ys).getLast? = (x :: y :: ys).getLast?.map left
      simpa only [List.getLast?_cons_cons,expand] using ih

theorem expand_chain (G : SimpleGraph V) (r : A → B → Prop)
    (M : A ≃ B) (left : A → V) (right : B → V)
    (hEdge : ∀ a b, r a b → G.Adj (left a) (right b))
    (hM : ∀ a, r a (M a)) (l : List A)
    (hl : l.IsChain (fun x y => r x (M y) ∧ x ≠ y)) :
    (expand M left right l).IsChain G.Adj := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact List.IsChain.cons_cons (hEdge x (M x) (hM x)).symm (.singleton _)
    | cons y ys =>
      have ht := ih hl.tail
      have hxy := hEdge x (M y) hl.rel.1
      change (right (M y) :: left y :: expand M left right ys).IsChain G.Adj at ht
      exact List.IsChain.cons_cons (hEdge x (M x) (hM x)).symm
        (List.IsChain.cons_cons hxy ht)

theorem decode_family (G : SimpleGraph V) (r : A → B → Prop)
    (M : A ≃ B) (left : A → V) (right : B → V)
    (hL : Function.Injective left) (hR : Function.Injective right)
    (hDis : ∀ a b, left a ≠ right b)
    (hCover : ∀ v, (∃ a, left a = v) ∨ (∃ b, right b = v))
    (hEdge : ∀ a b, r a b → G.Adj (left a) (right b))
    (hM : ∀ a, r a (M a))
    {I : Type*} (a : I → A) (b : I → B) (tail : I → List A)
    (hChain : ∀ i, (M.symm (b i) :: tail i).IsChain (fun x y => r x (M y) ∧ x ≠ y))
    (hLast : ∀ i, (M.symm (b i) :: tail i).getLast? = some (a i))
    (hND : ∀ i, (M.symm (b i) :: tail i).Nodup)
    (hSep : ∀ i j, i ≠ j → List.Disjoint (M.symm (b i) :: tail i) (M.symm (b j) :: tail j))
    (hAll : ∀ x, ∃ i, x ∈ M.symm (b i) :: tail i) :
    ∃ P : I → List V,
      (∀ i, (P i).head? = some (right (b i)) ∧ (P i).getLast? = some (left (a i)) ∧
        (P i).Nodup ∧ (P i).IsChain G.Adj) ∧
      (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
      ∀ v, ∃ i, v ∈ P i := by
  let P := fun i => expand M left right (M.symm (b i) :: tail i)
  refine ⟨P,?_,?_,?_⟩
  · intro i
    refine ⟨?_,?_,expand_nodup M left right hL hR hDis _ (hND i),
      expand_chain G r M left right hEdge hM _ (hChain i)⟩
    · change (expand M left right (M.symm (b i) :: tail i)).head? = _
      rw [expand_head,M.apply_symm_apply]
    · change (expand M left right (M.symm (b i) :: tail i)).getLast? = _
      rw [expand_last,hLast i]
      rfl
  · intro i j hij
    exact expand_disjoint M left right hL hR hDis _ _ (hSep i j hij)
  · intro v
    rcases hCover v with ⟨x,hx⟩|⟨y,hy⟩
    · obtain ⟨i,hi⟩ := hAll x
      exact ⟨i,(mem_expand M left right _ v).mpr ⟨x,hi,Or.inr hx.symm⟩⟩
    · obtain ⟨i,hi⟩ := hAll (M.symm y)
      refine ⟨i,(mem_expand M left right _ v).mpr ⟨M.symm y,hi,Or.inl ?_⟩⟩
      rw [M.apply_symm_apply]
      exact hy.symm

end DenseLovasz.PathDecode

end

-- From DenseLovasz.TwoRegular
section

namespace DenseLovasz.TwoRegular

open Finset
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem two_neighbors {v a b : V} (hd : H.degree v = 2)
    (ha : H.Adj v a) (hb : H.Adj v b) (hab : a ≠ b) :
    H.neighborFinset v = {a,b} := by
  classical
  have hSub : ({a,b} : Finset V) ⊆ H.neighborFinset v := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact by simpa only [SimpleGraph.mem_neighborFinset] using ha
    · exact by simpa only [SimpleGraph.mem_neighborFinset] using hb
  have hCard : ({a,b} : Finset V).card = (H.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hd]
    simp [hab]
  exact (Finset.eq_of_subset_of_card_le hSub hCard.ge).symm

theorem cycle_support_closed (hD : ∀ v, H.degree v = 2)
    {root : V} (c : H.Walk root root) (hc : c.IsCycle)
    {v w : V} (hv : v ∈ c.support) (hvw : H.Adj v w) :
    w ∈ c.support := by
  classical
  let q := c.rotate v hv
  have hq : q.IsCycle := hc.rotate hv
  have hA : H.Adj v q.snd := q.adj_snd hq.not_nil
  have hB : H.Adj v q.penultimate := (q.adj_penultimate hq.not_nil).symm
  have hNe : q.snd ≠ q.penultimate := hq.snd_ne_penultimate
  have hNeighbors := two_neighbors H (hD v) hA hB hNe
  have hw : w ∈ H.neighborFinset v := by simpa only [SimpleGraph.mem_neighborFinset] using hvw
  rw [hNeighbors] at hw
  simp only [mem_insert,mem_singleton] at hw
  have hqMem : w ∈ q.support := by
    rcases hw with hw|hw
    · rw [hw]
      exact List.mem_of_mem_tail (q.snd_mem_tail_support hq.not_nil)
    · rw [hw]
      exact List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hq.not_nil)
  exact (c.mem_support_rotate_iff v hv).mp hqMem

theorem propagate {P : V → Prop}
    (hP : ∀ x y, P x → H.Adj x y → P y)
    {x y : V} (p : H.Walk x y) (hx : P x) : P y := by
  induction p with
  | nil => exact hx
  | cons h p ih => exact ih (hP _ _ hx h)

theorem hamiltonian_of_connected_two_regular
    (hConn : H.Connected) (hD : ∀ v, H.degree v = 2) :
    H.IsHamiltonian := by
  classical
  intro hNotOne
  letI : Nonempty V := hConn.nonempty
  have hCardPos : 0 < Fintype.card V := Fintype.card_pos
  have hCard : 1 < Fintype.card V := by omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hCard
  have hCycle : ∃ x : V, ∃ c : H.Walk x x, c.IsCycle := by
    by_contra hNone
    have hAcyc : H.IsAcyclic := by
      intro x c hc
      exact hNone ⟨x,c,hc⟩
    have hTree : H.IsTree := ⟨hConn,hAcyc⟩
    obtain ⟨x,hx⟩ := hTree.exists_vert_degree_one_of_nontrivial
    have hd := hD x
    omega
  obtain ⟨x,c,hc⟩ := hCycle
  have hClosed : ∀ v w, v ∈ c.support → H.Adj v w → w ∈ c.support :=
    fun v w hv hw => cycle_support_closed H hD c hc hv hw
  have hAll : ∀ w, w ∈ c.support := by
    intro w
    obtain ⟨p⟩ := hConn.preconnected x w
    exact propagate H hClosed p c.start_mem_support
  have hTailAll : ∀ w, w ∈ c.tail.support := by
    intro w
    by_cases hw : w = x
    · rw [hw]
      exact c.tail.end_mem_support
    · rw [SimpleGraph.Walk.support_tail_of_not_nil c hc.not_nil]
      have hCons := SimpleGraph.Walk.cons_support_tail (p := c) hc.not_nil
      have hh := hAll w
      rw [← hCons, List.mem_cons] at hh
      rcases hh with h|h
      · exact False.elim (hw h)
      · rwa [SimpleGraph.Walk.support_tail_of_not_nil c hc.not_nil] at h
  exact ⟨x,c,⟨hc,hc.isPath_tail.isHamiltonian_of_mem hTailAll⟩⟩

end DenseLovasz.TwoRegular

end

-- From DenseLovasz.CircuitFusion
section

namespace DenseLovasz.CircuitFusion
open Finset
open scoped Classical
universe u v
variable {T : Type u} [DecidableEq T]

def Closed (p : T → T) (S : Finset T) : Prop :=
  ∀ x ∈ S, p x ∈ S

theorem closed_inter (p : T → T) {S A : Finset T}
    (hS : Closed p S) (hA : Closed p A) : Closed p (S ∩ A) := by
  intro x hx
  have h := mem_inter.mp hx
  exact mem_inter.mpr ⟨hS x h.1,hA x h.2⟩

theorem outside_closed (p : T → T) (hp : Function.Involutive p)
    {S : Finset T} (hS : Closed p S) {x : T} (hx : x ∉ S) :
    p x ∉ S := by
  intro h
  exact hx (by simpa only [hp x] using hS (p x) h)

theorem closed_compl [Fintype T] (p : T → T) (hp : Function.Involutive p)
    {S : Finset T} (hS : Closed p S) : Closed p Sᶜ := by
  intro x hx
  exact mem_compl.mpr (outside_closed p hp hS (mem_compl.mp hx))

theorem closed_even (p : T → T) (hp : Function.Involutive p)
    (hNo : ∀ x, p x ≠ x) (S : Finset T) (hS : Closed p S) :
    ∃ k : ℕ, S.card = 2*k := by
  classical
  have aux : ∀ n : ℕ, ∀ A : Finset T, A.card = n →
      Closed p A → ∃ k : ℕ, A.card = 2*k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hCard hA
      by_cases hEmpty : A = ∅
      · exact ⟨0,by simp [hEmpty]⟩
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hEmpty
      have hpx := hA x hx
      have hx' : p x ∈ A.erase x := mem_erase.mpr ⟨hNo x,hpx⟩
      let R := (A.erase x).erase (p x)
      have h1 := card_erase_add_one hx
      have h2 := card_erase_add_one hx'
      have hRcard : R.card+2 = A.card := by
        change ((A.erase x).erase (p x)).card+2 = A.card
        omega
      have hR : Closed p R := by
        intro z hz
        have hz1 := mem_erase.mp hz
        have hz2 := mem_erase.mp hz1.2
        have hNotX : p z ≠ x := by
          intro h
          apply hz1.1
          simpa only [hp z] using congrArg p h
        have hNotPX : p z ≠ p x := fun h => hz2.1 (hp.injective h)
        exact mem_erase.mpr ⟨hNotPX,mem_erase.mpr ⟨hNotX,hA z hz2.2⟩⟩
      obtain ⟨k,hk⟩ := ih R.card (by omega) R rfl hR
      exact ⟨k+1,by omega⟩
  exact aux S.card S rfl hS

theorem one_escape_impossible (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ x, e x ≠ x) (hpNo : ∀ x, p x ≠ x)
    (S : Finset T) (hE : Closed e S) (x : T)
    (hx : x ∈ S) (hpx : p x ∉ S)
    (hRest : ∀ z ∈ S, z ≠ x → p z ∈ S) : False := by
  classical
  have hErase : Closed p (S.erase x) := by
    intro z hz
    have hh := mem_erase.mp hz
    have hn : p z ≠ x := by
      intro h
      apply hpx
      have heq : z = p x := by simpa only [hp z] using congrArg p h
      exact heq ▸ hh.2
    exact mem_erase.mpr ⟨hn,hRest z hh.2 hh.1⟩
  obtain ⟨a,ha⟩ := closed_even e he heNo S hE
  obtain ⟨b,hb⟩ := closed_even p hp hpNo (S.erase x) hErase
  have hc := card_erase_add_one hx
  omega

theorem closed_inter_two_exceptions (e p q : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ x, e x ≠ x) (hpNo : ∀ x, p x ≠ x)
    (A S : Finset T) (hEA : Closed e A) (hPA : Closed p A)
    (hES : Closed e S) (hQS : Closed q S) (x : T)
    (hAgree : ∀ z ∈ A, z ≠ x → z ≠ p x → q z = p z) :
    Closed p (A ∩ S) := by
  classical
  let W := A ∩ S
  have hEW : Closed e W := closed_inter e hEA hES
  have hNormal (z : T) (hz : z ∈ W) (h1 : z ≠ x) (h2 : z ≠ p x) :
      p z ∈ W := by
    have hh := mem_inter.mp hz
    have hq := hQS z hh.2
    rw [hAgree z hh.1 h1 h2] at hq
    exact mem_inter.mpr ⟨hPA z hh.1,hq⟩
  have hPair : x ∈ W ↔ p x ∈ W := by
    constructor
    · intro hx
      by_contra hn
      apply one_escape_impossible e p he hp heNo hpNo W hEW x hx hn
      intro z hz hne
      exact hNormal z hz hne (fun h => hn (h ▸ hz))
    · intro hx
      by_contra hn
      have hOut : p (p x) ∉ W := by simpa only [hp x] using hn
      apply one_escape_impossible e p he hp heNo hpNo W hEW (p x) hx hOut
      intro z hz hne
      exact hNormal z hz (fun h => hn (h ▸ hz)) hne
  intro z hz
  by_cases hzx : z = x
  · subst z
    exact hPair.mp hz
  by_cases hzpx : z = p x
  · rw [hzpx,hp x]
    exact hPair.mpr (hzpx ▸ hz)
  exact hNormal z hz hzx hzpx

def switch (p : T → T) (x y z : T) : T :=
  Equiv.swap x y (p (Equiv.swap x y z))

theorem switch_invol (p : T → T) (hp : Function.Involutive p) (x y : T) :
    Function.Involutive (switch p x y) := by
  intro z
  simp only [switch, Equiv.swap_apply_self]
  rw [hp (Equiv.swap x y z), Equiv.swap_apply_self]

theorem switch_other (p : T → T) (hp : Function.Involutive p)
    (x y z : T) (hx : z ≠ x) (hy : z ≠ y)
    (hpx : z ≠ p x) (hpy : z ≠ p y) :
    switch p x y z = p z := by
  have h1 : p z ≠ x := by
    intro h
    exact hpx (by simpa only [hp z] using congrArg p h)
  have h2 : p z ≠ y := by
    intro h
    exact hpy (by simpa only [hp z] using congrArg p h)
  unfold switch
  rw [Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem switch_at_left (p : T → T) (x y : T)
    (h1 : p y ≠ x) (h2 : p y ≠ y) : switch p x y x = p y := by
  unfold switch
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem swap_preserves {B : Type v} (f : T → B) (x y : T)
    (h : f x = f y) (z : T) : f (Equiv.swap x y z) = f z := by
  by_cases hz : z = x
  · subst z
    rw [Equiv.swap_apply_left,h]
  by_cases hz' : z = y
  · subst z
    rw [Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hz hz']

structure Valid {B : Type v} (block : T → B) (color : T → Bool)
    (p : T → T) : Prop where
  invol : Function.Involutive p
  within : ∀ x, block (p x) = block x
  flip : ∀ x, color (p x) ≠ color x

theorem Valid.nofix {B : Type v} {block : T → B} {color : T → Bool}
    {p : T → T} (h : Valid block color p) (x : T) : p x ≠ x :=
  fun he => h.flip x (congrArg color he)

theorem switch_valid {B : Type v} (block : T → B) (color : T → Bool)
    (p : T → T) (hp : Valid block color p) (x y : T)
    (hb : block x = block y) (hc : color x = color y) :
    Valid block color (switch p x y) := by
  refine ⟨switch_invol p hp.invol x y,?_,?_⟩
  · intro z
    unfold switch
    rw [swap_preserves block x y hb, hp.within, swap_preserves block x y hb]
  · intro z
    unfold switch
    rw [swap_preserves color x y hc]
    have h := hp.flip (Equiv.swap x y z)
    rw [swap_preserves color x y hc] at h
    exact h

variable [Fintype T]

noncomputable def cuts (e p : T → T) : Finset (Finset T) :=
  univ.filter fun S => Closed e S ∧ Closed p S

theorem new_closed_old_closed (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ x, e x ≠ x) (hpNo : ∀ x, p x ≠ x)
    (A S : Finset T) (hEA : Closed e A) (hPA : Closed p A)
    (hES : Closed e S) (x y : T) (hx : x ∈ A) (hy : y ∉ A)
    (hNew : Closed (switch p x y) S) : Closed p S := by
  classical
  have hpx := hPA x hx
  have hpy := outside_closed p hp hPA hy
  have h1 : Closed p (A ∩ S) := by
    apply closed_inter_two_exceptions e p (switch p x y) he hp heNo hpNo
      A S hEA hPA hES hNew x
    intro z hz hzx hzpx
    exact switch_other p hp x y z hzx (fun h => hy (h ▸ hz))
      hzpx (fun h => hpy (h ▸ hz))
  have h2 : Closed p (Aᶜ ∩ S) := by
    apply closed_inter_two_exceptions e p (switch p x y) he hp heNo hpNo
      Aᶜ S (closed_compl e he hEA) (closed_compl p hp hPA) hES hNew y
    intro z hz hzy hzpy
    exact switch_other p hp x y z
      (fun h => (mem_compl.mp hz) (h.symm ▸ hx)) hzy
      (fun h => (mem_compl.mp hz) (h.symm ▸ hpx)) hzpy
  intro z hz
  by_cases hzA : z ∈ A
  · exact (mem_inter.mp (h1 z (mem_inter.mpr ⟨hzA,hz⟩))).2
  · exact (mem_inter.mp (h2 z (mem_inter.mpr ⟨mem_compl.mpr hzA,hz⟩))).2

theorem switch_decreases (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ x, e x ≠ x) (hpNo : ∀ x, p x ≠ x)
    (A : Finset T) (hEA : Closed e A) (hPA : Closed p A)
    (x y : T) (hx : x ∈ A) (hy : y ∉ A) :
    (cuts e (switch p x y)).card < (cuts e p).card := by
  classical
  have hOld : A ∈ cuts e p := mem_filter.mpr ⟨mem_univ _,hEA,hPA⟩
  have hpy := outside_closed p hp hPA hy
  have hpyx : p y ≠ x := fun h => hpy (h.symm ▸ hx)
  have hLost : A ∉ cuts e (switch p x y) := by
    intro h
    have hh := (mem_filter.mp h).2.2 x hx
    rw [switch_at_left p x y hpyx (hpNo y)] at hh
    exact hpy hh
  have hSub : cuts e (switch p x y) ⊆ (cuts e p).erase A := by
    intro S hS
    have hh := (mem_filter.mp hS).2
    refine mem_erase.mpr ⟨fun h => hLost (h ▸ hS),mem_filter.mpr ⟨mem_univ _,hh.1,?_⟩⟩
    exact new_closed_old_closed e p he hp heNo hpNo A S hEA hPA hh.1 x y hx hy hh.2
  have hCard := card_le_card hSub
  have hErase := card_erase_add_one hOld
  omega

theorem exists_connected_pairing {B : Type v} (block : T → B)
    (color : T → Bool) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ x, e x ≠ x)
    (hGlobal : ∀ S : Finset T, Closed e S →
      (∀ x ∈ S, ∀ y, block x = block y → y ∈ S) →
      S = ∅ ∨ S = univ)
    (p0 : T → T) (hp0 : Valid block color p0) :
    ∃ p : T → T, Valid block color p ∧
      ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ := by
  classical
  have aux : ∀ n : ℕ, ∀ p : T → T, Valid block color p →
      (cuts e p).card = n →
      ∃ q : T → T, Valid block color q ∧
        ∀ S : Finset T, Closed e S → Closed q S → S = ∅ ∨ S = univ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp hn
      by_cases hDone : ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ
      · exact ⟨p,hp,hDone⟩
      have hBad : ∃ S : Finset T, Closed e S ∧ Closed p S ∧
          ¬ (S = ∅ ∨ S = univ) := by
        by_contra h
        apply hDone
        intro S hES hPS
        by_contra hS
        exact h ⟨S,hES,hPS,hS⟩
      obtain ⟨A,hEA,hPA,hA⟩ := hBad
      have hMix : ∃ x ∈ A, ∃ y, y ∉ A ∧ block x = block y := by
        by_contra h
        apply hA
        apply hGlobal A hEA
        intro x hx y hxy
        by_contra hy
        exact h ⟨x,hx,y,hy,hxy⟩
      obtain ⟨x,hx,y,hy,hxy⟩ := hMix
      have hChoice : ∃ z, z ∉ A ∧ block x = block z ∧ color x = color z := by
        by_cases hColor : color x = color y
        · exact ⟨y,hy,hxy,hColor⟩
        refine ⟨p y,outside_closed p hp.invol hPA hy,hxy.trans (hp.within y).symm,?_⟩
        have hFlip := hp.flip y
        cases h1 : color x <;> cases h2 : color y <;> cases h3 : color (p y) <;> simp_all
      obtain ⟨z,hz,hBlock,hColor⟩ := hChoice
      let q := switch p x z
      have hq : Valid block color q := switch_valid block color p hp x z hBlock hColor
      have hDecrease := switch_decreases e p he hp.invol heNo hp.nofix A hEA hPA x z hx hz
      change (cuts e q).card < (cuts e p).card at hDecrease
      exact ih (cuts e q).card (by omega) q hq rfl
  exact aux (cuts e p0).card p0 hp0 rfl

end DenseLovasz.CircuitFusion

end

-- From DenseLovasz.PhysicalSplice
section

namespace DenseLovasz.PhysicalSplice
open Finset SimpleGraph CircuitFusion
open scoped Classical
universe u v w
variable {V : Type u} {T : Type v} {I : Type w}
variable [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

theorem path_adj_index {G : SimpleGraph V} {a b : V}
    (P : G.Walk a b) (hP : P.IsPath) (j : ℕ) (hj : j ≤ P.length) (z : V) :
    P.toSubgraph.Adj (P.getVert j) z ↔
      (0 < j ∧ z = P.getVert (j-1)) ∨
      (j < P.length ∧ z = P.getVert (j+1)) := by
  constructor
  · intro h
    obtain ⟨k,he,hk⟩ := (P.toSubgraph_adj_iff).mp h
    rcases Sym2.eq_iff.mp he with h'|h'
    · have hkj : k = j := hP.getVert_injOn hk.le hj h'.1
      right
      subst k
      exact ⟨hk,h'.2.symm⟩
    · have hkj : k+1 = j := hP.getVert_injOn (show k+1 ≤ P.length by omega) hj h'.2
      left
      have heq : j-1 = k := by omega
      exact ⟨by omega,by rw [heq]; exact h'.1.symm⟩
  · rintro (⟨hpos,rfl⟩|⟨hlt,rfl⟩)
    · have hk : j-1 < P.length := by omega
      have he : j-1+1 = j := by omega
      have h := P.toSubgraph_adj_getVert hk
      rw [he] at h
      exact h.symm
    · exact P.toSubgraph_adj_getVert hlt

theorem degree_two_of_neighbors (H : SimpleGraph V) [DecidableRel H.Adj]
    (x a b : V) (hne : a ≠ b)
    (h : ∀ z, H.Adj x z ↔ z = a ∨ z = b) :
    H.degree x = 2 := by
  classical
  have hEq : H.neighborFinset x = {a,b} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset,h z]
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hEq]
  simp [hne]

def unionGraph (G : SimpleGraph V) (emb : T → V) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hEmb : Function.Injective emb) (a b : I → T)
    (P : ∀ i, G.Walk (emb (a i)) (emb (b i))) : SimpleGraph V where
  Adj x y := (∃ i, (P i).toSubgraph.Adj x y) ∨
    ∃ t, x = emb t ∧ y = emb (e t)
  symm.symm x y h := by
    rcases h with ⟨i,hi⟩|⟨t,ht,ht'⟩
    · exact Or.inl ⟨i,hi.symm⟩
    · exact Or.inr ⟨e t,ht',by rw [he t]; exact ht⟩
  loopless.irrefl x h := by
    rcases h with ⟨i,hi⟩|⟨t,ht,ht'⟩
    · exact G.irrefl ((P i).toSubgraph.adj_sub hi)
    · exact heNo t (hEmb (ht'.symm.trans ht))

theorem union_le (G : SimpleGraph V) (emb : T → V) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hEmb : Function.Injective emb) (a b : I → T)
    (P : ∀ i, G.Walk (emb (a i)) (emb (b i)))
    (hExt : ∀ t, G.Adj (emb t) (emb (e t))) :
    unionGraph G emb e he heNo hEmb a b P ≤ G := by
  intro x y h
  rcases h with ⟨i,hi⟩|⟨t,rfl,rfl⟩
  · exact (P i).toSubgraph.adj_sub hi
  · exact hExt t

theorem degree_union (G : SimpleGraph V) (emb : T → V) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hEmb : Function.Injective emb) (a b : I → T)
    (P : ∀ i, G.Walk (emb (a i)) (emb (b i)))
    (hEnds : ∀ t, ∃ i, t = a i ∨ t = b i)
    (hPath : ∀ i, (P i).IsPath) (hLen : ∀ i, 0 < (P i).length)
    (hSep : ∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support)
    (hAll : ∀ v, ∃ i, v ∈ (P i).support)
    (hOutside : ∀ t i, emb t ∈ (P i).support → emb (e t) ∉ (P i).support) :
    ∀ v, let H := unionGraph G emb e he heNo hEmb a b P
      haveI : DecidableRel H.Adj := Classical.decRel _
      H.degree v = 2 := by
  classical
  let H := unionGraph G emb e he heNo hEmb a b P
  letI : DecidableRel H.Adj := Classical.decRel _
  intro v
  change H.degree v = 2
  obtain ⟨i,hi⟩ := hAll v
  obtain ⟨j,hjv,hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hi
  let W := P i
  have hUnique : ∀ k, v ∈ (P k).support → k = i := by
    intro k hk
    by_contra hne
    exact hSep k i hne hk hi
  have hTerm : ∀ t, emb t = v → t = a i ∨ t = b i := by
    intro t ht
    obtain ⟨k,hk⟩ := hEnds t
    have hMem : emb t ∈ (P k).support := by
      rcases hk with ht'|ht'
      · rw [ht']; exact (P k).start_mem_support
      · rw [ht']; exact (P k).end_mem_support
    rw [ht] at hMem
    have hki := hUnique k hMem
    simpa only [hki] using hk
  have hAdj : ∀ z, H.Adj v z ↔
      ((0 < j ∧ z = W.getVert (j-1)) ∨
        (j < W.length ∧ z = W.getVert (j+1))) ∨
      (∃ t, v = emb t ∧ z = emb (e t)) := by
    intro z
    constructor
    · intro h
      rcases h with ⟨k,hk⟩|h
      · have hki := hUnique k (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hk)
        subst k
        left
        apply (path_adj_index W (hPath i) j hj z).mp
        simpa only [W,hjv] using hk
      · exact Or.inr h
    · rintro (h|h)
      · left
        refine ⟨i,?_⟩
        have hh := (path_adj_index W (hPath i) j hj z).mpr h
        simpa only [W,hjv] using hh
      · exact Or.inr h
  have ha0 : W.getVert 0 = emb (a i) := W.getVert_zero
  have hbL : W.getVert W.length = emb (b i) := W.getVert_length
  have hPositive : 0 < W.length := hLen i
  by_cases h0 : j = 0
  · have hvA : v = emb (a i) := by rw [h0] at hjv; exact hjv.symm.trans ha0
    have hNext : W.getVert 1 ≠ emb (e (a i)) := by
      intro h
      apply hOutside (a i) i (P i).start_mem_support
      rw [← h]
      exact W.getVert_mem_support 1
    apply degree_two_of_neighbors H v (W.getVert 1) (emb (e (a i))) hNext
    intro z
    rw [hAdj z,h0]
    have hExternal : (∃ t, v = emb t ∧ z = emb (e t)) ↔ z = emb (e (a i)) := by
      constructor
      · rintro ⟨t,ht,hz⟩
        have hta : t = a i := hEmb (ht.symm.trans hvA)
        simpa only [hta] using hz
      · exact fun h => ⟨a i,hvA,h⟩
    rw [hExternal]
    simp [hPositive]
  by_cases hLast : j = W.length
  · have hvB : v = emb (b i) := by
      have hJ : W.getVert j = v := hjv
      rw [hLast] at hJ
      exact hJ.symm.trans hbL
    have hPrev : W.getVert (j-1) ≠ emb (e (b i)) := by
      intro h
      apply hOutside (b i) i (P i).end_mem_support
      rw [← h]
      exact W.getVert_mem_support (j-1)
    apply degree_two_of_neighbors H v (W.getVert (j-1)) (emb (e (b i))) hPrev
    intro z
    rw [hAdj z]
    have hExternal : (∃ t, v = emb t ∧ z = emb (e t)) ↔ z = emb (e (b i)) := by
      constructor
      · rintro ⟨t,ht,hz⟩
        have htb : t = b i := hEmb (ht.symm.trans hvB)
        simpa only [htb] using hz
      · exact fun h => ⟨b i,hvB,h⟩
    rw [hExternal]
    have hjpos : 0 < j := by omega
    have hNot : ¬ j < W.length := by omega
    simp [hjpos,hNot]
  · have hjpos : 0 < j := by omega
    have hjlt : j < W.length := by
      change j ≤ W.length at hj
      omega
    have hNoTerm : ∀ t, v ≠ emb t := by
      intro t ht
      rcases hTerm t ht.symm with hta|htb
      · have hh : W.getVert j = W.getVert 0 :=
          hjv.trans (ht.trans ((congrArg emb hta).trans ha0.symm))
        exact h0 ((hPath i).getVert_injOn hj (Nat.zero_le _) hh)
      · have hh : W.getVert j = W.getVert W.length :=
          hjv.trans (ht.trans ((congrArg emb htb).trans hbL.symm))
        exact hLast ((hPath i).getVert_injOn hj (show W.length ≤ (P i).length by rfl) hh)
    have hNe : W.getVert (j-1) ≠ W.getVert (j+1) := by
      intro h
      have heq := (hPath i).getVert_injOn
        (show j-1 ≤ W.length by omega) (show j+1 ≤ W.length by omega) h
      omega
    apply degree_two_of_neighbors H v (W.getVert (j-1)) (W.getVert (j+1)) hNe
    intro z
    rw [hAdj z]
    have hn : ¬ ∃ t, v = emb t ∧ z = emb (e t) := by
      rintro ⟨t,ht,_⟩
      exact hNoTerm t ht
    simp [hjpos,hjlt,hn]

theorem connected_union (G : SimpleGraph V) [Nonempty T]
    (emb : T → V) (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ t, e t ≠ t) (hEmb : Function.Injective emb)
    (a b : I → T) (P : ∀ i, G.Walk (emb (a i)) (emb (b i)))
    (hPairs : ∀ i, p (a i) = b i)
    (hEnds : ∀ t, ∃ i, t = a i ∨ t = b i)
    (hAll : ∀ v, ∃ i, v ∈ (P i).support)
    (hCut : ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ) :
    (unionGraph G emb e he heNo hEmb a b P).Connected := by
  classical
  let H := unionGraph G emb e he heNo hEmb a b P
  let t0 := Classical.choice ‹Nonempty T›
  have hAlong : ∀ i j, j ≤ (P i).length →
      H.Reachable (emb (a i)) ((P i).getVert j) := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [SimpleGraph.Walk.getVert_zero]
    | succ j ih =>
      intro hj
      have hEdge : H.Adj ((P i).getVert j) ((P i).getVert (j+1)) :=
        Or.inl ⟨i,(P i).toSubgraph_adj_getVert (by omega)⟩
      exact (ih (by omega)).trans hEdge.reachable
  have hPath : ∀ i, H.Reachable (emb (a i)) (emb (b i)) := by
    intro i
    have h := hAlong i (P i).length le_rfl
    rwa [SimpleGraph.Walk.getVert_length] at h
  have hExt : ∀ t, H.Reachable (emb t) (emb (e t)) := by
    intro t
    have h : H.Adj (emb t) (emb (e t)) := Or.inr ⟨t,rfl,rfl⟩
    exact h.reachable
  have hLocal : ∀ t, H.Reachable (emb t) (emb (p t)) := by
    intro t
    obtain ⟨i,hi⟩ := hEnds t
    rcases hi with hi|hi
    · rw [hi,hPairs i]
      exact hPath i
    · have hBack : p (b i) = a i := by rw [← hPairs i,hp (a i)]
      rw [hi,hBack]
      exact (hPath i).symm
  let S : Finset T := univ.filter fun t => H.Reachable (emb t0) (emb t)
  have hES : Closed e S := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).trans (hExt t)⟩
  have hPS : Closed p S := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).trans (hLocal t)⟩
  have ht0 : t0 ∈ S := mem_filter.mpr ⟨mem_univ _,⟨SimpleGraph.Walk.nil⟩⟩
  have hS : S = univ := by
    rcases hCut S hES hPS with h|h
    · rw [h] at ht0
      simp at ht0
    · exact h
  have hReach : ∀ v, H.Reachable (emb t0) v := by
    intro v
    obtain ⟨i,hi⟩ := hAll v
    obtain ⟨j,hjv,hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hi
    have ht : a i ∈ S := by rw [hS]; exact mem_univ _
    have h := (mem_filter.mp ht).2
    have hh := hAlong i j hj
    rw [hjv] at hh
    exact h.trans hh
  exact { preconnected := fun x y => (hReach x).symm.trans (hReach y)
          nonempty := ⟨emb t0⟩ }

theorem hamiltonian_splice (G : SimpleGraph V) [Nonempty T]
    (emb : T → V) (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ t, e t ≠ t) (hEmb : Function.Injective emb)
    (a b : I → T) (P : ∀ i, G.Walk (emb (a i)) (emb (b i)))
    (hPairs : ∀ i, p (a i) = b i)
    (hEnds : ∀ t, ∃ i, t = a i ∨ t = b i)
    (hPath : ∀ i, (P i).IsPath) (hLen : ∀ i, 0 < (P i).length)
    (hSep : ∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support)
    (hAll : ∀ v, ∃ i, v ∈ (P i).support)
    (hExt : ∀ t, G.Adj (emb t) (emb (e t)))
    (hOutside : ∀ t i, emb t ∈ (P i).support → emb (e t) ∉ (P i).support)
    (hCut : ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ) :
    G.IsHamiltonian := by
  classical
  let H := unionGraph G emb e he heNo hEmb a b P
  letI : DecidableRel H.Adj := Classical.decRel _
  have hConn : H.Connected := connected_union G emb e p he hp heNo hEmb a b P hPairs hEnds hAll hCut
  have hD : ∀ v, H.degree v = 2 := degree_union G emb e he heNo hEmb a b P hEnds hPath hLen hSep hAll hOutside
  exact (TwoRegular.hamiltonian_of_connected_two_regular H hConn hD).mono
    (union_le G emb e he heNo hEmb a b P hExt)

end DenseLovasz.PhysicalSplice

end

-- From DenseLovasz.PairingInput
section

namespace DenseLovasz.PairingInput
open Finset CircuitFusion SimpleGraph
open scoped Classical
universe u v
variable {T : Type u} {B : Type v}
variable [Fintype T] [DecidableEq T]

abbrev Fiber (block : T → B) (color : T → Bool) (b : B) (c : Bool) :=
  {t : T // block t = b ∧ color t = c}

noncomputable instance fiberFintype (block : T → B) (color : T → Bool)
    (b : B) (c : Bool) : Fintype (Fiber block color b c) :=
  Fintype.ofFinite _

theorem pairing_of_balance (block : T → B) (color : T → Bool)
    (hBalance : ∀ b, Fintype.card (Fiber block color b false) =
      Fintype.card (Fiber block color b true)) :
    ∃ p : T → T, Valid block color p := by
  classical
  let M : ∀ b : B, Fiber block color b false ≃ Fiber block color b true :=
    fun b => Fintype.equivOfCardEq (hBalance b)
  let p : T → T := fun t =>
    if h : color t = false then
      (M (block t) ⟨t,rfl,h⟩).val
    else
      ((M (block t)).symm ⟨t,rfl,by
        cases hc : color t
        · exact False.elim (h hc)
        · rfl⟩).val
  have h0 (b : B) (x : Fiber block color b false) :
      p x.val = (M b x).val := by
    rcases x with ⟨x,hx,hc⟩
    subst b
    simp [p,hc]
  have h1 (b : B) (x : Fiber block color b true) :
      p x.val = ((M b).symm x).val := by
    rcases x with ⟨x,hx,hc⟩
    subst b
    simp [p,hc]
  refine ⟨p,⟨?_,?_,?_⟩⟩
  · intro t
    cases hc : color t
    · let x : Fiber block color (block t) false := ⟨t,rfl,hc⟩
      change p (p x.val) = x.val
      rw [h0 (block t) x,h1 (block t) (M (block t) x),Equiv.symm_apply_apply]
    · let x : Fiber block color (block t) true := ⟨t,rfl,hc⟩
      change p (p x.val) = x.val
      rw [h1 (block t) x,h0 (block t) ((M (block t)).symm x),Equiv.apply_symm_apply]
  · intro t
    cases hc : color t
    · let x : Fiber block color (block t) false := ⟨t,rfl,hc⟩
      change block (p x.val) = block t
      rw [h0 (block t) x]
      exact (M (block t) x).property.1
    · let x : Fiber block color (block t) true := ⟨t,rfl,hc⟩
      change block (p x.val) = block t
      rw [h1 (block t) x]
      exact ((M (block t)).symm x).property.1
  · intro t
    cases hc : color t
    · let x : Fiber block color (block t) false := ⟨t,rfl,hc⟩
      change color (p x.val) ≠ false
      rw [h0 (block t) x,(M (block t) x).property.2]
      decide
    · let x : Fiber block color (block t) true := ⟨t,rfl,hc⟩
      change color (p x.val) ≠ true
      rw [h1 (block t) x,((M (block t)).symm x).property.2]
      decide

theorem quotient_cut (Q : SimpleGraph B) (hConn : Q.Preconnected)
    (block : T → B) (e : T → T)
    (hEdge : ∀ b c, Q.Adj b c → ∃ t : T, block t = b ∧ block (e t) = c)
    (S : Finset T) (hE : Closed e S)
    (hWhole : ∀ x ∈ S, ∀ y, block x = block y → y ∈ S) :
    S = ∅ ∨ S = univ := by
  classical
  by_cases hEmpty : S = ∅
  · exact Or.inl hEmpty
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hEmpty
  let P : B → Prop := fun b => ∀ t : T, block t = b → t ∈ S
  have hRoot : P (block x) := by
    intro t ht
    exact hWhole x hx t ht.symm
  have hStep : ∀ b c, P b → Q.Adj b c → P c := by
    intro b c hb hbc t ht
    obtain ⟨z,hzb,hzc⟩ := hEdge b c hbc
    have hz := hb z hzb
    exact hWhole (e z) (hE z hz) t (hzc.trans ht.symm)
  have hPropagate : ∀ {b c}, Q.Walk b c → P b → P c := by
    intro b c w
    induction w with
    | nil => exact fun h => h
    | cons h w ih =>
      intro hb
      exact ih (hStep _ _ hb h)
  right
  apply eq_univ_of_forall
  intro t
  obtain ⟨w⟩ := hConn (block x) (block t)
  exact hPropagate w hRoot t rfl

theorem pairing_of_connected_quotient (Q : SimpleGraph B) (hConn : Q.Preconnected)
    (block : T → B) (color : T → Bool) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hEdge : ∀ b c, Q.Adj b c → ∃ t : T, block t = b ∧ block (e t) = c)
    (hBalance : ∀ b, Fintype.card (Fiber block color b false) =
      Fintype.card (Fiber block color b true)) :
    ∃ p : T → T, Valid block color p ∧
      ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ := by
  obtain ⟨p0,hp0⟩ := pairing_of_balance block color hBalance
  exact exists_connected_pairing block color e he heNo
    (fun S hE hWhole => quotient_cut Q hConn block e hEdge S hE hWhole) p0 hp0

end DenseLovasz.PairingInput

end

-- From DenseLovasz.BlockRouting
section

namespace DenseLovasz.BlockRouting
open Finset SimpleGraph
open DenseLovasz.CircuitFusion DenseLovasz.PairingInput
open scoped Classical
universe u v w
variable {V : Type u} {T : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

def LocalRoutes (G : SimpleGraph V) (blockOf : V → B)
    (emb : T → V) (block : T → B) (color : T → Bool)
    (p : T → T) (b : B) : Prop :=
  ∃ P : ∀ i : Fiber block color b false, G.Walk (emb i.val) (emb (p i.val)),
    (∀ i, (P i).IsPath) ∧
    (∀ i v, v ∈ (P i).support → blockOf v = b) ∧
    (∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support) ∧
    (∀ v, blockOf v = b → ∃ i, v ∈ (P i).support)

theorem local_index_nonempty (block : T → B) (color : T → Bool)
    (p : T → T) (hp : Valid block color p)
    (b : B) (hHas : ∃ t, block t = b) :
    Nonempty (Fiber block color b false) := by
  obtain ⟨t,ht⟩ := hHas
  cases hc : color t
  · exact ⟨⟨t,ht,hc⟩⟩
  · have hFlip := hp.flip t
    have hFalse : color (p t) = false := by
      cases h : color (p t) <;> simp_all
    exact ⟨⟨p t,(hp.within t).trans ht,hFalse⟩⟩

theorem local_index_card (block : T → B) (color : T → Bool) (b : B) :
    Fintype.card (Fiber block color b false) ≤ Fintype.card T :=
  Fintype.card_le_of_injective (fun i : Fiber block color b false => i.val)
    Subtype.val_injective

theorem assemble (G : SimpleGraph V) [Nonempty T]
    (blockOf : V → B) (emb : T → V) (block : T → B) (color : T → Bool)
    (e p : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hp : Valid block color p)
    (hEmb : Function.Injective emb)
    (hLabel : ∀ t, blockOf (emb t) = block t)
    (hDifferent : ∀ t, block t ≠ block (e t))
    (hExt : ∀ t, G.Adj (emb t) (emb (e t)))
    (hCuts : ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ)
    (hLocal : ∀ b, LocalRoutes G blockOf emb block color p b) :
    G.IsHamiltonian := by
  classical
  unfold LocalRoutes at hLocal
  choose R hR using hLocal
  let I := Σ b : B, Fiber block color b false
  let a : I → T := fun i => i.2.val
  let z : I → T := fun i => p (a i)
  let P : ∀ i : I, G.Walk (emb (a i)) (emb (z i)) :=
    fun i => R i.1 i.2
  have hPath : ∀ i : I, (P i).IsPath := fun i => (hR i.1).1 i.2
  have hSupport : ∀ (i : I) (v : V), v ∈ (P i).support → blockOf v = i.1 :=
    fun i v hv => (hR i.1).2.1 i.2 v hv
  have hEnds : ∀ t, ∃ i : I, t = a i ∨ t = z i := by
    intro t
    cases hc : color t
    · exact ⟨⟨block t,⟨t,rfl,hc⟩⟩,Or.inl rfl⟩
    · have hf := hp.flip t
      have hFalse : color (p t) = false := by
        cases h : color (p t) <;> simp_all
      refine ⟨⟨block (p t),⟨p t,rfl,hFalse⟩⟩,Or.inr ?_⟩
      exact (hp.invol t).symm
  have hLen : ∀ i : I, 0 < (P i).length := by
    intro i
    by_contra! h
    have hZero : (P i).length = 0 := by omega
    have hStart := (P i).getVert_zero
    have hEnd := (P i).getVert_length
    rw [hZero] at hEnd
    exact hp.nofix (a i) (hEmb (hEnd.symm.trans hStart))
  have hSep : ∀ i j : I, i ≠ j → List.Disjoint (P i).support (P j).support := by
    rintro ⟨b,i⟩ ⟨c,j⟩ hne
    by_cases hbc : b = c
    · subst c
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact (hR b).2.2.1 i j hij
    · intro v hv hw
      exact hbc ((hSupport ⟨b,i⟩ v hv).symm.trans (hSupport ⟨c,j⟩ v hw))
  have hAll : ∀ v : V, ∃ i : I, v ∈ (P i).support := by
    intro v
    obtain ⟨i,hi⟩ := (hR (blockOf v)).2.2.2 v rfl
    exact ⟨⟨blockOf v,i⟩,hi⟩
  have hOutside : ∀ t (i : I), emb t ∈ (P i).support →
      emb (e t) ∉ (P i).support := by
    intro t i ht ht'
    have h1 := hSupport i (emb t) ht
    have h2 := hSupport i (emb (e t)) ht'
    rw [hLabel t] at h1
    rw [hLabel (e t)] at h2
    exact hDifferent t (h1.trans h2.symm)
  exact PhysicalSplice.hamiltonian_splice G emb e p he hp.invol heNo hEmb
    a z P (fun _ => rfl) hEnds hPath hLen hSep hAll hExt hOutside hCuts

end DenseLovasz.BlockRouting

end

-- From DenseLovasz.OrbitAvoidance
section

namespace DenseLovasz.OrbitAvoidance

open Finset
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

def Covers (G : SimpleGraph V) (F : Finset V) : Prop :=
  ∀ x y, G.Adj x y → x ∈ F ∨ y ∈ F

noncomputable def degree (G : SimpleGraph V) (x : V) : ℕ :=
  (univ.filter (G.Adj x)).card

theorem cover_half (H : SimpleGraph V) (d : ℕ) (hd : 0 < d)
    (hReg : ∀ x, degree H x = d) (F : Finset V) (hF : Covers H F) :
    Fintype.card V ≤ 2*F.card := by
  classical
  let bit : V → V → ℕ := fun x y => if H.Adj x y then 1 else 0
  have hRow (x : V) : (∑ y : V, bit x y) = d := by
    have hh := hReg x
    unfold degree at hh
    rw [card_filter] at hh
    exact hh
  have hSym (x y : V) : bit x y = bit y x := by
    simp [bit,H.adj_comm x y]
  have hZero (x : V) (hx : x ∈ Fᶜ) : (∑ y ∈ Fᶜ, bit x y) = 0 := by
    apply sum_eq_zero
    intro y hy
    have hNot : ¬ H.Adj x y := by
      intro h
      rcases hF x y h with h|h
      · exact (mem_compl.mp hx) h
      · exact (mem_compl.mp hy) h
    simp [bit,hNot]
  have hLeft : (∑ x ∈ Fᶜ, ∑ y ∈ F, bit x y) = Fᶜ.card*d := by
    calc
      _ = ∑ _x ∈ Fᶜ,d := by
        apply sum_congr rfl
        intro x hx
        have h := sum_add_sum_compl (f := bit x) F
        rw [hZero x hx,add_zero,hRow] at h
        exact h
      _ = _ := by simp
  have hRight : (∑ y ∈ F, ∑ x ∈ Fᶜ, bit x y) ≤ F.card*d := by
    calc
      _ ≤ ∑ _y ∈ F,d := by
        apply sum_le_sum
        intro y _
        calc
          _ = ∑ x ∈ Fᶜ, bit y x := sum_congr rfl (fun x _ => hSym x y)
          _ ≤ ∑ x : V, bit y x := sum_le_sum_of_subset (subset_univ _)
          _ = _ := hRow y
      _ = _ := by simp
  have hCompare : Fᶜ.card*d ≤ F.card*d := by
    rw [← hLeft,sum_comm]
    exact hRight
  have hComp := card_add_card_compl F
  by_contra! h
  have hlt : F.card < Fᶜ.card := by omega
  have hm := Nat.mul_lt_mul_of_pos_right hlt hd
  omega

theorem edge_avoiding {I : Type v} [Fintype I] [DecidableEq I]
    (H E : SimpleGraph V) (d : ℕ) (hd : 0 < d)
    (hReg : ∀ x, degree H x = d)
    (copies : I → SimpleGraph V) (e : I → Equiv.Perm V)
    (hUnion : ∀ x y, H.Adj x y → ∃ i, (copies i).Adj x y)
    (hPull : ∀ i x y, (copies i).Adj x y →
      E.Adj ((e i).symm x) ((e i).symm y))
    (F : Finset V) (hSize : 2*(Fintype.card I)*F.card < Fintype.card V) :
    ∃ x y, E.Adj x y ∧ x ∉ F ∧ y ∉ F := by
  classical
  by_contra hNo
  have hF : Covers E F := by
    intro x y h
    by_contra! hn
    exact hNo ⟨x,y,h,hn.1,hn.2⟩
  let U := (univ : Finset I).biUnion (fun i => F.map (e i).toEmbedding)
  have hU : Covers H U := by
    intro x y h
    obtain ⟨i,hi⟩ := hUnion x y h
    rcases hF _ _ (hPull i x y hi) with hx|hy
    · left
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr
        ⟨(e i).symm x,hx,(e i).apply_symm_apply x⟩⟩
    · right
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr
        ⟨(e i).symm y,hy,(e i).apply_symm_apply y⟩⟩
  have hCard : U.card ≤ (Fintype.card I)*F.card := by
    calc
      _ ≤ ∑ i : I,(F.map (e i).toEmbedding).card := card_biUnion_le
      _ = _ := by simp
  have hHalf := cover_half H d hd hReg U hU
  have hMul := Nat.mul_le_mul_left 2 hCard
  nlinarith only [hHalf,hMul,hSize]

theorem positive_regular_of_transitive (H : SimpleGraph V)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V,
      (∀ a b, H.Adj (e a) (e b) ↔ H.Adj a b) ∧ e x = y)
    (hEdge : ∃ x y, H.Adj x y) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, degree H x = d := by
  classical
  obtain ⟨x,y,hxy⟩ := hEdge
  let d := degree H x
  have hPos : 0 < d := by
    apply card_pos.mpr
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
  refine ⟨d,hPos,?_⟩
  intro v
  obtain ⟨e,he,hvx⟩ := hTr v x
  change (univ.filter (H.Adj v)).card = (univ.filter (H.Adj x)).card
  apply card_bij (fun z _ => e z)
  · intro z hz
    have h := (he v z).mpr (mem_filter.mp hz).2
    rw [hvx] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  · intro a _ b _ h
    exact e.injective h
  · intro z hz
    refine ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply z⟩
    apply (he v (e.symm z)).mp
    rw [hvx,e.apply_symm_apply]
    exact (mem_filter.mp hz).2

end DenseLovasz.OrbitAvoidance

end

-- From DenseLovasz.CellOrbits
section

namespace DenseLovasz.CellOrbits

open Finset OrbitAvoidance
open scoped Classical
universe u v
variable {V : Type u} {C : Type v}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def Aut (G : SimpleGraph V) (e : Equiv.Perm V) : Prop :=
  ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y

def Lift (G : SimpleGraph V) (f : V → C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) : Prop :=
  Aut G e ∧ ∀ x, f (e x) = s (f x)

def InvariantLabel (G : SimpleGraph V) (f : V → C) : Prop :=
  ∀ e : Equiv.Perm V, Aut G e → ∃ s : Equiv.Perm C, Lift G f e s

theorem lift_trans (G : SimpleGraph V) (f : V → C)
    (e g : Equiv.Perm V) (s t : Equiv.Perm C)
    (he : Lift G f e s) (hg : Lift G f g t) :
    Lift G f (e.trans g) (s.trans t) := by
  constructor
  · intro x y
    change G.Adj (g (e x)) (g (e y)) ↔ G.Adj x y
    exact (hg.1 (e x) (e y)).trans (he.1 x y)
  · intro x
    change f (g (e x)) = t (s (f x))
    rw [hg.2 (e x),he.2 x]

theorem lift_symm (G : SimpleGraph V) (f : V → C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s) :
    Lift G f e.symm s.symm := by
  constructor
  · intro x y
    have h := (he.1 (e.symm x) (e.symm y)).symm
    simpa only [Equiv.apply_symm_apply] using h
  · intro x
    apply s.injective
    rw [Equiv.apply_symm_apply,← he.2 (e.symm x),Equiv.apply_symm_apply]

def PairOrbit (G : SimpleGraph V) (f : V → C) (a b c d : C) : Prop :=
  ∃ (e : Equiv.Perm V) (s : Equiv.Perm C),
    Lift G f e s ∧ s a = c ∧ s b = d

theorem orbit_refl (G : SimpleGraph V) (f : V → C) (a b : C) :
    PairOrbit G f a b a b := by
  refine ⟨Equiv.refl V,Equiv.refl C,⟨?_,?_⟩,rfl,rfl⟩
  · intro x y
    exact Iff.rfl
  · intro x
    rfl

theorem orbit_shift (G : SimpleGraph V) (f : V → C) (a b c d : C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s)
    (h : PairOrbit G f a b c d) : PairOrbit G f a b (s c) (s d) := by
  obtain ⟨g,t,hgt,ha,hb⟩ := h
  refine ⟨g.trans e,t.trans s,lift_trans G f g e t s hgt he,?_,?_⟩
  · change s (t a) = s c
    rw [ha]
  · change s (t b) = s d
    rw [hb]

theorem orbit_shift_iff (G : SimpleGraph V) (f : V → C) (a b c d : C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s) :
    PairOrbit G f a b (s c) (s d) ↔ PairOrbit G f a b c d := by
  constructor
  · intro h
    have h' := orbit_shift G f a b (s c) (s d) e.symm s.symm
      (lift_symm G f e s he) h
    simpa only [Equiv.symm_apply_apply] using h'
  · exact orbit_shift G f a b c d e s he

def pairGraph (G : SimpleGraph V) (f : V → C) (a b : C) : SimpleGraph V where
  Adj x y := G.Adj x y ∧
    ((f x = a ∧ f y = b) ∨ (f y = a ∧ f x = b))
  symm.symm _ _ h := ⟨h.1.symm,(h.2.elim Or.inr Or.inl)⟩
  loopless.irrefl _ h := G.irrefl h.1

def orbitGraph (G : SimpleGraph V) (f : V → C) (a b : C) : SimpleGraph V where
  Adj x y := G.Adj x y ∧
    (PairOrbit G f a b (f x) (f y) ∨ PairOrbit G f a b (f y) (f x))
  symm.symm _ _ h := ⟨h.1.symm,(h.2.elim Or.inr Or.inl)⟩
  loopless.irrefl _ h := G.irrefl h.1

theorem orbitGraph_aut (G : SimpleGraph V) (f : V → C) (a b : C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s) :
    Aut (orbitGraph G f a b) e := by
  intro x y
  change (G.Adj (e x) (e y) ∧
    (PairOrbit G f a b (f (e x)) (f (e y)) ∨
      PairOrbit G f a b (f (e y)) (f (e x)))) ↔
    (G.Adj x y ∧
      (PairOrbit G f a b (f x) (f y) ∨ PairOrbit G f a b (f y) (f x)))
  rw [he.2 x,he.2 y]
  exact and_congr (he.1 x y) (or_congr
    (orbit_shift_iff G f a b (f x) (f y) e s he)
    (orbit_shift_iff G f a b (f y) (f x) e s he))

theorem pull_pair (G : SimpleGraph V) (f : V → C) (a b c d : C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s)
    (ha : s a = c) (hb : s b = d) (x y : V)
    (h : (pairGraph G f c d).Adj x y) :
    (pairGraph G f a b).Adj (e.symm x) (e.symm y) := by
  have hAdj : G.Adj (e.symm x) (e.symm y) := by
    apply (he.1 (e.symm x) (e.symm y)).mp
    simpa only [Equiv.apply_symm_apply] using h.1
  have hLabel (z : V) (i j : C) (hi : s i = j) (hz : f z = j) :
      f (e.symm z) = i := by
    apply s.injective
    rw [← he.2 (e.symm z),Equiv.apply_symm_apply,hz,hi]
  refine ⟨hAdj,?_⟩
  rcases h.2 with h|h
  · exact Or.inl ⟨hLabel x a c ha h.1,hLabel y b d hb h.2⟩
  · exact Or.inr ⟨hLabel y a c ha h.1,hLabel x b d hb h.2⟩

theorem cell_pair_avoiding (G : SimpleGraph V) (f : V → C)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f) (a b : C)
    (hEdge : ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b)
    (F : Finset V) (hSize : 2*(Fintype.card C)^2*F.card < Fintype.card V) :
    ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b ∧ x ∉ F ∧ y ∉ F := by
  classical
  let I := {p : C × C // PairOrbit G f a b p.1 p.2}
  letI : Fintype I := Fintype.ofFinite I
  let H := orbitGraph G f a b
  let E := pairGraph G f a b
  have hTrH : ∀ x y : V, ∃ e : Equiv.Perm V,
      (∀ a b, H.Adj (e a) (e b) ↔ H.Adj a b) ∧ e x = y := by
    intro x y
    obtain ⟨e,he,hxy⟩ := hTr x y
    obtain ⟨s,hs⟩ := hInv e he
    exact ⟨e,orbitGraph_aut G f a b e s hs,hxy⟩
  have hEdgeH : ∃ x y, H.Adj x y := by
    obtain ⟨x,y,hxy,hx,hy⟩ := hEdge
    refine ⟨x,y,hxy,Or.inl ?_⟩
    rw [hx,hy]
    exact orbit_refl G f a b
  obtain ⟨d,hd,hReg⟩ := positive_regular_of_transitive H hTrH hEdgeH
  have hExists (i : I) : ∃ (e : Equiv.Perm V) (s : Equiv.Perm C),
      Lift G f e s ∧ s a = i.val.1 ∧ s b = i.val.2 := i.property
  choose e s he ha hb using hExists
  let copies : I → SimpleGraph V := fun i => pairGraph G f i.val.1 i.val.2
  have hUnion : ∀ x y, H.Adj x y → ∃ i, (copies i).Adj x y := by
    intro x y h
    have hAdj := h.1
    rcases h.2 with hxy|hyx
    · exact ⟨⟨(f x,f y),hxy⟩,hAdj,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨(f y,f x),hyx⟩,hAdj,Or.inr ⟨rfl,rfl⟩⟩
  have hPull : ∀ i x y, (copies i).Adj x y →
      E.Adj ((e i).symm x) ((e i).symm y) := by
    intro i x y h
    exact pull_pair G f a b i.val.1 i.val.2 (e i) (s i) (he i) (ha i) (hb i) x y h
  have hCard : Fintype.card I ≤ (Fintype.card C)^2 := by
    have hh := Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
    simpa only [Fintype.card_prod,pow_two] using hh
  have hSize' : 2*(Fintype.card I)*F.card < Fintype.card V :=
    (Nat.mul_le_mul_right F.card (Nat.mul_le_mul_left 2 hCard)).trans_lt hSize
  obtain ⟨x,y,hxy,hx,hy⟩ := edge_avoiding H E d hd hReg copies e hUnion hPull F hSize'
  rcases hxy.2 with h|h
  · exact ⟨x,y,hxy.1,h.1,h.2,hx,hy⟩
  · exact ⟨y,x,hxy.1.symm,h.1,h.2,hy,hx⟩

end DenseLovasz.CellOrbits

end

-- From DenseLovasz.InvariantLabels
section

namespace DenseLovasz.InvariantLabels

open Finset CellOrbits
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def Preserved (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  ∀ e : Equiv.Perm V, Aut G e →
    ∀ A ∈ P, A.map e.toEmbedding ∈ P

theorem map_mem_perm (e : Equiv.Perm V) (A : Finset V) (x : V) :
    e x ∈ A.map e.toEmbedding ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_map.mp h
    have hxy : y = x := e.injective he
    exact hxy ▸ hy
  · intro h
    exact mem_map.mpr ⟨x,h,rfl⟩

theorem map_injective_perm (e : Equiv.Perm V) :
    Function.Injective (fun A : Finset V => A.map e.toEmbedding) := by
  intro A B h
  change A.map e.toEmbedding = B.map e.toEmbedding at h
  apply Finset.ext
  intro x
  rw [← map_mem_perm e A x,← map_mem_perm e B x,h]

noncomputable def cellPerm (G : SimpleGraph V) (P : Finset (Finset V))
    (hP : Preserved G P) (e : Equiv.Perm V) (he : Aut G e) :
    Equiv.Perm P := by
  classical
  let s : P → P := fun A => ⟨A.val.map e.toEmbedding,hP e he A.val A.property⟩
  have hi : Function.Injective s := by
    intro A B h
    apply Subtype.ext
    apply map_injective_perm e
    exact congrArg Subtype.val h
  exact Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hi,rfl⟩)

end DenseLovasz.InvariantLabels

end

-- From DenseLovasz.CoherentRefinement
section

namespace DenseLovasz.CoherentRefinement
open CellOrbits
open scoped Classical
universe u v
variable {V : Type u} {B : Type v}
variable [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

def flipBit (b x : Bool) : Bool := if b then !x else x

theorem flipBit_invol (b x : Bool) : flipBit b (flipBit b x) = x := by
  cases b <;> cases x <;> rfl

def fiberPerm (s : Equiv.Perm B) (h : B → Bool) : Equiv.Perm (B × Bool) where
  toFun x := (s x.1, flipBit (h x.1) x.2)
  invFun x := (s.symm x.1, flipBit (h (s.symm x.1)) x.2)
  left_inv x := by
    rcases x with ⟨b,i⟩
    simp [flipBit_invol]
  right_inv x := by
    rcases x with ⟨b,i⟩
    simp [flipBit_invol]

theorem fiberPerm_parent (s : Equiv.Perm B) (h : B → Bool)
    (a b : B × Bool) :
    (fiberPerm s h a).1 = (fiberPerm s h b).1 ↔ a.1 = b.1 := by
  change s a.1 = s b.1 ↔ a.1 = b.1
  exact s.injective.eq_iff

structure Transport (G : SimpleGraph V) (f : V → B) (b0 : B) where
  perm : B → Equiv.Perm V
  action : B → Equiv.Perm B
  lift : ∀ b, Lift G f (perm b) (action b)
  base : ∀ b, action b b0 = b

theorem exists_transport (G : SimpleGraph V) (f : V → B)
    (hf : Function.Surjective f) (b0 : B)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f) :
    Nonempty (Transport G f b0) := by
  classical
  obtain ⟨x,hx⟩ := hf b0
  have h : ∀ b : B, ∃ (e : Equiv.Perm V) (s : Equiv.Perm B),
      Lift G f e s ∧ s b0 = b := by
    intro b
    obtain ⟨y,hy⟩ := hf b
    obtain ⟨e,he,hxy⟩ := hTr x y
    obtain ⟨s,hs⟩ := hInv e he
    refine ⟨e,s,hs,?_⟩
    have hh := hs.2 x
    rw [hxy,hy,hx] at hh
    exact hh.symm
  choose e s he hs using h
  exact ⟨⟨e,s,he,hs⟩⟩

theorem preimage_label {G : SimpleGraph V} {f : V → B}
    (e : Equiv.Perm V) (s : Equiv.Perm B) (he : Lift G f e s) (x : V) :
    f (e.symm x) = s.symm (f x) := by
  apply s.injective
  rw [Equiv.apply_symm_apply,← he.2 (e.symm x),Equiv.apply_symm_apply]

def half {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool) (x : V) : Bool :=
  c ((D.perm (f x)).symm x)

def fine {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool) (x : V) : B × Bool :=
  (f x,half D c x)

theorem transported_half {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool) (b : B) (x : V) (hx : f x = b0) :
    fine D c (D.perm b x) = (b,c x) := by
  have hLabel : f (D.perm b x) = b := by
    rw [(D.lift b).2 x,hx,D.base b]
  unfold fine half
  rw [hLabel,Equiv.symm_apply_apply]

theorem fine_surjective {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool)
    (hSides : ∀ i : Bool, ∃ x : V, f x = b0 ∧ c x = i) :
    Function.Surjective (fine D c) := by
  rintro ⟨b,i⟩
  obtain ⟨x,hx,hc⟩ := hSides i
  exact ⟨D.perm b x,(transported_half D c b x hx).trans (by rw [hc])⟩

theorem fine_action {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool)
    (hStab : ∀ (e : Equiv.Perm V) (s : Equiv.Perm B),
      Lift G f e s → s b0 = b0 →
      ∃ i : Bool, ∀ x : V, f x = b0 → c (e x) = flipBit i (c x))
    (e : Equiv.Perm V) (s : Equiv.Perm B) (he : Lift G f e s) :
    ∃ t : Equiv.Perm (B × Bool), Lift G (fine D c) e t ∧
      ∀ a b, (t a).1 = (t b).1 ↔ a.1 = b.1 := by
  classical
  let g : B → Equiv.Perm V := fun b =>
    ((D.perm b).trans e).trans (D.perm (s b)).symm
  let r : B → Equiv.Perm B := fun b =>
    ((D.action b).trans s).trans (D.action (s b)).symm
  have hg : ∀ b, Lift G f (g b) (r b) := by
    intro b
    exact lift_trans G f _ _ _ _
      (lift_trans G f _ _ _ _ (D.lift b) he)
      (lift_symm G f _ _ (D.lift (s b)))
  have hr : ∀ b, r b b0 = b0 := by
    intro b
    change (D.action (s b)).symm (s (D.action b b0)) = b0
    rw [D.base b]
    apply (D.action (s b)).injective
    rw [Equiv.apply_symm_apply,D.base (s b)]
  have hFlip : ∀ b, ∃ i : Bool, ∀ x : V, f x = b0 →
      c (g b x) = flipBit i (c x) :=
    fun b => hStab (g b) (r b) (hg b) (hr b)
  choose i hi using hFlip
  refine ⟨fiberPerm s i,⟨he.1,?_⟩,fiberPerm_parent s i⟩
  intro v
  let b := f v
  let x := (D.perm b).symm v
  have hx : f x = b0 := by
    change f ((D.perm b).symm v) = b0
    rw [preimage_label (D.perm b) (D.action b) (D.lift b)]
    change (D.action b).symm b = b0
    apply (D.action b).injective
    rw [Equiv.apply_symm_apply,D.base b]
  have hLabel : f (e v) = s b := he.2 v
  have hv : D.perm b x = v := Equiv.apply_symm_apply (D.perm b) v
  have h := hi b x hx
  change c ((D.perm (s b)).symm (e (D.perm b x))) = flipBit (i b) (c x) at h
  rw [hv] at h
  change (f (e v),c ((D.perm (f (e v))).symm (e v))) =
      (s b,flipBit (i b) (c x))
  rw [hLabel,h]

theorem exists_coherent_refinement (G : SimpleGraph V) (f : V → B) (b0 : B)
    (hf : Function.Surjective f)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f)
    (c : V → Bool)
    (hSides : ∀ i : Bool, ∃ x : V, f x = b0 ∧ c x = i)
    (hStab : ∀ (e : Equiv.Perm V) (s : Equiv.Perm B),
      Lift G f e s → s b0 = b0 →
      ∃ i : Bool, ∀ x : V, f x = b0 → c (e x) = flipBit i (c x)) :
    ∃ D : Transport G f b0, Function.Surjective (fine D c) ∧
      ∀ e : Equiv.Perm V, Aut G e →
        ∃ t : Equiv.Perm (B × Bool), Lift G (fine D c) e t ∧
          ∀ a b, (t a).1 = (t b).1 ↔ a.1 = b.1 := by
  obtain ⟨D⟩ := exists_transport G f hf b0 hTr hInv
  refine ⟨D,fine_surjective D c hSides,?_⟩
  intro e he
  obtain ⟨s,hs⟩ := hInv e he
  exact fine_action D c hStab e s hs

end DenseLovasz.CoherentRefinement

end

-- From DenseLovasz.CoarseLabels
section

namespace DenseLovasz.CoarseLabels

open Finset
open DenseLovasz.Refinement DenseLovasz.GlobalIslands
open DenseLovasz.CellOrbits DenseLovasz.InvariantLabels
open DenseLovasz.CoherentRefinement
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

abbrev Block (P : Setoid V) := ↥(blocks P)

noncomputable def blockLabel (P : Setoid V) (x : V) : Block P :=
  ⟨cell P x,cell_mem_blocks P x⟩

theorem blockLabel_mem (P : Setoid V) (x : V) :
    x ∈ (blockLabel P x).val := self_mem_cell P x

theorem label_iff_mem (P : Setoid V) (x : V) (b : Block P) :
    blockLabel P x = b ↔ x ∈ b.val := by
  constructor
  · intro h
    rw [← h]
    exact blockLabel_mem P x
  · intro hx
    apply Subtype.ext
    change cell P x = b.val
    exact ((mem_block_iff P b.property x).mp hx).symm

theorem blockLabel_surjective (P : Setoid V) :
    Function.Surjective (blockLabel P) := by
  intro b
  obtain ⟨x,hx⟩ := exists_cell_of_mem P b.property
  exact ⟨x,Subtype.ext hx⟩

theorem map_cell (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (e : Equiv.Perm V) (he : Aut G e) (x : V) :
    (cell P x).map e.toEmbedding = cell P (e x) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨y,hy,hey⟩ := mem_map.mp hv
    have hy' := (mem_cell P x y).mp hy
    apply (mem_cell P (e x) v).mpr
    have h := (hP e he x y).mpr hy'
    have hEq : e y = v := hey
    rwa [hEq] at h
  · intro hv
    refine mem_map.mpr ⟨e.symm v,?_,e.apply_symm_apply v⟩
    apply (mem_cell P x (e.symm v)).mpr
    apply (hP e he x (e.symm v)).mp
    simpa only [Equiv.apply_symm_apply] using (mem_cell P (e x) v).mp hv

theorem blocks_preserved (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) : Preserved G (blocks P) := by
  intro e he b hb
  obtain ⟨x,hx⟩ := exists_cell_of_mem P hb
  rw [← hx,map_cell G P hP e he]
  exact cell_mem_blocks P (e x)

theorem blockLabel_invariant (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) : InvariantLabel G (blockLabel P) := by
  intro e he
  let s := cellPerm G (blocks P) (blocks_preserved G P hP) e he
  refine ⟨s,he,?_⟩
  intro x
  apply Subtype.ext
  change cell P (e x) = (cell P x).map e.toEmbedding
  exact (map_cell G P hP e he x).symm

noncomputable def blockHost (G : SimpleGraph V) (P : Setoid V) (b : Block P) :
    SimpleGraph ↥b.val where
  Adj x y := G.Adj x.val y.val
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := G.irrefl h

def blockEquiv {G : SimpleGraph V} {P : Setoid V}
    (e : Equiv.Perm V) (s : Equiv.Perm (Block P))
    (he : Lift G (blockLabel P) e s) (a b : Block P) (hab : s a = b) :
    ↥a.val ≃ ↥b.val where
  toFun x := ⟨e x.val,by
    apply (label_iff_mem P (e x.val) b).mp
    rw [he.2 x.val,(label_iff_mem P x.val a).mpr x.property,hab]⟩
  invFun y := ⟨e.symm y.val,by
    apply (label_iff_mem P (e.symm y.val) a).mp
    apply s.injective
    rw [← he.2 (e.symm y.val),Equiv.apply_symm_apply,
      (label_iff_mem P y.val b).mpr y.property,hab]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

theorem blockEquiv_adj {G : SimpleGraph V} {P : Setoid V}
    (e : Equiv.Perm V) (s : Equiv.Perm (Block P))
    (he : Lift G (blockLabel P) e s) (a b : Block P) (hab : s a = b)
    (x y : ↥a.val) :
    (blockHost G P b).Adj (blockEquiv e s he a b hab x)
      (blockEquiv e s he a b hab y) ↔ (blockHost G P a).Adj x y :=
  he.1 x.val y.val

noncomputable def liftColor (P : Setoid V) (b : Block P)
    (c : ↥b.val → Bool) (x : V) : Bool :=
  if h : x ∈ b.val then c ⟨x,h⟩ else false

theorem liftColor_at (P : Setoid V) (b : Block P)
    (c : ↥b.val → Bool) (x : ↥b.val) :
    liftColor P b c x.val = c x := by
  simp [liftColor,x.property]

def LocalCutInvariant (G : SimpleGraph V) (P : Setoid V) (b : Block P)
    (c : ↥b.val → Bool) : Prop :=
  ∀ e : Equiv.Perm ↥b.val,
    (∀ x y, (blockHost G P b).Adj (e x) (e y) ↔ (blockHost G P b).Adj x y) →
    ∃ i : Bool, ∀ x, c (e x) = flipBit i (c x)

theorem reference_stabilizer (G : SimpleGraph V) (P : Setoid V)
    (b0 : Block P) (c : ↥b0.val → Bool)
    (hC : LocalCutInvariant G P b0 c)
    (e : Equiv.Perm V) (s : Equiv.Perm (Block P))
    (he : Lift G (blockLabel P) e s) (hs : s b0 = b0) :
    ∃ i : Bool, ∀ x : V, blockLabel P x = b0 →
      liftColor P b0 c (e x) = flipBit i (liftColor P b0 c x) := by
  let E := blockEquiv e s he b0 b0 hs
  obtain ⟨i,hi⟩ := hC E (blockEquiv_adj e s he b0 b0 hs)
  refine ⟨i,?_⟩
  intro x hx
  let v : ↥b0.val := ⟨x,(label_iff_mem P x b0).mp hx⟩
  have h := hi v
  calc
    liftColor P b0 c (e x) = c (E v) := liftColor_at P b0 c (E v)
    _ = flipBit i (c v) := h
    _ = flipBit i (liftColor P b0 c x) := congrArg (flipBit i) (liftColor_at P b0 c v).symm

theorem actual_coherent_refinement (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (hTr : Transitive G) (b0 : Block P)
    (c : ↥b0.val → Bool) (hC : LocalCutInvariant G P b0 c)
    (hBoth : ∀ i : Bool, ∃ x : ↥b0.val, c x = i) :
    ∃ D : Transport G (blockLabel P) b0,
      Function.Surjective (fine D (liftColor P b0 c)) ∧
      ∀ e : Equiv.Perm V, Aut G e →
        ∃ t : Equiv.Perm (Block P × Bool),
          Lift G (fine D (liftColor P b0 c)) e t ∧
          ∀ a b, (t a).1 = (t b).1 ↔ a.1 = b.1 := by
  apply exists_coherent_refinement G (blockLabel P) b0
    (blockLabel_surjective P) hTr (blockLabel_invariant G P hP) (liftColor P b0 c)
  · intro i
    obtain ⟨x,hx⟩ := hBoth i
    exact ⟨x.val,(label_iff_mem P x.val b0).mpr x.property,
      (liftColor_at P b0 c x).trans hx⟩
  · exact reference_stabilizer G P b0 c hC

end DenseLovasz.CoarseLabels

end

-- From DenseLovasz.ReferenceRouting
section

namespace DenseLovasz.ReferenceRouting

open Finset SimpleGraph
open DenseLovasz.BlockRouting DenseLovasz.PairingInput DenseLovasz.CircuitFusion
open DenseLovasz.CoarseLabels DenseLovasz.CoherentRefinement
open scoped Classical
universe u v
variable {W : Type u} {V : Type u} {I : Type v}

def Routes (H : SimpleGraph W) (a b : I → W) : Prop :=
  ∃ P : ∀ i, H.Walk (a i) (b i),
    (∀ i, (P i).IsPath) ∧
    (∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support) ∧
    ∀ x, ∃ i, x ∈ (P i).support

theorem walk_of_chain (H : SimpleGraph W) (tail : List W) (a b : W)
    (hChain : (a :: tail).IsChain H.Adj)
    (hLast : (a :: tail).getLast? = some b) :
    ∃ P : H.Walk a b, P.support = a :: tail := by
  induction tail generalizing a with
  | nil =>
    have he : a = b := by simpa using hLast
    subst b
    exact ⟨.nil,rfl⟩
  | cons x xs ih =>
    have hTail : (x :: xs).getLast? = some b := by
      simpa only [List.getLast?_cons_cons] using hLast
    obtain ⟨P,hP⟩ := ih x hChain.tail hTail
    exact ⟨.cons hChain.rel P,by simp only [SimpleGraph.Walk.support_cons,hP]⟩

theorem walk_of_list (H : SimpleGraph W) (L : List W) (a b : W)
    (hHead : L.head? = some a) (hLast : L.getLast? = some b)
    (hChain : L.IsChain H.Adj) :
    ∃ P : H.Walk a b, P.support = L := by
  cases L with
  | nil => simp at hHead
  | cons x xs =>
    have he : x = a := by simpa using hHead
    subst x
    exact walk_of_chain H xs a b hChain hLast

theorem routes_of_reverse_lists (H : SimpleGraph W) (a b : I → W)
    (L : I → List W)
    (hL : ∀ i, (L i).head? = some (b i) ∧ (L i).getLast? = some (a i) ∧
      (L i).Nodup ∧ (L i).IsChain H.Adj)
    (hDis : ∀ i j, i ≠ j → List.Disjoint (L i) (L j))
    (hAll : ∀ x, ∃ i, x ∈ L i) : Routes H a b := by
  classical
  have he : ∀ i, ∃ P : H.Walk (b i) (a i), P.support = L i :=
    fun i => walk_of_list H (L i) (b i) (a i) (hL i).1 (hL i).2.1 (hL i).2.2.2
  choose R hR using he
  refine ⟨fun i => (R i).reverse,?_,?_,?_⟩
  · intro i
    have h : (R i).IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hR i]; exact (hL i).2.2.1)
    exact h.reverse
  · intro i j hij x hx hy
    rw [SimpleGraph.Walk.support_reverse,hR i,List.mem_reverse] at hx
    rw [SimpleGraph.Walk.support_reverse,hR j,List.mem_reverse] at hy
    exact hDis i j hij hx hy
  · intro x
    obtain ⟨i,hi⟩ := hAll x
    exact ⟨i,by rw [SimpleGraph.Walk.support_reverse,hR i,List.mem_reverse]; exact hi⟩

def Router (H : SimpleGraph W) (C : ℕ) (Allowed : W → W → Prop) : Prop :=
  ∀ (J : Type u) [Fintype J] [DecidableEq J],
    0 < Fintype.card J → Fintype.card J ≤ C →
    ∀ a b : J → W, Function.Injective a → Function.Injective b →
      (∀ i j, a i ≠ b j) → (∀ i, Allowed (a i) (b i)) → Routes H a b

theorem reindex_routes (H : SimpleGraph W) {J : Type u}
    (E : J ≃ I) (a b : J → W)
    (hR : Routes H (a ∘ E.symm) (b ∘ E.symm)) :
    Routes H a b := by
  obtain ⟨R,hPath,hDis,hAll⟩ := hR
  let P : ∀ i : J, H.Walk (a i) (b i) := fun i =>
    (R (E i)).copy (congrArg a (E.symm_apply_apply i))
      (congrArg b (E.symm_apply_apply i))
  have hSupport (i : J) : (P i).support = (R (E i)).support := by
    simp [P,SimpleGraph.Walk.support_copy]
  refine ⟨P,?_,?_,?_⟩
  · intro i
    apply SimpleGraph.Walk.IsPath.mk'
    rw [hSupport i]
    exact (hPath (E i)).support_nodup
  · intro i j hij
    rw [hSupport i,hSupport j]
    exact hDis (E i) (E j) (fun h => hij (E.injective h))
  · intro x
    obtain ⟨i,hi⟩ := hAll x
    exact ⟨E.symm i,by rw [hSupport, E.apply_symm_apply]; exact hi⟩

variable [Fintype V] [DecidableEq V]

theorem local_of_reference (G : SimpleGraph V) (P : Setoid V)
    (b0 b : Block P) (D : Transport G (blockLabel P) b0)
    (C : ℕ) (Allowed : (↥b0.val) → (↥b0.val) → Prop)
    (hRoute : Router (blockHost G P b0) C Allowed)
    {T : Type u} [Fintype T] [DecidableEq T]
    (emb : T → V) (block : T → Block P) (color : T → Bool)
    (p : T → T) (hp : Valid block color p)
    (hEmb : Function.Injective emb)
    (hLabel : ∀ t, blockLabel P (emb t) = block t)
    (hHas : ∃ t, block t = b) (hCap : Fintype.card T ≤ C)
    (hAllowed : ∀ i : Fiber block color b false,
      Allowed
        ((blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)).symm
          ⟨emb i.val,(label_iff_mem P _ b).mp ((hLabel i.val).trans i.property.1)⟩)
        ((blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)).symm
          ⟨emb (p i.val),(label_iff_mem P _ b).mp
            ((hLabel (p i.val)).trans ((hp.within i.val).trans i.property.1))⟩)) :
    LocalRoutes G (blockLabel P) emb block color p b := by
  classical
  let J := Fiber block color b false
  let E := blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)
  let a : J → ↥b.val := fun i =>
    ⟨emb i.val,(label_iff_mem P _ b).mp ((hLabel i.val).trans i.property.1)⟩
  let z : J → ↥b.val := fun i =>
    ⟨emb (p i.val),(label_iff_mem P _ b).mp
      ((hLabel (p i.val)).trans ((hp.within i.val).trans i.property.1))⟩
  let ar : J → ↥b0.val := E.symm ∘ a
  let zr : J → ↥b0.val := E.symm ∘ z
  letI : Nonempty J := local_index_nonempty block color p hp b hHas
  have hPos : 0 < Fintype.card J := Fintype.card_pos
  have hSize : Fintype.card J ≤ C := (local_index_card block color b).trans hCap
  have hA : Function.Injective ar := by
    intro i j h
    have he := E.symm.injective h
    exact Subtype.ext (hEmb (congrArg Subtype.val he))
  have hZ : Function.Injective zr := by
    intro i j h
    have he := E.symm.injective h
    exact Subtype.ext (hp.invol.injective (hEmb (congrArg Subtype.val he)))
  have hAZ : ∀ i j, ar i ≠ zr j := by
    intro i j h
    have he := E.symm.injective h
    have hij : i.val = p j.val := hEmb (congrArg Subtype.val he)
    have hci : color i.val = false := i.property.2
    have hcj : color j.val = false := j.property.2
    have hf := hp.flip j.val
    rw [← hij,hci,hcj] at hf
    exact hf rfl
  obtain ⟨R,hPath,hDis,hAll⟩ := hRoute J hPos hSize ar zr hA hZ hAZ hAllowed
  let F : blockHost G P b0 →g G :=
    { toFun := fun x => (E x).val
      map_rel' := fun {x y} h =>
        (blockEquiv_adj (D.perm b) (D.action b) (D.lift b) b0 b (D.base b) x y).mpr h }
  have hFi : Function.Injective F := fun _ _ h => E.injective (Subtype.ext h)
  have hFa (i : J) : F (ar i) = emb i.val :=
    congrArg Subtype.val (E.apply_symm_apply (a i))
  have hFz (i : J) : F (zr i) = emb (p i.val) :=
    congrArg Subtype.val (E.apply_symm_apply (z i))
  let Q : ∀ i : J, G.Walk (emb i.val) (emb (p i.val)) := fun i =>
    ((R i).map F).copy (hFa i) (hFz i)
  have hSupport (i : J) : (Q i).support = (R i).support.map F := by
    simp only [Q,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_map]
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i
    apply SimpleGraph.Walk.IsPath.mk'
    rw [hSupport]
    exact (List.nodup_map_iff hFi).mpr (hPath i).support_nodup
  · intro i v hv
    rw [hSupport] at hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact (label_iff_mem P _ b).mpr (E x).property
  · intro i j hij v hv hw
    rw [hSupport] at hv hw
    obtain ⟨x,hx,hxv⟩ := List.mem_map.mp hv
    obtain ⟨y,hy,hyv⟩ := List.mem_map.mp hw
    have hxy := hFi (hxv.trans hyv.symm)
    exact hDis i j hij hx (hxy.symm ▸ hy)
  · intro v hv
    let x : ↥b.val := ⟨v,(label_iff_mem P v b).mp hv⟩
    obtain ⟨i,hi⟩ := hAll (E.symm x)
    refine ⟨i,?_⟩
    rw [hSupport]
    exact List.mem_map.mpr ⟨E.symm x,hi,congrArg Subtype.val (E.apply_symm_apply x)⟩

end DenseLovasz.ReferenceRouting

end

-- From DenseLovasz.ExternalEdges
section

namespace DenseLovasz.ExternalEdges
open Finset CellOrbits
open scoped Classical
universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {I : Type w} [Fintype I] [DecidableEq I]

noncomputable def ends (f : I → V × V) (i : I) : Finset V :=
  {(f i).1,(f i).2}

noncomputable def used (S : Finset I) (f : I → V × V) : Finset V :=
  S.biUnion (ends f)

theorem ends_card_le (f : I → V × V) (i : I) : (ends f i).card ≤ 2 := by
  classical
  by_cases h : (f i).1 = (f i).2
  · simp [ends,h]
  · simp [ends,h]

theorem used_card_le (S : Finset I) (f : I → V × V) :
    (used S f).card ≤ 2*S.card := by
  classical
  calc
    _ ≤ ∑ i ∈ S,(ends f i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S,2 := sum_le_sum fun i _ => ends_card_le f i
    _ = _ := by simp [Nat.mul_comm]

theorem greedy [Nonempty V] (r : I → V → V → Prop)
    (hAvail : ∀ (i : I) (F : Finset V), F.card ≤ 2*Fintype.card I →
      ∃ x y, r i x y ∧ x ∉ F ∧ y ∉ F) :
    ∃ f : I → V × V, (∀ i, r i (f i).1 (f i).2) ∧
      ∀ i j, i ≠ j → Disjoint (ends f i) (ends f j) := by
  classical
  have hAll : ∀ S : Finset I, ∃ f : I → V × V,
      (∀ i ∈ S, r i (f i).1 (f i).2) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (ends f i) (ends f j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      let v := Classical.choice ‹Nonempty V›
      exact ⟨fun _ => (v,v),by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨f,hR,hD⟩ := ih
      let F := used S f
      have hBudget : F.card ≤ 2*Fintype.card I :=
        (used_card_le S f).trans (Nat.mul_le_mul_left 2 (card_le_univ S))
      obtain ⟨x,y,hxy,hx,hy⟩ := hAvail i F hBudget
      let g := Function.update f i (x,y)
      have hgi : g i = (x,y) := by simp [g]
      have hgj (j : I) (hj : j ∈ S) : g j = f j := by
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        simp [g,hne]
      have hEndI : ends g i = {x,y} := by simp [ends,hgi]
      have hEndJ (j : I) (hj : j ∈ S) : ends g j = ends f j := by
        simp [ends,hgj j hj]
      have hFresh (j : I) (hj : j ∈ S) : Disjoint ({x,y} : Finset V) (ends f j) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        have hUsed : z ∈ F := mem_biUnion.mpr ⟨j,hj,hz'⟩
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hx hUsed
        · exact hy hUsed
      refine ⟨g,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · rw [hgi]
          exact hxy
        · rw [hgj j hj]
          exact hR j hj
      · intro j hj k hk hne
        by_cases hjEq : j = i
        · have hkNe : k ≠ i := fun h => hne (hjEq.trans h.symm)
          have hkS : k ∈ S := (mem_insert.mp hk).resolve_left hkNe
          rw [hjEq,hEndI,hEndJ k hkS]
          exact hFresh k hkS
        · have hjS : j ∈ S := (mem_insert.mp hj).resolve_left hjEq
          by_cases hkEq : k = i
          · rw [hkEq,hEndJ j hjS,hEndI]
            exact (hFresh j hjS).symm
          · have hkS : k ∈ S := (mem_insert.mp hk).resolve_left hkEq
            rw [hEndJ j hjS,hEndJ k hkS]
            exact hD j hjS k hkS hne
  obtain ⟨f,hR,hD⟩ := hAll univ
  exact ⟨f,fun i => hR i (mem_univ _),
    fun i j h => hD i (mem_univ _) j (mem_univ _) h⟩

variable {C : Type v} [Fintype C] [DecidableEq C]

theorem select_requests [Nonempty V] (G : SimpleGraph V) (f : V → C)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f) (a b : I → C)
    (hEdge : ∀ i, ∃ x y, G.Adj x y ∧ f x = a i ∧ f y = b i)
    (hSize : 4*(Fintype.card C)^2*Fintype.card I < Fintype.card V) :
    ∃ g : I → V × V,
      (∀ i, G.Adj (g i).1 (g i).2 ∧ f (g i).1 = a i ∧ f (g i).2 = b i) ∧
      ∀ i j, i ≠ j → Disjoint (ends g i) (ends g j) := by
  classical
  apply greedy (fun i x y => G.Adj x y ∧ f x = a i ∧ f y = b i)
  intro i F hF
  have hPay : 2*(Fintype.card C)^2*F.card < Fintype.card V := by
    calc
      _ ≤ (2*(Fintype.card C)^2)*(2*Fintype.card I) :=
        Nat.mul_le_mul_left _ hF
      _ = 4*(Fintype.card C)^2*Fintype.card I := by ring
      _ < _ := hSize
  obtain ⟨x,y,hxy,hxa,hyb,hx,hy⟩ :=
    cell_pair_avoiding G f hTr hInv (a i) (b i) (hEdge i) F hPay
  exact ⟨x,y,⟨hxy,hxa,hyb⟩,hx,hy⟩

theorem select_all_ordered [Nonempty V] (G : SimpleGraph V) (f : V → C)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f) (Q : C → C → Prop)
    (hEdge : ∀ a b, Q a b → ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b)
    (hSize : 4*(Fintype.card C)^4 < Fintype.card V) :
    ∃ g : {p : C × C // Q p.1 p.2} → V × V,
      (∀ i, G.Adj (g i).1 (g i).2 ∧ f (g i).1 = i.val.1 ∧
        f (g i).2 = i.val.2) ∧
      ∀ i j, i ≠ j → Disjoint (ends g i) (ends g j) := by
  classical
  let J := {p : C × C // Q p.1 p.2}
  letI : Fintype J := Fintype.ofFinite J
  have hCard : Fintype.card J ≤ (Fintype.card C)^2 := by
    have h := Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective
    simpa only [Fintype.card_prod,pow_two] using h
  have hPay : 4*(Fintype.card C)^2*Fintype.card J < Fintype.card V := by
    calc
      _ ≤ 4*(Fintype.card C)^2*(Fintype.card C)^2 := Nat.mul_le_mul_left _ hCard
      _ = 4*(Fintype.card C)^4 := by ring
      _ < _ := hSize
  exact select_requests G f hTr hInv (fun i : J => i.val.1) (fun i : J => i.val.2)
    (fun i => hEdge _ _ i.property) hPay

end DenseLovasz.ExternalEdges

end

-- From DenseLovasz.Terminals
section

namespace DenseLovasz.Terminals

open Finset SimpleGraph
open scoped Classical
universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

abbrev Arc (Q : SimpleGraph C) := {i : C × C // Q.Adj i.1 i.2}
abbrev Terminal (Q : SimpleGraph C) := Arc Q × Bool

noncomputable instance arcFintype (Q : SimpleGraph C) : Fintype (Arc Q) :=
  Fintype.ofFinite _

def mate (Q : SimpleGraph C) (t : Terminal Q) : Terminal Q :=
  (t.1, !t.2)

theorem mate_invol (Q : SimpleGraph C) : Function.Involutive (mate Q) := by
  intro t
  rcases t with ⟨i,b⟩
  cases b <;> rfl

theorem mate_ne (Q : SimpleGraph C) (t : Terminal Q) : mate Q t ≠ t := by
  intro h
  have h' := congrArg Prod.snd h
  cases hb : t.2 <;> simp [mate,hb] at h'

def cell (Q : SimpleGraph C) (t : Terminal Q) : C :=
  if t.2 then t.1.val.2 else t.1.val.1

def endpoint (Q : SimpleGraph C) (g : Arc Q → V × V) (t : Terminal Q) : V :=
  if t.2 then (g t.1).2 else (g t.1).1

theorem endpoint_mem (Q : SimpleGraph C) (g : Arc Q → V × V) (t : Terminal Q) :
    endpoint Q g t ∈ ExternalEdges.ends g t.1 := by
  classical
  rcases t with ⟨i,b⟩
  cases b <;> simp [endpoint,ExternalEdges.ends]

theorem endpoint_injective (G : SimpleGraph V) (Q : SimpleGraph C)
    (g : Arc Q → V × V)
    (hG : ∀ i, G.Adj (g i).1 (g i).2)
    (hDis : ∀ i j, i ≠ j → Disjoint (ExternalEdges.ends g i) (ExternalEdges.ends g j)) :
    Function.Injective (endpoint Q g) := by
  intro x y hxy
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  have hij : i = j := by
    by_contra hn
    have hx := endpoint_mem Q g (i,b)
    have hy := endpoint_mem Q g (j,c)
    rw [← hxy] at hy
    exact Finset.disjoint_left.mp (hDis i j hn) hx hy
  subst j
  cases b <;> cases c
  · rfl
  · exact False.elim ((hG i).ne (by simpa [endpoint] using hxy))
  · exact False.elim ((hG i).ne' (by simpa [endpoint] using hxy))
  · rfl

theorem endpoint_edge (G : SimpleGraph V) (Q : SimpleGraph C)
    (g : Arc Q → V × V) (hG : ∀ i, G.Adj (g i).1 (g i).2)
    (t : Terminal Q) :
    G.Adj (endpoint Q g t) (endpoint Q g (mate Q t)) := by
  rcases t with ⟨i,b⟩
  cases b
  · exact hG i
  · exact (hG i).symm

theorem endpoint_cell (Q : SimpleGraph C) (f : V → C)
    (g : Arc Q → V × V)
    (hF : ∀ i, f (g i).1 = i.val.1 ∧ f (g i).2 = i.val.2)
    (t : Terminal Q) :
    f (endpoint Q g t) = cell Q t := by
  rcases t with ⟨i,b⟩
  cases b
  · exact (hF i).1
  · exact (hF i).2

theorem cell_edge (Q : SimpleGraph C) (t : Terminal Q) :
    Q.Adj (cell Q t) (cell Q (mate Q t)) := by
  rcases t with ⟨i,b⟩
  cases b
  · exact i.property
  · exact i.property.symm

def reverseArc (Q : SimpleGraph C) (i : Arc Q) : Arc Q :=
  ⟨(i.val.2,i.val.1),i.property.symm⟩

def reverseTerminal (Q : SimpleGraph C) (t : Terminal Q) : Terminal Q :=
  (reverseArc Q t.1, !t.2)

theorem reverse_invol (Q : SimpleGraph C) :
    Function.Involutive (reverseTerminal Q) := by
  rintro ⟨⟨⟨a,b⟩,hab⟩,i⟩
  cases i <;> rfl

theorem reverse_cell (Q : SimpleGraph C) (t : Terminal Q) :
    cell Q (reverseTerminal Q t) = cell Q t := by
  rcases t with ⟨i,b⟩
  cases b <;> rfl

abbrev AtColor (Q : SimpleGraph C) (parent : C → B) (color : Terminal Q → Bool)
    (b : B) (i : Bool) :=
  {t : Terminal Q // parent (cell Q t) = b ∧ color t = i}

def robustBalanceEquiv (Q : SimpleGraph C) (parent : C → B) (b : B) :
    AtColor Q parent Prod.snd b false ≃ AtColor Q parent Prod.snd b true where
  toFun x := ⟨reverseTerminal Q x.val,by rw [reverse_cell]; exact x.property.1,
    by
       change (!x.val.2) = true
       have hx : x.val.2 = false := x.property.2
       rw [hx]
       rfl⟩
  invFun x := ⟨reverseTerminal Q x.val,by rw [reverse_cell]; exact x.property.1,
    by
       change (!x.val.2) = false
       have hx : x.val.2 = true := x.property.2
       rw [hx]
       rfl⟩
  left_inv x := Subtype.ext (reverse_invol Q x.val)
  right_inv x := Subtype.ext (reverse_invol Q x.val)

noncomputable def neighborTerminalEquiv (Q : SimpleGraph C) (a : C) :
    {t : Terminal Q // cell Q t = a} ≃ Q.neighborSet a × Bool where
  toFun t := by
    rcases t with ⟨⟨i,b⟩,ht⟩
    cases b
    · exact (⟨i.val.2, by
        change i.val.1 = a at ht
        rw [← ht]
        exact i.property⟩, false)
    · exact (⟨i.val.1, by
        change i.val.2 = a at ht
        rw [← ht]
        exact i.property.symm⟩, true)
  invFun x := by
    rcases x with ⟨z,b⟩
    cases b
    · exact ⟨(⟨(a,z.val),z.property⟩,false),rfl⟩
    · exact ⟨(⟨(z.val,a),z.property.symm⟩,true),rfl⟩
  left_inv := by
    rintro ⟨⟨⟨⟨c,d⟩,hcd⟩,i⟩,hi⟩
    cases i
    · change c = a at hi
      subst c
      rfl
    · change d = a at hi
      subst d
      rfl
  right_inv := by
    rintro ⟨z,i⟩
    cases i <;> rfl

def halfFiberEquiv (Q : SimpleGraph C) (parent : C → B) (half : C → Bool)
    (a : B × Bool → C)
    (hA : ∀ b i, parent (a (b,i)) = b ∧ half (a (b,i)) = i)
    (hInv : ∀ c, a (parent c,half c) = c)
    (b : B) (i : Bool) :
    AtColor Q parent (fun t => half (cell Q t)) b i ≃
      {t : Terminal Q // cell Q t = a (b,i)} where
  toFun t := ⟨t.val,by
    have hh := hInv (cell Q t.val)
    have hb : parent (cell Q t.val) = b := t.property.1
    have hi : half (cell Q t.val) = i := t.property.2
    rw [hb,hi] at hh
    exact hh.symm⟩
  invFun t := ⟨t.val,by
    change parent (cell Q t.val) = b ∧ half (cell Q t.val) = i
    rw [t.property]
    exact hA b i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_terminal_bound (Q : SimpleGraph C) :
    Fintype.card (Terminal Q) ≤ 2*(Fintype.card C)^2 := by
  have h := Fintype.card_le_of_injective (fun i : Arc Q => i.val) Subtype.val_injective
  rw [Fintype.card_prod] at h
  rw [Fintype.card_prod,Fintype.card_bool,pow_two]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 h

def blockGraph (G : SimpleGraph V) (f : V → B) : SimpleGraph B where
  Adj a b := a ≠ b ∧ ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b
  symm.symm a b h := by
    obtain ⟨hn,x,y,hxy,hxa,hyb⟩ := h
    exact ⟨hn.symm,y,x,hxy.symm,hyb,hxa⟩
  loopless.irrefl a h := h.1 rfl

theorem quotient_preconnected (G : SimpleGraph V) (f : V → B)
    (hf : Function.Surjective f) (hG : G.Preconnected) :
    (blockGraph G f).Preconnected := by
  intro a b
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hf b
  obtain ⟨P⟩ := hG x y
  induction P with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | @cons x z y hx P ih =>
    have hStep : (blockGraph G f).Reachable (f x) (f z) := by
      by_cases h : f x = f z
      · rw [h]
      · have he : (blockGraph G f).Adj (f x) (f z) := ⟨h,x,z,hx,rfl,rfl⟩
        exact he.reachable
    exact hStep.trans ih

theorem quotient_covered (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (Q : SimpleGraph C)
    (hQ : ∀ x y, G.Adj x y → parent (f x) ≠ parent (f y) → Q.Adj (f x) (f y))
    (b c : B) (hbc : (blockGraph G (parent ∘ f)).Adj b c) :
    ∃ t : Terminal Q, parent (cell Q t) = b ∧
      parent (cell Q (mate Q t)) = c := by
  obtain ⟨hne,x,y,hxy,hxb,hyc⟩ := hbc
  have hne' : parent (f x) ≠ parent (f y) := by
    change parent (f x) = b at hxb
    change parent (f y) = c at hyc
    rw [hxb,hyc]
    exact hne
  exact ⟨(⟨(f x,f y),hQ x y hxy hne'⟩,false),hxb,hyc⟩

end DenseLovasz.Terminals

end

-- From DenseLovasz.RoutingInput
section

namespace DenseLovasz.RoutingInput

open Finset SimpleGraph
open DenseLovasz.CellOrbits DenseLovasz.Terminals
open scoped Classical
universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def CoherentAction (G : SimpleGraph V) (f : V → C) (parent : C → B) : Prop :=
  ∀ e : Equiv.Perm V, Aut G e →
    ∃ s : Equiv.Perm C, Lift G f e s ∧
      ∀ a b, parent (s a) = parent (s b) ↔ parent a = parent b

def externalGraph (G : SimpleGraph V) (f : V → C) (parent : C → B) :
    SimpleGraph C where
  Adj a b := parent a ≠ parent b ∧
    ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b
  symm.symm a b h := by
    obtain ⟨hn,x,y,hxy,hx,hy⟩ := h
    exact ⟨hn.symm,y,x,hxy.symm,hy,hx⟩
  loopless.irrefl a h := h.1 rfl

theorem fine_invariant (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (h : CoherentAction G f parent) : InvariantLabel G f := by
  intro e he
  obtain ⟨s,hs,_⟩ := h e he
  exact ⟨s,hs⟩

theorem external_aut (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s)
    (hs : ∀ a b, parent (s a) = parent (s b) ↔ parent a = parent b) :
    Aut (externalGraph G f parent) s := by
  intro a b
  constructor
  · rintro ⟨hn,x,y,hxy,hx,hy⟩
    have hne : parent a ≠ parent b := fun h => hn ((hs a b).mpr h)
    refine ⟨hne,e.symm x,e.symm y,?_,?_,?_⟩
    · apply (he.1 (e.symm x) (e.symm y)).mp
      simpa only [Equiv.apply_symm_apply] using hxy
    · apply s.injective
      rw [← he.2 (e.symm x),Equiv.apply_symm_apply,hx]
    · apply s.injective
      rw [← he.2 (e.symm y),Equiv.apply_symm_apply,hy]
  · rintro ⟨hn,x,y,hxy,hx,hy⟩
    refine ⟨fun h => hn ((hs a b).mp h),e x,e y,(he.1 x y).mpr hxy,?_,?_⟩
    · rw [he.2 x,hx]
    · rw [he.2 y,hy]

theorem external_transitive (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (hf : Function.Surjective f)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : CoherentAction G f parent) :
    ∀ a b : C, ∃ s : Equiv.Perm C, Aut (externalGraph G f parent) s ∧ s a = b := by
  intro a b
  obtain ⟨x,hx⟩ := hf a
  obtain ⟨y,hy⟩ := hf b
  obtain ⟨e,he,hxy⟩ := hTr x y
  obtain ⟨s,hs,hPar⟩ := hInv e he
  refine ⟨s,external_aut G f parent e s hs hPar,?_⟩
  have h := hs.2 x
  rw [hxy,hx,hy] at h
  exact h.symm

theorem degree_eq_under_aut (Q : SimpleGraph C) [DecidableRel Q.Adj]
    (s : Equiv.Perm C) (hs : Aut Q s) (a : C) :
    Q.degree (s a) = Q.degree a := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply card_bij (fun x _ => s x)
  · intro x hx
    have hh : Q.Adj a x := by simpa only [SimpleGraph.mem_neighborFinset] using hx
    have he := (hs a x).mpr hh
    simpa only [SimpleGraph.mem_neighborFinset] using he
  · intro x _ y _ h
    exact s.injective h
  · intro y hy
    have hh : Q.Adj (s a) y := by simpa only [SimpleGraph.mem_neighborFinset] using hy
    refine ⟨s.symm y,?_,s.apply_symm_apply y⟩
    have he : Q.Adj a (s.symm y) :=
      (hs a (s.symm y)).mp (by simpa only [Equiv.apply_symm_apply] using hh)
    simpa only [SimpleGraph.mem_neighborFinset] using he

theorem external_regular (G : SimpleGraph V) (f : V → C) (parent : C → B)
    [DecidableRel (externalGraph G f parent).Adj]
    (hf : Function.Surjective f)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : CoherentAction G f parent) :
    ∀ a b, (externalGraph G f parent).degree a = (externalGraph G f parent).degree b := by
  intro a b
  obtain ⟨s,hs,hab⟩ := external_transitive G f parent hf hTr hInv a b
  have h := degree_eq_under_aut (externalGraph G f parent) s hs a
  rw [hab] at h
  exact h.symm

theorem external_has_edge (G : SimpleGraph V) (f : V → C) (parent : C → B)
    [Nontrivial B] (hf : Function.Surjective f) (hParent : Function.Surjective parent)
    (hConn : G.Preconnected) : ∃ a b, (externalGraph G f parent).Adj a b := by
  let Qb := blockGraph G (parent ∘ f)
  have hQb : Qb.Preconnected := quotient_preconnected G (parent ∘ f) (hParent.comp hf) hConn
  obtain ⟨b,c,hbc⟩ := exists_pair_ne B
  obtain ⟨p⟩ := hQb b c
  have hEdge : ∀ {x y : B}, Qb.Walk x y → x ≠ y → ∃ a b, Qb.Adj a b := by
    intro x y w hn
    cases w with
    | nil => exact False.elim (hn rfl)
    | cons h w => exact ⟨_,_,h⟩
  obtain ⟨b',c',h⟩ := hEdge p hbc
  obtain ⟨hne,x,y,hxy,hx,hy⟩ := h
  have hne' : parent (f x) ≠ parent (f y) := by
    change parent (f x) = b' at hx
    change parent (f y) = c' at hy
    rw [hx,hy]
    exact hne
  exact ⟨f x,f y,hne',x,y,hxy,rfl,rfl⟩

theorem external_neighbor (G : SimpleGraph V) (f : V → C) (parent : C → B)
    [Nontrivial B] (hf : Function.Surjective f) (hParent : Function.Surjective parent)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : CoherentAction G f parent) (hConn : G.Preconnected) (a : C) :
    ∃ b, (externalGraph G f parent).Adj a b := by
  obtain ⟨x,y,hxy⟩ := external_has_edge G f parent hf hParent hConn
  obtain ⟨s,hs,hxa⟩ := external_transitive G f parent hf hTr hInv x a
  have h := (hs x y).mpr hxy
  rw [hxa] at h
  exact ⟨s y,h⟩

structure System (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (Q : SimpleGraph C) (color : Terminal Q → Bool) where
  g : Arc Q → V × V
  pair : Terminal Q → Terminal Q
  injective : Function.Injective (endpoint Q g)
  external : ∀ t, G.Adj (endpoint Q g t) (endpoint Q g (mate Q t))
  labels : ∀ t, f (endpoint Q g t) = cell Q t
  differentBlocks : ∀ t, parent (cell Q t) ≠ parent (cell Q (mate Q t))
  valid : CircuitFusion.Valid (parent ∘ cell Q) color pair
  connected : ∀ S : Finset (Terminal Q), CircuitFusion.Closed (mate Q) S →
    CircuitFusion.Closed pair S → S = ∅ ∨ S = univ
  nonemptyBlock : ∀ b : B, ∃ t, parent (cell Q t) = b
  cap : Fintype.card (Terminal Q) ≤ 2*(Fintype.card C)^2

theorem exists_system [Nonempty V] [Nontrivial B]
    (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (hf : Function.Surjective f) (hParent : Function.Surjective parent)
    (hConn : G.Preconnected)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : CoherentAction G f parent)
    (hSize : 4*(Fintype.card C)^4 < Fintype.card V)
    (color : Terminal (externalGraph G f parent) → Bool)
    (hBalance : ∀ b : B,
      Fintype.card (PairingInput.Fiber (parent ∘ cell (externalGraph G f parent)) color b false) =
      Fintype.card (PairingInput.Fiber (parent ∘ cell (externalGraph G f parent)) color b true)) :
    Nonempty (System G f parent (externalGraph G f parent) color) := by
  classical
  let Q := externalGraph G f parent
  have hQ : ∀ a b, Q.Adj a b → ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b :=
    fun _ _ h => h.2
  obtain ⟨g,hg,hDis⟩ := ExternalEdges.select_all_ordered G f hTr
    (fine_invariant G f parent hInv) Q.Adj hQ hSize
  have hG : ∀ i : Arc Q, G.Adj (g i).1 (g i).2 := fun i => (hg i).1
  have hF : ∀ i : Arc Q, f (g i).1 = i.val.1 ∧ f (g i).2 = i.val.2 :=
    fun i => (hg i).2
  have hDifferent : ∀ t : Terminal Q, parent (cell Q t) ≠ parent (cell Q (mate Q t)) :=
    fun t => (cell_edge Q t).1
  have hCoverage : ∀ x y, G.Adj x y → parent (f x) ≠ parent (f y) → Q.Adj (f x) (f y) :=
    fun x y hxy hn => ⟨hn,x,y,hxy,rfl,rfl⟩
  let Qb := blockGraph G (parent ∘ f)
  have hQb : Qb.Preconnected := quotient_preconnected G (parent ∘ f) (hParent.comp hf) hConn
  have hEdge : ∀ b c, Qb.Adj b c → ∃ t : Terminal Q,
      (parent ∘ cell Q) t = b ∧ (parent ∘ cell Q) (mate Q t) = c :=
    fun b c h => quotient_covered G f parent Q hCoverage b c h
  obtain ⟨p,hp,hCuts⟩ := PairingInput.pairing_of_connected_quotient Qb hQb
    (parent ∘ cell Q) color (mate Q) (mate_invol Q) (mate_ne Q) hEdge hBalance
  refine ⟨{ g := g
            pair := p
            injective := endpoint_injective G Q g hG hDis
            external := endpoint_edge G Q g hG
            labels := endpoint_cell Q f g hF
            differentBlocks := hDifferent
            valid := hp
            connected := hCuts
            nonemptyBlock := ?_
            cap := card_terminal_bound Q }⟩
  intro b
  obtain ⟨a,ha⟩ := hParent b
  obtain ⟨z,haz⟩ := external_neighbor G f parent hf hParent hTr hInv hConn a
  exact ⟨(⟨(a,z),haz⟩,false),ha⟩

end DenseLovasz.RoutingInput

end

-- From DenseLovasz.OneBlock
section

namespace DenseLovasz.OneBlock
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

theorem close_spanning_path (hOrder : 3 ≤ Fintype.card V)
    {a b : V} (P : G.Walk a b) (hP : P.IsPath)
    (hAll : ∀ v, v ∈ P.support) (hEdge : G.Adj b a) :
    G.IsHamiltonian := by
  classical
  let c : G.Walk b b := SimpleGraph.Walk.cons hEdge P
  have hHam : P.IsHamiltonian := hP.isHamiltonian_of_mem hAll
  have hLen := hHam.length_eq
  have hLength : 3 ≤ c.length := by
    change 3 ≤ P.length+1
    omega
  have hTail : c.tail = P.copy (by simp [c]) rfl := by simp [c]
  have hTailPath : c.tail.IsPath := by
    rw [hTail]
    simpa using hP
  have hC : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨hTailPath,hLength⟩
  have hTailHam : c.tail.IsHamiltonian := by
    apply hTailPath.isHamiltonian_of_mem
    intro v
    rw [hTail]
    simpa using hAll v
  intro _
  exact ⟨b,c,⟨hC,hTailHam⟩⟩

end DenseLovasz.OneBlock

end

-- From DenseLovasz.FinalAssembly
section

namespace DenseLovasz.FinalAssembly

open Finset SimpleGraph
open DenseLovasz.GlobalIslands DenseLovasz.Refinement
open DenseLovasz.CoarseLabels DenseLovasz.CoherentRefinement
open DenseLovasz.ReferenceRouting DenseLovasz.BlockRouting
open DenseLovasz.Terminals DenseLovasz.RoutingInput
open DenseLovasz.PairingInput DenseLovasz.CircuitFusion
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem robust_blocks (G : SimpleGraph V) [Nonempty V]
    (P : Setoid V) [Nontrivial (Block P)]
    (hInv : Invariant G P) (hTr : Transitive G) (hConn : G.Preconnected)
    (b0 : Block P) (C : ℕ)
    (hSize : 4*(Fintype.card (Block P))^4 < Fintype.card V)
    (hCap : 2*(Fintype.card (Block P))^2 ≤ C)
    (hRoute : Router (blockHost G P b0) C (fun _ _ => True)) :
    G.IsHamiltonian := by
  classical
  let f := blockLabel P
  let parent : Block P → Block P := id
  let Q := externalGraph G f parent
  let color : Terminal Q → Bool := Prod.snd
  have hf : Function.Surjective f := blockLabel_surjective P
  have hParent : Function.Surjective parent := fun b => ⟨b,rfl⟩
  have hAction : CoherentAction G f parent := by
    intro e he
    obtain ⟨s,hs⟩ := blockLabel_invariant G P hInv e he
    exact ⟨s,hs,fun a b => s.injective.eq_iff⟩
  have hBal : ∀ b : Block P,
      Fintype.card (Fiber (parent ∘ cell Q) color b false) =
      Fintype.card (Fiber (parent ∘ cell Q) color b true) := by
    intro b
    exact Fintype.card_congr (robustBalanceEquiv Q parent b)
  obtain ⟨S⟩ := exists_system G f parent hf hParent hConn hTr hAction
    hSize color hBal
  obtain ⟨D⟩ := exists_transport G f hf b0 hTr (blockLabel_invariant G P hInv)
  let emb := endpoint Q S.g
  let block := parent ∘ cell Q
  have hLabel : ∀ t, blockLabel P (emb t) = block t := S.labels
  have hTerminalCap : Fintype.card (Terminal Q) ≤ C := S.cap.trans hCap
  obtain ⟨t,ht⟩ := S.nonemptyBlock b0
  letI : Nonempty (Terminal Q) := ⟨t⟩
  apply assemble G (blockLabel P) emb block color (mate Q) S.pair
    (mate_invol Q) (mate_ne Q) S.valid S.injective hLabel S.differentBlocks
    S.external S.connected
  intro b
  exact local_of_reference G P b0 b D C (fun _ _ => True) hRoute emb block
    color S.pair S.valid S.injective hLabel (S.nonemptyBlock b) hTerminalCap
    (fun _ => trivial)

theorem reference_color_at (G : SimpleGraph V) (P : Setoid V)
    (b0 b : Block P) (D : Transport G (blockLabel P) b0)
    (c : ↥b0.val → Bool) (x : ↥b.val) :
    c ((blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)).symm x) =
      (fine D (liftColor P b0 c) x.val).2 := by
  let E := blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)
  have hx : blockLabel P x.val = b := (label_iff_mem P _ b).mpr x.property
  have h := liftColor_at P b0 c (E.symm x)
  change liftColor P b0 c ((D.perm b).symm x.val) = c (E.symm x) at h
  change c (E.symm x) =
    liftColor P b0 c ((D.perm (blockLabel P x.val)).symm x.val)
  rw [hx]
  exact h.symm

set_option maxHeartbeats 2000000 in

theorem bipartite_blocks (G : SimpleGraph V) [Nonempty V]
    (P : Setoid V) [Nontrivial (Block P)]
    (hInv : Invariant G P) (hTr : Transitive G) (hConn : G.Preconnected)
    (b0 : Block P) (C : ℕ) (c : ↥b0.val → Bool)
    (hCut : LocalCutInvariant G P b0 c)
    (hSides : ∀ i : Bool, ∃ x : ↥b0.val, c x = i)
    (hSize : 4*(Fintype.card (Block P × Bool))^4 < Fintype.card V)
    (hCap : 2*(Fintype.card (Block P × Bool))^2 ≤ C)
    (hRoute : Router (blockHost G P b0) C (fun x y => c x = false ∧ c y = true)) :
    G.IsHamiltonian := by
  classical
  obtain ⟨D,hf,hAction⟩ := actual_coherent_refinement G P hInv hTr b0 c hCut hSides
  let f := fine D (liftColor P b0 c)
  let parent : Block P × Bool → Block P := Prod.fst
  let Q := externalGraph G f parent
  let color : Terminal Q → Bool := fun t => (cell Q t).2
  have hParent : Function.Surjective parent := fun b => ⟨(b,false),rfl⟩
  have hAction' : CoherentAction G f parent := hAction
  letI : DecidableRel Q.Adj := Classical.decRel _
  have hReg : ∀ a b, Q.degree a = Q.degree b :=
    external_regular G f parent hf hTr hAction'
  have hBal : ∀ b : Block P,
      Fintype.card (Fiber (parent ∘ cell Q) color b false) =
      Fintype.card (Fiber (parent ∘ cell Q) color b true) := by
    intro b

    let L := (halfFiberEquiv Q parent Prod.snd id (fun _ _ => ⟨rfl,rfl⟩)
      (fun a => by cases a; rfl) b false).trans (neighborTerminalEquiv Q (b,false))
    let R := (halfFiberEquiv Q parent Prod.snd id (fun _ _ => ⟨rfl,rfl⟩)
      (fun a => by cases a; rfl) b true).trans (neighborTerminalEquiv Q (b,true))
    have hN : Fintype.card (Q.neighborSet (b,false)) =
        Fintype.card (Q.neighborSet (b,true)) := by
      rw [SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.card_neighborSet_eq_degree]
      exact hReg (b,false) (b,true)
    let N : Q.neighborSet (b,false) ≃ Q.neighborSet (b,true) :=
      Fintype.equivOfCardEq hN
    let E : Fiber (parent ∘ cell Q) color b false ≃
        Fiber (parent ∘ cell Q) color b true :=
      L.trans ((Equiv.prodCongr N (Equiv.refl Bool)).trans R.symm)
    exact @Fintype.card_congr _ _
      (fiberFintype (parent ∘ cell Q) color b false)
      (fiberFintype (parent ∘ cell Q) color b true) E
  obtain ⟨S⟩ := exists_system G f parent hf hParent hConn hTr hAction'
    hSize color hBal
  let emb := endpoint Q S.g
  let block := parent ∘ cell Q
  have hLabel : ∀ t, blockLabel P (emb t) = block t := by
    intro t
    exact congrArg Prod.fst (S.labels t)
  have hColor : ∀ t, (f (emb t)).2 = color t := fun t =>
    congrArg Prod.snd (S.labels t)
  have hTerminalCap : Fintype.card (Terminal Q) ≤ C := S.cap.trans hCap
  obtain ⟨t,ht⟩ := S.nonemptyBlock b0
  letI : Nonempty (Terminal Q) := ⟨t⟩
  apply assemble G (blockLabel P) emb block color (mate Q) S.pair
    (mate_invol Q) (mate_ne Q) S.valid S.injective hLabel S.differentBlocks
    S.external S.connected
  intro b
  apply local_of_reference G P b0 b D C (fun x y => c x = false ∧ c y = true)
    hRoute emb block color S.pair S.valid S.injective hLabel (S.nonemptyBlock b)
    hTerminalCap
  intro i
  let x : ↥b.val :=
    ⟨emb i.val,(label_iff_mem P _ b).mp ((hLabel i.val).trans i.property.1)⟩
  let y : ↥b.val :=
    ⟨emb (S.pair i.val),(label_iff_mem P _ b).mp
      ((hLabel (S.pair i.val)).trans ((S.valid.within i.val).trans i.property.1))⟩
  let E := blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)
  change c (E.symm x) = false ∧ c (E.symm y) = true
  rw [reference_color_at G P b0 b D c x,reference_color_at G P b0 b D c y]
  have hFalse : color i.val = false := i.property.2
  have hFlip := S.valid.flip i.val
  have hTrue : color (S.pair i.val) = true := by
    rw [hFalse] at hFlip
    cases h : color (S.pair i.val)
    · exact False.elim (hFlip h)
    · rfl
  exact ⟨(hColor i.val).trans hFalse,(hColor (S.pair i.val)).trans hTrue⟩

theorem router_cycle {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (C : ℕ) (Allowed : W → W → Prop)
    (hRoute : Router H C Allowed) (hC : 1 ≤ C)
    (hOrder : 3 ≤ Fintype.card W) (a b : W)
    (hEdge : H.Adj a b) (hAllow : Allowed a b) :
    H.IsHamiltonian := by
  classical
  let J := ULift.{u} (Fin 1)
  let j0 : J := ⟨0⟩
  have hJ : Fintype.card J = 1 := by simp [J]
  have hPos : 0 < Fintype.card J := by rw [hJ]; decide
  have hCap : Fintype.card J ≤ C := by rwa [hJ]
  have hInj (w : W) : Function.Injective (fun _ : J => w) :=
    fun i j _ => Subsingleton.elim i j
  obtain ⟨R,hPath,hSep,hAll⟩ := hRoute J hPos hCap (fun _ => a) (fun _ => b)
    (hInj a) (hInj b) (fun _ _ => hEdge.ne) (fun _ => hAllow)
  apply DenseLovasz.OneBlock.close_spanning_path H hOrder (R j0) (hPath j0) ?_ hEdge.symm
  intro v
  obtain ⟨i,hi⟩ := hAll v
  have he : i = j0 := Subsingleton.elim _ _
  have hs := congrArg (fun j : J => (R j).support) he
  rw [← hs]
  exact hi

theorem single_block_lift (G : SimpleGraph V) (P : Setoid V)
    [Subsingleton (Block P)] (b0 : Block P)
    (hHam : (blockHost G P b0).IsHamiltonian) : G.IsHamiltonian := by
  classical
  let F : blockHost G P b0 →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  have hBij : Function.Bijective F := by
    refine ⟨Subtype.val_injective,?_⟩
    intro v
    have hv : blockLabel P v = b0 := Subsingleton.elim _ _
    exact ⟨⟨v,(label_iff_mem P v b0).mp hv⟩,rfl⟩
  have hCard := Fintype.card_congr (Equiv.ofBijective F hBij)
  intro hOne
  have hNotOne : Fintype.card ↥b0.val ≠ 1 := by
    intro h
    exact hOne (hCard.symm.trans h)
  obtain ⟨x,w,hw⟩ := hHam hNotOne
  exact ⟨F x,w.map F,SimpleGraph.Walk.IsHamiltonianCycle.map hBij hw⟩

end DenseLovasz.FinalAssembly

end

-- From OverfullWork.MaximumTwoCore
section

namespace OverfullWork.PrunedCore
open SimpleGraph Finset
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

def neighboursIn (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) : ℕ :=
  ((G.neighborFinset x).filter fun y => y∈T).card

end OverfullWork.PrunedCore

end

-- From OverfullWork.RobustExpansionFinite
section

namespace OverfullWork.RobustExpansion
open SimpleGraph Finset PrunedCore
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem neighboursIn_eq_filter_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : neighboursIn G S v=(S.filter fun x => G.Adj v x).card := by
  unfold neighboursIn
  congr 1
  ext x
  simp only [mem_filter,mem_neighborFinset]
  tauto

end OverfullWork.RobustExpansion

end

-- From OverfullWork.DirectedRobustExpansion
section

namespace OverfullWork.DirectedRobustExpansion
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def inNeighbours (D : Digraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter fun u => D.Adj u v).card

noncomputable def inDegree (D : Digraph V) (v : V) : ℕ := inNeighbours D univ v

noncomputable def outDegree (D : Digraph V) (v : V) : ℕ :=
  (univ.filter fun w => D.Adj v w).card

noncomputable def incidences (D : Digraph V) (S T : Finset V) : ℕ :=
  ∑ v ∈ T,inNeighbours D S v

noncomputable def neighbourhood (D : Digraph V) (r : ℕ) (S : Finset V) : Finset V :=
  univ.filter fun v => r ≤ inNeighbours D S v

def IsRobustAt (D : Digraph V) (r t : ℕ) : Prop :=
  ∀ S : Finset V,t ≤ S.card → S.card+t ≤ Fintype.card V →
    S.card+r ≤ (neighbourhood D r S).card

theorem incidences_eq_sum (D : Digraph V) (S T : Finset V) :
    (incidences D S T:ℝ)=∑ v ∈ T,∑ u ∈ S,if D.Adj u v then (1:ℝ) else 0 := by
  simp only [incidences,inNeighbours,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]

end OverfullWork.DirectedRobustExpansion

end

-- From OverfullWork.DirectedReverseRobustExpansion
section

namespace OverfullWork.DirectedRobustExpansion
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]

def reverse (D : Digraph V) : Digraph V := ⟨fun x y => D.Adj y x⟩

omit [Fintype V] in
private theorem incidences_reverse (D : Digraph V) (S T : Finset V) :
    incidences D S T = incidences (reverse D) T S := by
  change (∑ v ∈ T, (S.filter fun u => D.Adj u v).card) =
    ∑ u ∈ S, (T.filter fun v => D.Adj u v).card
  simp only [card_filter]
  rw [sum_comm]

omit [Fintype V] in
private theorem incidences_ge (D : Digraph V) (S T : Finset V) (k : ℕ)
    (h : ∀ v ∈ T, k ≤ inNeighbours D S v) :
    T.card*k ≤ incidences D S T := by
  simpa [incidences] using (sum_le_sum h :
    (∑ _v ∈ T, k) ≤ ∑ v ∈ T, inNeighbours D S v)

omit [Fintype V] in
private theorem incidences_le (D : Digraph V) (S T : Finset V) (k : ℕ)
    (h : ∀ v ∈ T, inNeighbours D S v ≤ k) :
    incidences D S T ≤ T.card*k := by
  simpa [incidences] using (sum_le_sum h :
    (∑ v ∈ T, inNeighbours D S v) ≤ ∑ _v ∈ T, k)

theorem reverse_robust_of_robust (D : Digraph V) {r s t : ℕ}
    (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t)
    (hBudget : s*Fintype.card V ≤ r*(r-s))
    (hIn : ∀ v, 2*t ≤ inDegree D v)
    (hD : IsRobustAt D r t) : IsRobustAt (reverse D) s (2*t) := by
  intro S hSlo hShi
  by_contra hFail
  let B := neighbourhood (reverse D) s S
  let T := univ \ B
  let C := neighbourhood D r T ∩ S
  change ¬ S.card+s ≤ B.card at hFail
  have hBC : B.card+T.card = Fintype.card V := by
    rw [add_comm]
    exact (card_sdiff_add_card_eq_card (subset_univ B)).trans card_univ
  have hBad : B.card < S.card+s := Nat.lt_of_not_ge hFail
  have hTlo : t ≤ T.card := by omega
  have hSmall : ∀ v ∈ T, inNeighbours (reverse D) S v ≤ s := by
    intro v hv
    have h := (mem_sdiff.mp hv).2
    simp only [B, neighbourhood, mem_filter, mem_univ, true_and, not_le] at h
    omega
  have hEdgeBound := incidences_le (reverse D) S T s hSmall
  rw [← incidences_reverse] at hEdgeBound
  have hBound := hEdgeBound.trans (Nat.mul_le_mul_right s (card_le_univ T))
  rw [Nat.mul_comm _ s] at hBound
  have hBlo : t ≤ B.card := by
    by_contra h
    have hDeg : ∀ v ∈ S, t+1 ≤ inNeighbours D T v := by
      intro v _
      have hTotal := hIn v
      have hDisj := card_le_card_sdiff_add_card
        (s := univ.filter (fun u => D.Adj u v)) (t := B)
      have hEq : (univ.filter (fun u => D.Adj u v) \ B).card = inNeighbours D T v := by
        congr 1
        ext u
        simp [T, and_comm]
      change 2*t ≤ (univ.filter (fun u => D.Adj u v)).card at hTotal
      omega
    have hLower := incidences_ge D T S (t+1) hDeg
    have hStrict : r*(r-s) < S.card*(t+1) := by
      apply Nat.mul_lt_mul_of_le_of_lt (by omega) (by omega)
      omega
    omega
  have hGrow := hD T hTlo (by omega)
  have hClo : r-s+1 ≤ C.card := by
    have hPart := card_union_add_card_inter (neighbourhood D r T) S
    have hUniv := card_le_univ (neighbourhood D r T ∪ S)
    change r-s+1 ≤ (neighbourhood D r T ∩ S).card
    omega
  have hCdeg : ∀ v ∈ C, r ≤ inNeighbours D T v := by
    intro v hv
    exact (mem_filter.mp (mem_inter.mp hv).1).2
  have hLower := incidences_ge D T C r hCdeg
  have hSub : incidences D T C ≤ incidences D T S := sum_le_sum_of_subset inter_subset_right
  have hStrict : r*(r-s) < C.card*r := by
    rw [Nat.mul_comm r (r-s)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

end OverfullWork.DirectedRobustExpansion

end

-- From OverfullWork.DirectedAlternatingPaths
section

namespace OverfullWork.DirectedAlternatingPaths
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V]

def step (D : Digraph V) (i : ℕ) : Digraph V :=
  if i % 2 = 0 then D else reverse D

noncomputable def layer (D : Digraph V) (r : ℕ) (u : V) : ℕ → Finset V
  | 0 => univ.filter (D.Adj u)
  | k+1 => neighbourhood (step D (k+1)) r (layer D r u k)

private theorem neighbourhood_eq_univ (D : Digraph V) (S : Finset V) (r t : ℕ)
    (hSize : Fintype.card V ≤ S.card+t) (hDeg : ∀ v, r+t ≤ inDegree D v) :
    neighbourhood D r S = univ := by
  apply eq_univ_of_forall
  intro v
  apply mem_filter.mpr ⟨mem_univ _, ?_⟩
  let A := univ.filter (fun w => D.Adj w v)
  have hA : A.card = inDegree D v := rfl
  have hI : (S ∩ A).card = inNeighbours D S v := by
    congr 1
    ext w
    simp [A]
  have hSum := card_union_add_card_inter S A
  have hUpper := card_le_univ (S ∪ A)
  have hDegree := hDeg v
  omega

private theorem layer_growth (D : Digraph V) {r t : ℕ} (u : V)
    (hRobust : ∀ i, IsRobustAt (step D i) r t)
    (hDegree : ∀ i v, r+t ≤ inDegree (step D i) v)
    (hStart : t ≤ outDegree D u) (k : ℕ) :
    layer D r u k = univ ∨ t+k*r ≤ (layer D r u k).card := by
  induction k with
  | zero => exact Or.inr (by simpa [layer, outDegree] using hStart)
  | succ k ih =>
    by_cases hSize : Fintype.card V ≤ (layer D r u k).card+t
    · exact Or.inl (neighbourhood_eq_univ _ _ r t hSize (hDegree (k+1)))
    · have hLower := ih.resolve_left (fun h => hSize (by simp [h]))
      have hGrow := hRobust (k+1) (layer D r u k) (by omega) (by omega)
      exact Or.inr (by rw [Nat.succ_mul]; change _ ≤ (neighbourhood _ _ _).card; omega)

private theorem extract (D : Digraph V) (r : ℕ) (u : V) (k : ℕ) :
    ∀ (Z : Finset V) (v : V), u ∉ Z → v ∉ Z → u ≠ v →
      Z.card+k+2 ≤ r → v ∈ layer D r u k →
      ∃ f : Fin (k+2) → V, Function.Injective f ∧ f 0 = u ∧ f (Fin.last (k+1)) = v ∧
        (∀ i : Fin (k+1), (step D i).Adj (f i.castSucc) (f i.succ)) ∧
        ∀ i, f i ∉ Z := by
  induction k with
  | zero =>
    intro Z v hu hv huv _ hLayer
    have hEdge : D.Adj u v := (mem_filter.mp hLayer).2
    refine ⟨Fin.snoc (fun _ : Fin 1 => u) v, ?_, by simp, Fin.snoc_last .., ?_, ?_⟩
    · exact Fin.snoc_injective_iff.mpr
        ⟨fun _ _ _ => Subsingleton.elim _ _, by simpa using huv.symm⟩
    · intro i
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [step, Fin.snoc, Fin.lastCases] using hEdge
    · intro i
      induction i using Fin.lastCases <;> simpa using ‹_ ∉ Z›
  | succ k ih =>
    intro Z v hu hv huv hBudget hLayer
    let A := (layer D r u k).filter (fun w => (step D (k+1)).Adj w v)
    let B := insert u (insert v Z)
    have hA : r ≤ A.card := (mem_filter.mp hLayer).2
    have hB : B.card ≤ Z.card+2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
    have hPos : 0 < (A \ B).card := by
      have h := card_le_card_sdiff_add_card (s := A) (t := B)
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hPos
    obtain ⟨hwA, hwB⟩ := mem_sdiff.mp hw
    obtain ⟨hwLayer, hwEdge⟩ := mem_filter.mp hwA
    have hw' : w ≠ u ∧ w ≠ v ∧ w ∉ Z := by simpa [B] using hwB
    have hZ' := card_insert_le v Z
    obtain ⟨f, hf, hFirst, hLast, hEdges, hAvoid⟩ :=
      ih (insert v Z) w (by simp [huv, hu]) (by simp [hw'.2.1, hw'.2.2])
        hw'.1.symm (by omega) hwLayer
    refine ⟨Fin.snoc f v, Fin.snoc_injective_iff.mpr ⟨hf, ?_⟩,
      by simpa using hFirst, by simp, ?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact hAvoid i (mem_insert_self _ _)
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [Fin.succ_last, hLast] using hwEdge
      | cast j =>
        simpa only [Fin.val_castSucc, Fin.snoc_castSucc, ← Fin.castSucc_succ]
          using hEdges j
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hv
      | cast j => simpa using (fun hz => hAvoid j (mem_insert_of_mem hz) : f j ∉ Z)

theorem exists_alternating_path_avoiding (D : Digraph V) {r t : ℕ}
    (hr : 0 < r) (hRobust : ∀ i, IsRobustAt (step D i) r t)
    (hDegree : ∀ i v, r+t ≤ inDegree (step D i) v)
    (Z : Finset V) (u v : V) (hu : u ∉ Z) (hv : v ∉ Z) (huv : u ≠ v)
    (hBudget : Z.card+Fintype.card V/r+8 ≤ r) :
    ∃ k, k % 4 = 0 ∧ k+2 ≤ Fintype.card V/r+8 ∧
      ∃ f : Fin (k+2) → V, Function.Injective f ∧ f 0 = u ∧ f (Fin.last (k+1)) = v ∧
        (∀ i : Fin (k+1), (step D i).Adj (f i.castSucc) (f i.succ)) ∧
        ∀ i, f i ∉ Z := by
  let q := Fintype.card V/r
  let k := 4*((q+2)/4+1)
  have hk : q+2 < k ∧ k ≤ q+6 ∧ k % 4 = 0 := by omega
  have hStart : t ≤ outDegree D u := by
    have hd := hDegree 1 u
    change r+t ≤ outDegree D u at hd
    omega
  have hDiv := Nat.lt_mul_div_succ (Fintype.card V) hr
  have hGrow : Fintype.card V < t+(k-1)*r := by
    have hMul := Nat.mul_le_mul_right r (show q+1 ≤ k-1 by omega)
    change Fintype.card V < r*(q+1) at hDiv
    rw [Nat.mul_comm r (q+1)] at hDiv
    omega
  have hFull := (layer_growth D u hRobust hDegree hStart (k-1)).resolve_right
    (fun h => by have := card_le_univ (layer D r u (k-1)); omega)
  have hNext := neighbourhood_eq_univ (step D k) (layer D r u (k-1)) r t
    (by simp [hFull]) (hDegree k)
  have hkEq : k-1+1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hk.1))
  have hLayer : v ∈ layer D r u k := by
    conv_lhs => rw [← hkEq]
    change v ∈ neighbourhood (step D (k-1+1)) r (layer D r u (k-1))
    rw [hkEq, hNext]
    exact mem_univ _
  exact ⟨k, hk.2.2, by omega, extract D r u k Z v hu hv huv (by omega) hLayer⟩

theorem exists_alternating_path_of_out_robust (D : Digraph V) {r s t : ℕ}
    (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t)
    (hRevBudget : s*Fintype.card V ≤ r*(r-s))
    (hIn : ∀ v, 2*t+s ≤ inDegree D v) (hOut : ∀ v, 2*t+s ≤ outDegree D v)
    (hRobust : IsRobustAt D r t)
    (Z : Finset V) (u v : V) (hu : u ∉ Z) (hv : v ∉ Z) (huv : u ≠ v)
    (hBudget : Z.card+Fintype.card V/s+8 ≤ s) :
    ∃ k, k % 4 = 0 ∧ k+2 ≤ Fintype.card V/s+8 ∧
      ∃ f : Fin (k+2) → V, Function.Injective f ∧ f 0 = u ∧ f (Fin.last (k+1)) = v ∧
        (∀ i : Fin (k+1), (step D i).Adj (f i.castSucc) (f i.succ)) ∧
        ∀ i, f i ∉ Z := by
  apply exists_alternating_path_avoiding D (t := 2*t) hs _ _ Z u v hu hv huv hBudget
  · intro i
    by_cases hi : i % 2 = 0
    · rw [step, if_pos hi]
      intro S hlo hhi
      have hGrowth := hRobust S (by omega) (by omega)
      have hSub : neighbourhood D r S ⊆ neighbourhood D s S := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hsr.trans (mem_filter.mp hx).2⟩
      exact (Nat.add_le_add_left hsr _).trans (hGrowth.trans (card_le_card hSub))
    · rw [step, if_neg hi]
      exact reverse_robust_of_robust D hs hsr hrt hRevBudget
        (fun w => (Nat.le_add_right _ _).trans (hIn w)) hRobust
  · intro i w
    by_cases hi : i % 2 = 0
    · simpa [step, hi, Nat.add_comm] using hIn w
    · rw [step, if_neg hi, Nat.add_comm]
      exact hOut w

end OverfullWork.DirectedAlternatingPaths

end

-- From OverfullWork.DirectedListRoutes
section

namespace OverfullWork.DirectedListRoutes
variable {V : Type*}
open scoped Classical

set_option maxHeartbeats 4000000 in
def Route (D : Digraph V) (x y : V) (tail : List V) : Prop :=
  (x :: tail).IsChain D.Adj ∧ (x :: tail).getLast?=some y

set_option maxHeartbeats 4000000 in
theorem nil_route (D : Digraph V) (x : V) : Route D x x [] := by
  exact ⟨.singleton _,rfl⟩

set_option maxHeartbeats 4000000 in
theorem snoc_route (D : Digraph V) {x y z : V} {tail : List V}
    (h : Route D x y tail) (hyz : D.Adj y z) : Route D x z (tail ++ [z]) := by
  constructor
  · change ((x :: tail) ++ [z]).IsChain D.Adj
    apply h.1.append (.singleton _)
    intro u hu v hv
    have hu' : u=y := by
      have hh : y=u := by simpa only [h.2,Option.mem_some_iff] using hu
      exact hh.symm
    have hv' : v=z := by
      have hh : z=v := by simpa using hv
      exact hh.symm
    subst u;subst v;exact hyz
  · change ((x :: tail) ++ [z]).getLast?=some z
    exact (List.getLast?_append_of_ne_nil (x :: tail) (by simp)).trans rfl

set_option maxHeartbeats 4000000 in
theorem erase_loops (D : Digraph V) (x y : V) (tail : List V)
    (h : Route D x y tail) :
    ∃ s,Route D x y s ∧ (x :: s).Nodup ∧ s.length≤tail.length ∧
      ∀ v∈x :: s,v∈x :: tail := by
  have main : ∀ n : ℕ,∀ (l : List V),l.length=n → ∀ x : V,
      Route D x y l → ∃ s,Route D x y s ∧ (x :: s).Nodup ∧ s.length≤l.length ∧
        ∀ v∈x :: s,v∈x :: l := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hn x hR
      cases l with
      | nil => exact ⟨[],hR,by simp,le_rfl,fun _ hh => hh⟩
      | cons z zs =>
        by_cases hx : x∈z :: zs
        · obtain ⟨pre,post,hSplit⟩ := List.append_of_mem hx
          have hChain : ((x :: pre) ++ (x :: post)).IsChain D.Adj := by
            simpa only [List.cons_append,←hSplit] using hR.1
          have hLast : (x :: post).getLast?=some y := by
            have hh := hR.2
            change (x :: z :: zs).getLast?=some y at hh
            rw [hSplit] at hh
            change ((x :: pre) ++ (x :: post)).getLast?=some y at hh
            simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using hh
          have hLength : post.length<n := by
            have hh := congrArg List.length hSplit
            simp only [List.length_cons,List.length_append] at hn hh
            omega
          obtain ⟨s,hs,hSimple,hLen,hSub⟩ := ih post.length hLength post rfl x
            ⟨hChain.right_of_append,hLast⟩
          refine ⟨s,hs,hSimple,by simp only [List.length_cons] at hn ⊢;omega,?_⟩
          intro v hv
          have hh := hSub v hv
          rw [hSplit]
          simp only [List.mem_cons,List.mem_append] at ⊢ hh
          tauto
        · have hTail : Route D z y zs :=
            ⟨hR.1.tail,by simpa only [List.getLast?_cons_cons] using hR.2⟩
          obtain ⟨s,hs,hSimple,hLen,hSub⟩ := ih zs.length (by simp only [List.length_cons] at hn;omega) zs rfl z hTail
          refine ⟨z :: s,⟨List.IsChain.cons_cons hR.1.rel hs.1,?_⟩,?_,by simpa using hLen,?_⟩
          · simpa only [List.getLast?_cons_cons] using hs.2
          · apply List.nodup_cons.mpr
            exact ⟨fun hv => hx (hSub x hv),hSimple⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl|hv
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hSub v hv)
  exact main tail.length tail rfl x h

end OverfullWork.DirectedListRoutes

end

-- From OverfullWork.DirectedRobustShortPaths
section

namespace OverfullWork.DirectedRobustShortPaths
open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical
variable {V : Type*} [Fintype V]

set_option maxHeartbeats 8000000 in
noncomputable def ball (D : Digraph V) (Z : Finset V) (x : V) (k : ℕ) : Finset V :=
  univ.filter fun v => ∃ l,Route D x v l ∧ l.length ≤ k ∧ ∀ z∈x :: l,z∉Z

set_option maxHeartbeats 8000000 in
theorem mem_ball (D : Digraph V) (Z : Finset V) (x v : V) (k : ℕ) :
    v∈ball D Z x k ↔ ∃ l,Route D x v l ∧ l.length ≤ k ∧ ∀ z∈x :: l,z∉Z := by
  simp [ball]

set_option maxHeartbeats 8000000 in
theorem outdegree_le_ball_one (D : Digraph V) (Z : Finset V) (x : V) (hx : x∉Z) :
    outDegree D x  ≤  (ball D Z x 1).card+Z.card := by
  let A := univ.filter fun v => D.Adj x v
  have hSub : A\Z⊆ball D Z x 1 := by
    intro v hv
    obtain ⟨hvA,hvZ⟩ := mem_sdiff.mp hv
    have hEdge : D.Adj x v := (mem_filter.mp hvA).2
    apply (mem_ball D Z x v 1).mpr
    refine ⟨[v],snoc_route D (nil_route D x) hEdge,by simp,?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl  <;> assumption
  have hh := card_le_card_sdiff_add_card (s:=A) (t:=Z)
  exact hh.trans (Nat.add_le_add_right (card_le_card hSub) _)

set_option maxHeartbeats 8000000 in
theorem neighbourhood_subset_next (D : Digraph V) (Z : Finset V) (x : V)
    (k r : ℕ) (hr : 0 < r) :
    neighbourhood D r (ball D Z x k)\Z⊆ball D Z x (k+1) := by
  intro v hv
  obtain ⟨hvN,hvZ⟩ := mem_sdiff.mp hv
  have hPos : 0 < inNeighbours D (ball D Z x k) v := hr.trans_le (mem_filter.mp hvN).2
  obtain ⟨u,hu⟩ := card_pos.mp hPos
  obtain ⟨huB,hEdge⟩ := mem_filter.mp hu
  obtain ⟨l,hRoute,hLen,hAvoid⟩ := (mem_ball D Z x u k).mp huB
  refine (mem_ball D Z x v (k+1)).mpr ⟨l++[v],snoc_route D hRoute hEdge,by simp;omega,?_⟩
  intro z hz
  change z∈(x :: l)++[v] at hz
  rcases List.mem_append.mp hz with hz|hz
  · exact hAvoid z hz
  · exact List.mem_singleton.mp hz ▸ hvZ

set_option maxHeartbeats 8000000 in
theorem exists_route_of_large_ball (D : Digraph V) (Z : Finset V) (x y : V)
    (t k : ℕ) (hyZ : y∉Z) (hy : t ≤ inDegree D y)
    (hLarge : Fintype.card V < (ball D Z x k).card+t) :
    ∃ l,Route D x y l ∧ l.length ≤ k+1 ∧ ∀ z∈x :: l,z∉Z := by
  let A := univ.filter fun u => D.Adj u y
  have hCount := card_union_add_card_inter (ball D Z x k) A
  have hBound := card_le_univ (ball D Z x k∪A)
  have hA : A.card=inDegree D y := rfl
  have hPos : 0 < ((ball D Z x k)∩A).card := by omega
  obtain ⟨u,hu⟩ := card_pos.mp hPos
  obtain ⟨huB,huA⟩ := mem_inter.mp hu
  have hEdge := (mem_filter.mp huA).2
  obtain ⟨l,hRoute,hLen,hAvoid⟩ := (mem_ball D Z x u k).mp huB
  refine ⟨l++[y],snoc_route D hRoute hEdge,by simp;omega,?_⟩
  intro z hz
  change z∈(x :: l)++[y] at hz
  rcases List.mem_append.mp hz with hz|hz
  · exact hAvoid z hz
  · exact List.mem_singleton.mp hz ▸ hyZ

set_option maxHeartbeats 8000000 in
theorem exists_route_of_robust_growth (D : Digraph V) (Z : Finset V)
    (r r' t k : ℕ) (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hBudget : Z.card+r' ≤ r) (hGrowth : Fintype.card V < t+k*r')
    (x y : V) (hxZ : x∉Z) (hyZ : y∉Z)
    (hx : t+Z.card ≤ outDegree D x) (hy : t ≤ inDegree D y) :
    ∃ l,Route D x y l ∧ l.length ≤ k+2 ∧ ∀ z∈x :: l,z∉Z := by
  by_contra hn
  have hUpper : ∀ j,j ≤ k → (ball D Z x (j+1)).card+t ≤ Fintype.card V := by
    intro j hj
    by_contra hh
    obtain ⟨l,hRoute,hLen,hAvoid⟩ := exists_route_of_large_ball D Z x y t (j+1)
      hyZ hy (Nat.lt_of_not_ge hh)
    exact hn ⟨l,hRoute,by omega,hAvoid⟩
  have hLower : ∀ j,j ≤ k → t+j*r' ≤ (ball D Z x (j+1)).card := by
    intro j
    induction j with
    | zero =>
      intro _
      have hh := outdegree_le_ball_one D Z x hxZ
      simp only [zero_mul,add_zero,zero_add]
      omega
    | succ j ih =>
      intro hj
      have hlo := ih (by omega)
      have hGrow := hRobust (ball D Z x (j+1)) (by omega) (hUpper j (by omega))
      have hSub := card_le_card (neighbourhood_subset_next D Z x (j+1) r (by omega))
      have hDelete := card_le_card_sdiff_add_card
        (s:=neighbourhood D r (ball D Z x (j+1))) (t:=Z)
      rw [Nat.succ_mul]
      omega
  have hlo := hLower k le_rfl
  have hBound := card_le_univ (ball D Z x (k+1))
  omega

set_option maxHeartbeats 8000000 in
theorem exists_short_path_avoiding (D : Digraph V) (Z : Finset V)
    (r r' t : ℕ) (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hBudget : Z.card+r' ≤ r) (x y : V) (hxZ : x∉Z) (hyZ : y∉Z)
    (hx : t+Z.card ≤ outDegree D x) (hy : t ≤ inDegree D y) :
    ∃ l,Route D x y l ∧ (x :: l).Nodup ∧ l.length ≤ Fintype.card V/r'+3 ∧
      ∀ z∈x :: l,z∉Z := by
  have hDiv := Nat.lt_mul_div_succ (Fintype.card V) hr'
  obtain ⟨l,hRoute,hLen,hAvoid⟩ := exists_route_of_robust_growth D Z r r' t
    (Fintype.card V/r'+1) hRobust hr' hBudget (by nlinarith only [hDiv])
    x y hxZ hyZ hx hy
  obtain ⟨s,hs,hSimple,hLength,hSub⟩ := erase_loops D x y l hRoute
  exact ⟨s,hs,hSimple,by omega,fun z hz => hAvoid z (hSub z hz)⟩

end OverfullWork.DirectedRobustShortPaths

end

-- From OverfullWork.DirectedDisjointShortPaths
section

namespace OverfullWork.DirectedRobustShortPaths
open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical
variable {V : Type*} [Fintype V] {ι : Type*}

theorem exists_disjoint_short_paths (D : Digraph V) {r r' t L : ℕ}
    (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hL : Fintype.card V/r'+4 ≤ L)
    (M : Finset V) (x y : ι → V) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j)
    (hMarks : ∀ i, x i ∈ M ∧ y i ∈ M)
    (hIn : ∀ v, t ≤ inDegree D v) :
    ∀ (I : Finset ι) (Z : Finset V),
      (∀ i ∈ I, x i ∉ Z ∧ y i ∉ Z) →
      Z.card+M.card+I.card*L+r' ≤ r →
      (∀ v, t+Z.card+M.card+I.card*L ≤ outDegree D v) →
      ∃ f : ι → List V,
        (∀ i ∈ I, Route D (x i) (y i) (f i) ∧ (x i :: f i).Nodup ∧
          (x i :: f i).length ≤ L ∧
          ∀ v ∈ x i :: f i, v ∉ Z ∧ (v ∈ M → v = x i ∨ v = y i)) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → List.Disjoint (x i :: f i) (x j :: f j)) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro Z _ _ _
    exact ⟨fun _ => [], by simp, by simp⟩
  | @insert i I hi ih =>
    intro Z hEnds hBudget hOut
    let F := Z ∪ ((M.erase (x i)).erase (y i))
    have hF : F.card ≤ Z.card+M.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_erase_le.trans card_erase_le) _)
    have hxF : x i ∉ F := by simp [F, (hEnds i (mem_insert_self _ _)).1]
    have hyF : y i ∉ F := by simp [F, (hEnds i (mem_insert_self _ _)).2]
    obtain ⟨l, hRoute, hSimple, hLength, hAvoid⟩ := exists_short_path_avoiding D F r r' t
      hRobust hr' (by have := Nat.zero_le ((insert i I).card*L); omega) (x i) (y i)
      hxF hyF (by have := hOut (x i); omega) (hIn (y i))
    have hPathLen : (x i :: l).length ≤ L := by simp only [List.length_cons]; omega
    have hPath : ∀ v ∈ x i :: l, v ∉ Z ∧ (v ∈ M → v = x i ∨ v = y i) := by
      intro v hv
      have hn := hAvoid v hv
      refine ⟨fun hz => hn (mem_union_left _ hz), fun hm => ?_⟩
      by_contra hEq
      push Not at hEq
      exact hn (mem_union_right _ (mem_erase.mpr ⟨hEq.2, mem_erase.mpr ⟨hEq.1, hm⟩⟩))
    let Z' := Z ∪ (x i :: l).toFinset
    have hZ' : Z'.card ≤ Z.card+L :=
      (card_union_le _ _).trans (Nat.add_le_add_left ((List.toFinset_card_le _).trans hPathLen) _)
    have hPaid : Z'.card+M.card+I.card*L ≤ Z.card+M.card+(insert i I).card*L := by
      rw [card_insert_of_notMem hi, Nat.succ_mul]
      omega
    have hEnds' : ∀ j ∈ I, x j ∉ Z' ∧ y j ∉ Z' := by
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      obtain ⟨hjx, hjy⟩ := hEnds j (mem_insert_of_mem hj)
      constructor
      · intro hh
        rcases mem_union.mp hh with hz|hl
        · exact hjx hz
        · rcases (hPath _ (List.mem_toFinset.mp hl)).2 (hMarks j).1 with he|he
          · exact hji (hx he)
          · exact hxy j i he
      · intro hh
        rcases mem_union.mp hh with hz|hl
        · exact hjy hz
        · rcases (hPath _ (List.mem_toFinset.mp hl)).2 (hMarks j).2 with he|he
          · exact hxy i j he.symm
          · exact hji (hy he)
    obtain ⟨f, hf, hDisjoint⟩ := ih Z' hEnds' (by omega)
      (fun v => by have hd := hOut v; omega)
    refine ⟨Function.update f i l, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using And.intro hRoute (And.intro hSimple (And.intro hPathLen hPath))
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        obtain ⟨hR, hN, hLen, hA⟩ := hf j hj
        rw [Function.update_of_ne hji]
        exact ⟨hR, hN, hLen, fun v hv =>
          ⟨fun hz => (hA v hv).1 (mem_union_left _ hz), (hA v hv).2⟩⟩
    · have hCross : ∀ j ∈ I, List.Disjoint (x i :: l) (x j :: f j) := by
        intro j hj v hv₁ hv₂
        exact ((hf j hj).2.2.2 v hv₂).1 (mem_union_right _ (List.mem_toFinset.mpr hv₁))
      intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl|hjI
      · have hk' := mem_of_mem_insert_of_ne hk (Ne.symm hjk)
        simpa [Function.update_of_ne (Ne.symm hjk)] using hCross k hk'
      · rcases mem_insert.mp hk with rfl|hkI
        · simpa [Function.update_of_ne hjk] using (hCross j hjI).symm
        · have hji : j ≠ i := fun h => hi (h ▸ hjI)
          have hki : k ≠ i := fun h => hi (h ▸ hkI)
          simpa only [Function.update_of_ne hji, Function.update_of_ne hki]
            using hDisjoint j hjI k hkI hjk

end OverfullWork.DirectedRobustShortPaths

end

-- From OverfullWork.DirectedAbsorbingLadder
section

namespace OverfullWork.DirectedAbsorbingLadder
open Finset DirectedRobustExpansion DirectedAlternatingPaths DirectedRobustShortPaths
open DirectedListRoutes
open scoped Classical
variable {V : Type*}

def left {q : ℕ} (i : Fin q) : Fin (4*q+2) := ⟨2*i.val+1, by have := i.isLt; omega⟩
def right {q : ℕ} (i : Fin q) : Fin (4*q+2) := ⟨4*q-2*i.val, by omega⟩

structure Ladder (D : Digraph V) (u v : V) (q : ℕ) where
  spine : Fin (4*q+2) ↪ V
  source : spine 0 = u
  target : spine (Fin.last (4*q+1)) = v
  arcs : ∀ i : Fin (4*q+1), (step D i).Adj (spine i.castSucc) (spine i.succ)
  tail : Fin q → List V
  routes : ∀ i, Route D (spine (left i)) (spine (right i)) (tail i)
  simple : ∀ i, (spine (left i) :: tail i).Nodup
  disjoint : ∀ i j, i ≠ j → List.Disjoint (spine (left i) :: tail i) (spine (left j) :: tail j)
  meets_spine : ∀ i w, w ∈ spine (left i) :: tail i → w ∈ Set.range spine →
    w = spine (left i) ∨ w = spine (right i)

noncomputable def Ladder.vertices {D : Digraph V} {u v : V} {q : ℕ}
    (A : Ladder D u v q) : Finset V :=
  (univ.image A.spine) ∪ univ.biUnion (fun i => (A.spine (left i) :: A.tail i).toFinset)

private theorem Ladder.card_vertices_le {D : Digraph V} {u v : V} {q L : ℕ}
    (A : Ladder D u v q) (hLen : ∀ i, (A.spine (left i) :: A.tail i).length ≤ L) :
    A.vertices.card ≤ (4*q+2)+q*L := by
  have hSpine : (univ.image A.spine).card ≤ 4*q+2 := card_image_le.trans (by simp)
  have hTails : (univ.biUnion (fun i => (A.spine (left i) :: A.tail i).toFinset)).card ≤ q*L := by
    apply card_biUnion_le.trans
    simpa using (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin q))) =>
      (List.toFinset_card_le _).trans (hLen i)) :
      (∑ i : Fin q, (A.spine (left i) :: A.tail i).toFinset.card) ≤ ∑ _i : Fin q, L)
  exact (card_union_le _ _).trans (Nat.add_le_add hSpine hTails)

private theorem left_injective (q : ℕ) : Function.Injective (@left q) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  change 2*i.val+1 = 2*j.val+1 at h
  omega

private theorem right_injective (q : ℕ) : Function.Injective (@right q) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  change 4*q-2*i.val = 4*q-2*j.val at h
  omega

private theorem left_ne_right {q : ℕ} (i j : Fin q) : left i ≠ right j := by
  intro h
  have hj := j.isLt
  have h := congrArg Fin.val h
  change 2*i.val+1 = 4*q-2*j.val at h
  omega

theorem exists_ladder_avoiding [Fintype V] (D : Digraph V) {r s t r' L : ℕ}
    (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t)
    (hRevBudget : s*Fintype.card V ≤ r*(r-s))
    (hIn : ∀ v, 2*t+s ≤ inDegree D v) (hOut : ∀ v, 2*t+s ≤ outDegree D v)
    (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hL : Fintype.card V/r'+4 ≤ L)
    (Z : Finset V) (u v : V) (hu : u ∉ Z) (hv : v ∉ Z) (huv : u ≠ v)
    (hSpineBudget : Z.card+Fintype.card V/s+8 ≤ s)
    (hRouteBudget : Z.card+(Fintype.card V/s+8)+(Fintype.card V/s+8)/4*L+r' ≤ r)
    (hOutBudget : ∀ w, t+Z.card+(Fintype.card V/s+8)+(Fintype.card V/s+8)/4*L ≤ outDegree D w) :
    ∃ q, 4*q+2 ≤ Fintype.card V/s+8 ∧
      ∃ A : Ladder D u v q, A.vertices.card ≤ (4*q+2)+q*L ∧ Disjoint A.vertices Z := by
  obtain ⟨k, hk, hSize, f, hInject, hStart, hEnd, hArc, hAvoid⟩ :=
    exists_alternating_path_of_out_robust D hs hsr hrt hRevBudget hIn hOut hRobust
      Z u v hu hv huv hSpineBudget
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
  let M := univ.image f
  have hM : M.card ≤ 4*q+2 := card_image_le.trans (by simp)
  have hq : q ≤ (Fintype.card V/s+8)/4 := by omega
  have hMul := Nat.mul_le_mul_right L hq
  let x : Fin q → V := fun i => f (left i)
  let y : Fin q → V := fun i => f (right i)
  have hMarks : ∀ i, x i ∈ M ∧ y i ∈ M := fun i =>
    ⟨mem_image_of_mem _ (mem_univ (left i)), mem_image_of_mem _ (mem_univ (right i))⟩
  obtain ⟨paths, hPaths, hDisj⟩ := exists_disjoint_short_paths D hRobust hr' hL M x y
    (hInject.comp (left_injective q)) (hInject.comp (right_injective q))
    (fun i j h => left_ne_right i j (hInject h)) hMarks
    (fun w => by have := hIn w; omega) univ Z (fun i _ => ⟨hAvoid _, hAvoid _⟩)
    (by rw [card_univ, Fintype.card_fin]; omega)
    (fun w => by rw [card_univ, Fintype.card_fin]; have := hOutBudget w; omega)
  let A : Ladder D u v q := {
    spine := ⟨f, hInject⟩
    source := hStart
    target := hEnd
    arcs := hArc
    tail := paths
    routes := fun i => (hPaths i (mem_univ _)).1
    simple := fun i => (hPaths i (mem_univ _)).2.1
    disjoint := fun i j => hDisj i (mem_univ _) j (mem_univ _)
    meets_spine := fun i w hw hm => (hPaths i (mem_univ _)).2.2.2 w hw |>.2
      (by simpa [M, Function.Embedding.coeFn_mk] using hm) }
  refine ⟨q, hSize, A, A.card_vertices_le (fun i => (hPaths i (mem_univ _)).2.2.1), ?_⟩
  apply Finset.disjoint_left.mpr
  intro w hw hwZ
  rcases mem_union.mp hw with hSp|hTail
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hSp
    exact hAvoid i hwZ
  · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hTail
    exact ((hPaths i (mem_univ _)).2.2.2 w (List.mem_toFinset.mp hi)).1 hwZ

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedLadderRungs
section

namespace OverfullWork.DirectedAbsorbingLadder
open DirectedRobustExpansion DirectedAlternatingPaths DirectedListRoutes
variable {V : Type*} {D : Digraph V} {u v : V} {q : ℕ}

def evenLeft (i : Fin (q+1)) : Fin (4*q+2) := ⟨2*i.val, by have := i.isLt; omega⟩
def evenRight (i : Fin (q+1)) : Fin (4*q+2) := ⟨4*q+1-2*i.val, by omega⟩

private theorem Ladder.forward (A : Ladder D u v q) {a b : Fin (4*q+2)}
    (h : a.val+1 = b.val) (he : a.val % 2 = 0) : D.Adj (A.spine a) (A.spine b) := by
  let i : Fin (4*q+1) := ⟨a.val, by have := b.isLt; omega⟩
  have hi : i.castSucc = a := rfl
  have hj : i.succ = b := Fin.ext h
  have hArc := A.arcs i
  simpa only [step, show i.val % 2 = 0 from he, if_true, hi, hj] using hArc

private theorem Ladder.backward (A : Ladder D u v q) {a b : Fin (4*q+2)}
    (h : a.val+1 = b.val) (ho : a.val % 2 ≠ 0) : D.Adj (A.spine b) (A.spine a) := by
  let i : Fin (4*q+1) := ⟨a.val, by have := b.isLt; omega⟩
  have hi : i.castSucc = a := rfl
  have hj : i.succ = b := Fin.ext h
  have hArc := A.arcs i
  rw [step, if_neg (show i.val % 2 ≠ 0 from ho), hi, hj] at hArc
  exact hArc

private theorem Ladder.extend_crossing (A : Ladder D u v q) (i : Fin q)
    (p b : Fin (4*q+2)) (hpb : p ≠ b)
    (hpL : p ≠ left i) (hpR : p ≠ right i) (hbL : b ≠ left i) (hbR : b ≠ right i)
    (h₁ : D.Adj (A.spine p) (A.spine (left i)))
    (h₂ : D.Adj (A.spine (right i)) (A.spine b)) :
    Route D (A.spine p) (A.spine b) ((A.spine (left i) :: A.tail i) ++ [A.spine b]) ∧
      ((A.spine p :: A.spine (left i) :: A.tail i) ++ [A.spine b]).Nodup := by
  have hRoute : Route D (A.spine p) (A.spine (right i)) (A.spine (left i) :: A.tail i) :=
    ⟨.cons_cons h₁ (A.routes i).1, by simpa only [List.getLast?_cons_cons] using (A.routes i).2⟩
  refine ⟨snoc_route D hRoute h₂, ?_⟩
  have hFresh : ∀ a : Fin (4*q+2), a ≠ left i → a ≠ right i →
      A.spine a ∉ A.spine (left i) :: A.tail i := by
    intro a haL haR ha
    rcases A.meets_spine i _ ha ⟨a, rfl⟩ with h|h
    · exact haL (A.spine.injective h)
    · exact haR (A.spine.injective h)
  exact List.nodup_append.mpr
    ⟨List.nodup_cons.mpr ⟨hFresh p hpL hpR, A.simple i⟩, by simp,
      fun a ha w hw haw => by
        obtain rfl := List.mem_singleton.mp hw
        subst a
        rcases List.mem_cons.mp ha with he|he
        · exact hpb (A.spine.injective he.symm)
        · exact hFresh b hbL hbR he⟩

theorem Ladder.ordinary_rung (A : Ladder D u v q) (i : Fin q) :
    Route D (A.spine (evenLeft i.castSucc)) (A.spine (evenRight i.castSucc))
      ((A.spine (left i) :: A.tail i) ++ [A.spine (evenRight i.castSucc)]) ∧
    ((A.spine (evenLeft i.castSucc) :: A.spine (left i) :: A.tail i) ++
      [A.spine (evenRight i.castSucc)]).Nodup := by
  have hi := i.isLt
  apply A.extend_crossing i
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenLeft, evenRight, Fin.val_castSucc] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenLeft, left, Fin.val_castSucc] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenLeft, right, Fin.val_castSucc] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenRight, left, Fin.val_castSucc] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenRight, right, Fin.val_castSucc] at hv
    omega
  · exact A.forward (by rfl) (by simp [evenLeft])
  · apply A.forward <;> simp only [right, evenRight, Fin.val_castSucc] <;> omega

theorem Ladder.alternative_rung (A : Ladder D u v q) (i : Fin q) :
    Route D (A.spine (evenLeft i.succ)) (A.spine (evenRight i.succ))
      ((A.spine (left i) :: A.tail i) ++ [A.spine (evenRight i.succ)]) ∧
    ((A.spine (evenLeft i.succ) :: A.spine (left i) :: A.tail i) ++
      [A.spine (evenRight i.succ)]).Nodup := by
  have hi := i.isLt
  apply A.extend_crossing i
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenLeft, evenRight, Fin.val_succ] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenLeft, left, Fin.val_succ] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenLeft, right, Fin.val_succ] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenRight, left, Fin.val_succ] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [evenRight, right, Fin.val_succ] at hv
    omega
  · apply A.backward <;> simp only [evenLeft, left, Fin.val_succ] <;> omega
  · apply A.backward <;> simp only [right, evenRight, Fin.val_succ] <;> omega

theorem Ladder.central_rung (A : Ladder D u v q) :
    D.Adj (A.spine (evenLeft (Fin.last q))) (A.spine (evenRight (Fin.last q))) := by
  apply A.forward <;> simp only [evenLeft, evenRight, Fin.val_last] <;> omega

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedRouteJoining
section

namespace OverfullWork.DirectedListRoutes
variable {V : Type*}

theorem join_chain (D : Digraph V) {x y : V} {l s : List V}
    (h : Route D x y l) (hs : (y :: s).IsChain D.Adj) :
    (x :: (l++s)).IsChain D.Adj := by
  change ((x :: l)++s).IsChain D.Adj
  apply h.1.append hs.tail
  intro u hu v hv
  have he : y=u := by simpa only [h.2,Option.mem_some_iff] using hu
  subst u
  exact hs.rel_head? hv

theorem join_last {x y : V} {l s : List V}
    (h : (x :: l).getLast?=some y) :
    (x :: (l++s)).getLast?=(y :: s).getLast? := by
  cases s with
  | nil => simpa using h
  | cons v vs =>
    change ((x :: l)++(v :: vs)).getLast?=(y :: v :: vs).getLast?
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),List.getLast?_cons_cons]

end OverfullWork.DirectedListRoutes

end

-- From OverfullWork.DirectedRungCycle
section

namespace OverfullWork.DirectedRungCycle

open DirectedListRoutes
variable {V I : Type*}

def block (a b : I → V) (link body : I → List V) (i : I) : List V :=
  [a i] ++ body i ++ (b i :: link i)

def word (a b : I → V) (link body : I → List V) (order : List I) : List V :=
  order.flatMap (block a b link body)

private theorem chain_word (D : Digraph V) (a b : I → V) (link body : I → List V)
    (hRung : ∀ i, Route D (a i) (b i) (body i ++ [b i]))
    (z : I) (order : List I)
    (hOrder : (order ++ [z]).IsChain (fun i j => Route D (b i) (a j) (link i ++ [a j]))) :
    (word a b link body order ++ [a z]).IsChain D.Adj := by
  induction order with
  | nil => exact .singleton _
  | cons i rest ih =>
    have hRest := ih hOrder.tail
    have hConnection : (b i :: (link i ++ (word a b link body rest ++ [a z]))).IsChain D.Adj := by
      cases rest with
      | nil => simpa [word] using hOrder.rel.1
      | cons j rest =>
        have hLink : Route D (b i) (a j) (link i ++ [a j]) := hOrder.rel
        let T := body j ++ (b j :: link j) ++ word a b link body rest ++ [a z]
        have hTail : (a j :: T).IsChain D.Adj := by
          simpa only [word, block, List.flatMap_cons, List.singleton_append, List.cons_append,
            List.append_assoc, List.nil_append, T] using hRest
        simpa only [T, word, block, List.flatMap_cons, List.singleton_append, List.cons_append,
          List.append_assoc] using join_chain D hLink hTail
    have hR := hRung i
    have hGlue := join_chain D hR hConnection
    simpa only [word, block, List.flatMap_cons, List.singleton_append, List.cons_append,
      List.append_assoc, List.nil_append] using hGlue

theorem closed_word (D : Digraph V) (a b : I → V) (link body : I → List V)
    (first : I) (rest : List I)
    (hRung : ∀ i, Route D (a i) (b i) (body i ++ [b i]))
    (hOrder : ((first :: rest) ++ [first]).IsChain
      (fun i j => Route D (b i) (a j) (link i ++ [a j]))) :
    (word a b link body (first :: rest)).head? = some (a first) ∧
      (word a b link body (first :: rest) ++ [a first]).IsChain D.Adj := by
  exact ⟨by simp [word, block], chain_word D a b link body hRung first _ hOrder⟩

private theorem perm_collect (a b : I → V) (link body : I → List V) (order : List I) :
    (word a b link body order).Perm
      ((word a b link (fun _ => []) order) ++ order.flatMap body) := by
  unfold word
  have hBlock : ∀ i, (block a b link body i).Perm
      (block a b link (fun _ => []) i ++ body i) := by
    intro i
    simpa [block, List.append_assoc] using
      (List.perm_append_comm (l₁ := body i) (l₂ := b i :: link i)).cons (a i)
  exact (List.Perm.flatMap_left _ (fun i _ => hBlock i)).trans (List.flatMap_append_perm _ _ _).symm

private theorem flatMap_at [DecidableEq I] (k : I) (fresh : List V) (order : List I)
    (hSimple : order.Nodup) :
    order.flatMap (fun i => if i = k then fresh else []) =
      if k ∈ order then fresh else [] := by
  induction order with
  | nil => simp
  | cons i rest ih =>
    rw [List.flatMap_cons, ih hSimple.of_cons]
    by_cases hi : i = k
    · subst i
      have hOut := (List.nodup_cons.mp hSimple).1
      simp [hOut]
    · simp [hi, Ne.symm hi]

theorem perm_word_replace [DecidableEq I] (a b : I → V) (link body : I → List V)
    (order : List I) (hOrder : order.Nodup)
    (e : Equiv.Perm I) (hPreserves : ∀ i, i ∈ order ↔ e i ∈ order)
    (k : I) (hk : k ∈ order) (fresh : List V) :
    (word a b link (fun i => body (e i) ++ if i = k then fresh else []) order).Perm
      (word a b link body order ++ fresh) := by
  have hMap : (order.map e).Perm order := by
    apply (List.perm_ext_iff_of_nodup (hOrder.map e.injective) hOrder).mpr
    intro j
    rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hPreserves i).mp hi
    · intro hj
      exact ⟨e.symm j, (hPreserves _).mpr (by simpa using hj), e.apply_symm_apply j⟩
  have hBody : (order.flatMap (fun i => body (e i))).Perm (order.flatMap body) := by
    simpa only [List.flatMap_map, Function.comp_apply] using hMap.flatMap_right body
  have hInsert := List.flatMap_append_perm order (fun i => body (e i))
    (fun i => if i = k then fresh else [])
  rw [flatMap_at k fresh order hOrder, if_pos hk] at hInsert
  have h := (perm_collect a b link _ order).trans
    ((hInsert.symm.trans (hBody.append_right fresh)).append_left _)
  rw [← List.append_assoc] at h
  exact h.trans ((perm_collect a b link body order).symm.append_right fresh)

end OverfullWork.DirectedRungCycle

end

-- From OverfullWork.DirectedLadderAbsorption
section

namespace OverfullWork.DirectedAbsorbingLadder

open DirectedListRoutes DirectedRungCycle
open scoped Classical
variable {V I : Type*} {D : Digraph V} {u v : V} {q : ℕ}

def Ladder.middle (A : Ladder D u v q) : Fin (q+1) → List V :=
  Fin.snoc (fun i => A.spine (left i) :: A.tail i) []

theorem Ladder.ordinary_middle_route (A : Ladder D u v q) (i : Fin (q+1)) :
    Route D (A.spine (evenLeft i)) (A.spine (evenRight i))
      (A.middle i ++ [A.spine (evenRight i)]) := by
  induction i using Fin.lastCases with
  | last =>
    have h := snoc_route D (nil_route D (A.spine (evenLeft (Fin.last q)))) A.central_rung
    simpa [Ladder.middle] using h
  | cast i => simpa [Ladder.middle] using (A.ordinary_rung i).1

private theorem rotate_castSucc (i : Fin q) : finRotate (q+1) i.castSucc = i.succ := by
  exact finRotate_of_lt i.isLt

private theorem Ladder.rotated_middle_route (A : Ladder D u v q) (fresh : List V)
    (hFresh : Route D u v (fresh ++ [v])) (i : Fin (q+1)) :
    Route D (A.spine (evenLeft i)) (A.spine (evenRight i))
      ((A.middle ((finRotate (q+1)).symm i) ++ (if i = 0 then fresh else [])) ++
        [A.spine (evenRight i)]) := by
  induction i using Fin.cases with
  | zero =>
    have hLeft : evenLeft (0 : Fin (q+1)) = 0 := Fin.ext (by simp [evenLeft])
    have hRight : evenRight (0 : Fin (q+1)) = Fin.last (4*q+1) :=
      Fin.ext (by simp [evenRight])
    have hRotate : (finRotate (q+1)).symm 0 = Fin.last q :=
      (finRotate _).symm_apply_eq.mpr finRotate_last.symm
    simpa [hRotate, hLeft, hRight, A.source, A.target, Ladder.middle] using hFresh
  | succ i =>
    have hRotate : (finRotate (q+1)).symm i.succ = i.castSucc :=
      (finRotate _).symm_apply_eq.mpr (rotate_castSucc i).symm
    simpa [hRotate, Ladder.middle, Fin.succ_ne_zero] using (A.alternative_rung i).1

theorem Ladder.absorb_into_rung_cycle (A : Ladder D u v q) (index : Fin (q+1) ↪ I)
    (a b : I → V) (link body : I → List V) (first : I) (rest : List I)
    (hDistinct : (first :: rest).Nodup) (hAll : ∀ i : I, i ∈ first :: rest)
    (hOrder : ((first :: rest) ++ [first]).IsChain
      (fun i j => Route D (b i) (a j) (link i ++ [a j])))
    (hOldRoutes : ∀ i, Route D (a i) (b i) (body i ++ [b i]))
    (hOldSimple : (word a b link body (first :: rest)).Nodup)
    (hA : ∀ i, a (index i) = A.spine (evenLeft i))
    (hB : ∀ i, b (index i) = A.spine (evenRight i))
    (hBody : ∀ i, body (index i) = A.middle i)
    (fresh : List V) (hFresh : Route D u v (fresh ++ [v])) (hFreshSimple : fresh.Nodup)
    (hDisjoint : List.Disjoint (word a b link body (first :: rest)) fresh) :
    ∃ newBody : I → List V,
      (∀ i, Route D (a i) (b i) (newBody i ++ [b i])) ∧
      (∀ j, j ∉ Set.range index → newBody j = body j) ∧
      newBody (index 0) = fresh ∧
      (word a b link newBody (first :: rest)).Perm (word a b link body (first :: rest) ++ fresh) ∧
      (word a b link newBody (first :: rest)).Nodup ∧
      (word a b link newBody (first :: rest)).head? = some (a first) ∧
      (word a b link newBody (first :: rest) ++ [a first]).IsChain D.Adj := by
  classical
  let f := Equiv.ofInjective index index.injective
  let e := Equiv.Perm.extendDomain (finRotate (q+1)).symm f
  have hApply : ∀ i, e (index i) = index ((finRotate (q+1)).symm i) := by
    intro i
    exact Equiv.Perm.extendDomain_apply_image _ f i
  let newBody := fun j => body (e j) ++ (if j = index 0 then fresh else [])
  have hSame : ∀ j, j ∉ Set.range index → newBody j = body j := by
    intro j hj
    have he : e j = j := Equiv.Perm.extendDomain_apply_not_subtype _ _ hj
    have hn : j ≠ index 0 := fun h => hj ⟨0, h.symm⟩
    simp [newBody, he, hn]
  have hLocal : ∀ i, newBody (index i) =
      A.middle ((finRotate (q+1)).symm i) ++ (if i = 0 then fresh else []) := by
    intro i
    simp only [newBody, hApply, hBody, index.injective.eq_iff]
  have hAtZero : newBody (index 0) = fresh := by
    have hRotate : (finRotate (q+1)).symm 0 = Fin.last q :=
      (finRotate _).symm_apply_eq.mpr finRotate_last.symm
    simp [hLocal, hRotate, Ladder.middle]
  have hNewRoutes : ∀ j, Route D (a j) (b j) (newBody j ++ [b j]) := by
    intro j
    by_cases hj : j ∈ Set.range index
    · obtain ⟨i, rfl⟩ := hj
      rw [hA, hB, hLocal]
      exact A.rotated_middle_route fresh hFresh i
    · simpa only [hSame j hj] using hOldRoutes j
  have hPerm := perm_word_replace a b link body (first :: rest) hDistinct e
    (fun j => iff_of_true (hAll j) (hAll (e j))) (index 0) (hAll _) fresh
  have hNodup := hPerm.nodup_iff.mpr (List.nodup_append.mpr
    ⟨hOldSimple, hFreshSimple, fun x hx y hy he => hDisjoint hx (he ▸ hy)⟩)
  exact ⟨newBody, hNewRoutes, hSame, hAtZero, hPerm, hNodup,
    closed_word D a b link newBody first rest hNewRoutes hOrder⟩

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedPathCoverAbsorption
section

namespace OverfullWork.DirectedAbsorbingLadder

open Finset DirectedListRoutes DirectedRungCycle
open scoped Classical
variable {V I J : Type*}

structure PathRequest (D : Digraph V) where
  source : V
  target : V
  tail : List V
  route : Route D source target tail
  simple : (source :: tail).Nodup

def PathRequest.vertices {D : Digraph V} (P : PathRequest D) : List V :=
  P.source :: P.tail

noncomputable def covering [Fintype J] (D : Digraph V) (s t : J → V) (x y : V) : Finset J :=
  univ.filter fun j => D.Adj (s j) x ∧ D.Adj y (t j)

private theorem PathRequest.extended_route {D : Digraph V} (P : PathRequest D) {a b : V}
    (ha : D.Adj a P.source) (hb : D.Adj P.target b) :
    Route D a b (P.vertices ++ [b]) := by
  have h : Route D a P.target P.vertices :=
    ⟨.cons_cons ha P.route.1, by simpa only [PathRequest.vertices, List.getLast?_cons_cons]
      using P.route.2⟩
  exact snoc_route D h hb

theorem absorb_path_cover [Fintype J] (D : Digraph V) (d : ℕ)
    (s t : J → V) (q : J → ℕ) (ladder : ∀ j, Ladder D (s j) (t j) (q j))
    (index : ∀ j, Fin (q j+1) ↪ I)
    (hIndices : ∀ j k, j ≠ k → Disjoint (Set.range (index j)) (Set.range (index k)))
    (a b : I → V) (link : I → List V) (first : I) (rest : List I)
    (hDistinct : (first :: rest).Nodup) (hAll : ∀ i : I, i ∈ first :: rest)
    (hOrder : ((first :: rest) ++ [first]).IsChain
      (fun i j => Route D (b i) (a j) (link i ++ [a j])))
    (hA : ∀ j i, a (index j i) = (ladder j).spine (evenLeft i))
    (hB : ∀ j i, b (index j i) = (ladder j).spine (evenRight i))
    (hCover : ∀ x y, d ≤ (covering D s t x y).card)
    (body : I → List V) (hBody : ∀ j i, body (index j i) = (ladder j).middle i)
    (hRoutes : ∀ i, Route D (a i) (b i) (body i ++ [b i]))
    (hSimple : (word a b link body (first :: rest)).Nodup)
    (requests : List (PathRequest D)) (hSize : requests.length ≤ d)
    (hPair : requests.Pairwise (fun P Q => List.Disjoint P.vertices Q.vertices))
    (hOutside : ∀ P ∈ requests, List.Disjoint (word a b link body (first :: rest)) P.vertices) :
    ∃ newBody : I → List V,
      (word a b link newBody (first :: rest)).Perm
        (word a b link body (first :: rest) ++ requests.flatMap PathRequest.vertices) ∧
      (word a b link newBody (first :: rest)).Nodup ∧
      (word a b link newBody (first :: rest)).head? = some (a first) ∧
      (word a b link newBody (first :: rest) ++ [a first]).IsChain D.Adj := by
  classical
  let cycle := fun body => word a b link body (first :: rest)
  have main : ∀ (requests : List (PathRequest D)) (used : Finset J) (body : I → List V),
      used.card+requests.length ≤ d →
      (∀ j ∉ used, ∀ i, body (index j i) = (ladder j).middle i) →
      (∀ i, Route D (a i) (b i) (body i ++ [b i])) →
      (cycle body).Nodup →
      requests.Pairwise (fun P Q => List.Disjoint P.vertices Q.vertices) →
      (∀ P ∈ requests, List.Disjoint (cycle body) P.vertices) →
      ∃ newBody : I → List V, (cycle newBody).Perm
        (cycle body ++ requests.flatMap PathRequest.vertices) ∧
        (cycle newBody).Nodup ∧ ∀ i, Route D (a i) (b i) (newBody i ++ [b i]) := by
    intro requests
    induction requests with
    | nil =>
      intro used body _ _ hR hS _ _
      exact ⟨body, by simp, hS, hR⟩
    | cons P requests ih =>
      intro used body hBudget hOld hR hS hPairs hOut
      let C := covering D s t P.source P.target
      have hC : d ≤ C.card := hCover P.source P.target
      have hPos : 0 < (C \ used).card := by
        have h := card_le_card_sdiff_add_card (s := C) (t := used)
        simp only [List.length_cons] at hBudget
        omega
      obtain ⟨j, hj⟩ := card_pos.mp hPos
      obtain ⟨hjC, hjUsed⟩ := mem_sdiff.mp hj
      obtain ⟨hLeft, hRight⟩ := (mem_filter.mp hjC).2
      obtain ⟨body', hR', hSame, _, hPerm, hSimple', _, _⟩ :=
        (ladder j).absorb_into_rung_cycle (index j) a b link body first rest
          hDistinct hAll hOrder hR hS (hA j) (hB j) (hOld j hjUsed)
          P.vertices (P.extended_route hLeft hRight) P.simple (hOut P (by simp))
      have hRemain : ∀ k ∉ insert j used, ∀ i, body' (index k i) = (ladder k).middle i := by
        intro k hk i
        have hne : j ≠ k := fun h => hk (h ▸ mem_insert_self j used)
        have hRange : index k i ∉ Set.range (index j) := fun hc =>
          Set.disjoint_left.mp (hIndices j k hne) hc ⟨i, rfl⟩
        exact (hSame _ hRange).trans (hOld k (fun h => hk (mem_insert_of_mem h)) i)
      have hOut' : ∀ Q ∈ requests, List.Disjoint (cycle body') Q.vertices := by
        intro Q hQ x hx hqx
        change x ∈ word a b link body' (first :: rest) at hx
        rcases List.mem_append.mp (hPerm.mem_iff.mp hx) with hOldV|hPV
        · exact hOut Q (List.mem_cons_of_mem _ hQ) hOldV hqx
        · exact (List.pairwise_cons.mp hPairs).1 Q hQ hPV hqx
      obtain ⟨final, hFinal, hFinalSimple, hFinalRoutes⟩ :=
        ih (insert j used) body'
          (by rw [card_insert_of_notMem hjUsed]; simpa [List.length_cons, Nat.add_assoc,
            Nat.add_comm, Nat.add_left_comm] using hBudget)
          hRemain hR' hSimple' hPairs.of_cons hOut'
      refine ⟨final, hFinal.trans ?_, hFinalSimple, hFinalRoutes⟩
      simpa only [List.flatMap_cons, List.append_assoc] using
        hPerm.append_right (requests.flatMap PathRequest.vertices)
  obtain ⟨final, hFinal, hFinalSimple, hFinalRoutes⟩ :=
    main requests ∅ body (by simpa using hSize) (fun j _ => hBody j)
      hRoutes hSimple hPair hOutside
  exact ⟨final, hFinal, hFinalSimple, closed_word D a b link final first rest hFinalRoutes hOrder⟩

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedRungCycleEmbedding
section

namespace OverfullWork.DirectedRungCycle

open Finset DirectedRobustExpansion DirectedRobustShortPaths DirectedListRoutes
open scoped Classical
variable {V : Type*} [Fintype V]

theorem rotate_order {m : ℕ} {R : Fin (m+1) → Fin (m+1) → Prop}
    (h : ∀ i, R i (finRotate (m+1) i)) :
    (List.ofFn (id : Fin (m+1) → Fin (m+1)) ++ [0]).IsChain R := by
  have hWord : List.ofFn (Fin.snoc (id : Fin (m+1) → Fin (m+1)) 0) =
      List.ofFn (id : Fin (m+1) → Fin (m+1)) ++ [0] := by
    simpa [List.concat_eq_append] using List.ofFn_succ' (Fin.snoc (id : Fin (m+1) → Fin (m+1)) 0)
  rw [← hWord, List.isChain_ofFn]
  · intro i hi
    have hilt : i < m+1 := by omega
    let j : Fin (m+1) := ⟨i, hilt⟩
    have hfirst : (⟨i, by omega⟩ : Fin (m+2)) = j.castSucc := rfl
    rw [hfirst, Fin.snoc_castSucc]
    by_cases hl : j = Fin.last m
    · have hh : (⟨i+1, hi⟩ : Fin (m+2)) = Fin.last (m+1) := by
        apply Fin.ext
        have he := congrArg Fin.val hl
        simpa [j] using congrArg Nat.succ he
      rw [hh, Fin.snoc_last, hl]
      simpa only [finRotate_last, id_eq] using h (Fin.last m)
    · have hnext : (finRotate (m+1) j).val = i+1 :=
        coe_finRotate_of_ne_last hl
      have he : (⟨i+1, hi⟩ : Fin (m+2)) = (finRotate (m+1) j).castSucc := Fin.ext hnext.symm
      rw [he, Fin.snoc_castSucc]
      exact h j

theorem exists_embedded_rung_cycle (D : Digraph V) {m r r' t L : ℕ}
    (hRobust : IsRobustAt D r t) (hr' : 0 < r') (hL : Fintype.card V/r'+4 ≤ L)
    (a b : Fin (m+1) → V) (body : Fin (m+1) → List V) (M : Finset V)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (hSimple : ∀ i, (a i :: (body i ++ [b i])).Nodup)
    (hDisj : ∀ i j, i ≠ j → List.Disjoint (a i :: (body i ++ [b i])) (a j :: (body j ++ [b j])))
    (hMarks : ∀ i w, w ∈ a i :: (body i ++ [b i]) → w ∈ M)
    (hBudget : M.card+(m+1)*L+r' ≤ r)
    (hIn : ∀ v, t ≤ inDegree D v)
    (hOut : ∀ v, t+M.card+(m+1)*L ≤ outDegree D v) :
    ∃ link : Fin (m+1) → List V,
      ((List.ofFn (id : Fin (m+1) → Fin (m+1))) ++ [0]).IsChain
        (fun i j => Route D (b i) (a j) (link i ++ [a j])) ∧
      (word a b link body (List.ofFn id)).Nodup ∧
      (word a b link body (List.ofFn id)).length ≤ M.card+(m+1)*L := by
  classical
  let e := finRotate (m+1)
  obtain ⟨paths, hPaths, hLinks⟩ := exists_disjoint_short_paths D hRobust hr' hL M b
    (a ∘ e) hb (ha.comp e.injective) (fun i j => (hab (e j) i).symm)
    (fun i => ⟨hMarks i _ (by simp), hMarks (e i) _ (by simp [Function.comp_apply])⟩)
    hIn univ ∅ (by simp) (by simpa using hBudget) (by simpa using hOut)
  let link := fun i => (paths i).dropLast
  have hTail : ∀ i, link i ++ [a (e i)] = paths i := by
    intro i
    have hp := (hPaths i (mem_univ i)).1.2
    cases h : paths i with
    | nil =>
      have hEq : b i = a (e i) := by simpa [h, Function.comp_apply] using hp
      exact False.elim (hab _ _ hEq.symm)
    | cons v vs =>
      change (paths i).dropLast ++ [a (e i)] = v :: vs
      rw [h]
      apply List.dropLast_append_getLast?
      simpa [h, Function.comp_apply] using hp
  have hR : ∀ i, Route D (b i) (a (e i)) (link i ++ [a (e i)]) := by
    intro i
    rw [hTail]
    exact (hPaths i (mem_univ i)).1
  have hSub : ∀ i, List.Sublist (link i) (b i :: paths i) :=
    fun i => (List.dropLast_sublist _).trans (List.sublist_cons_self _ _)
  have hAvoid : ∀ i w, w ∈ link i → w ∉ M := by
    intro i w hw hwM
    have hC := (hPaths i (mem_univ i)).2.2.2 w ((hSub i).subset hw) |>.2 hwM
    have hN := (hPaths i (mem_univ i)).2.1
    change w = b i ∨ w = a (e i) at hC
    rcases hC with hEq|hEq
    · subst w
      exact (List.nodup_cons.mp hN).1 ((List.dropLast_sublist _).subset hw)
    · subst w
      rw [← hTail i] at hN
      change ((b i :: link i) ++ [a (e i)]).Nodup at hN
      exact (List.nodup_append.mp hN).2.2 _ (List.mem_cons_of_mem _ hw) _ (by simp) rfl
  have hLinkSimple : ∀ i, (link i).Nodup :=
    fun i => ((hPaths i (mem_univ i)).2.1).sublist (hSub i)
  have hLinkDisj : ∀ i j, i ≠ j → List.Disjoint (link i) (link j) := by
    intro i j hij w hi hj
    exact hLinks i (mem_univ _) j (mem_univ _) hij ((hSub i).subset hi) ((hSub j).subset hj)
  let order := List.ofFn (id : Fin (m+1) → Fin (m+1))
  have hOrder : order.Nodup := List.nodup_ofFn.mpr Function.injective_id
  let rung := fun i => a i :: (body i ++ [b i])
  have hWord : (word a b link body order).Perm (order.flatMap rung ++ order.flatMap link) := by
    have hBlock : block a b link body = fun i => rung i ++ link i := by
      funext i
      simp [block, rung, List.append_assoc]
    rw [word, hBlock]
    exact (List.flatMap_append_perm order rung link).symm
  have hRungSimple : (order.flatMap rung).Nodup :=
    List.nodup_flatMap.mpr ⟨fun i _ => hSimple i, hOrder.imp (fun h => hDisj _ _ h)⟩
  have hLinksSimple : (order.flatMap link).Nodup :=
    List.nodup_flatMap.mpr ⟨fun i _ => hLinkSimple i, hOrder.imp (fun h => hLinkDisj _ _ h)⟩
  have hWordSimple : (word a b link body order).Nodup := by
    apply hWord.nodup_iff.mpr
    refine List.nodup_append.mpr ⟨hRungSimple, hLinksSimple, ?_⟩
    intro w hw z hz he
    subst z
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hz
    exact hAvoid j w hj (hMarks i w hi)
  refine ⟨link, rotate_order hR, hWordSimple, ?_⟩
  let C := (univ : Finset (Fin (m+1))).biUnion (fun i => (link i).toFinset)
  have hCeil : C.card ≤ (m+1)*L := by
    apply card_biUnion_le.trans
    have hEach : ∀ i, (link i).toFinset.card ≤ L :=
      fun i => (List.toFinset_card_le _).trans ((hSub i).length_le.trans (hPaths i (mem_univ i)).2.2.1)
    simpa using (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (m+1)))) => hEach i) :
      (∑ i : Fin (m+1), (link i).toFinset.card) ≤ ∑ _i : Fin (m+1), L)
  have hSubset : (word a b link body order).toFinset ⊆ M ∪ C := by
    intro w hw
    rcases List.mem_append.mp (hWord.mem_iff.mp (List.mem_toFinset.mp hw)) with hw|hw
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
      exact mem_union_left _ (hMarks i w hi)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr hi⟩)
  have hCard := (card_le_card hSubset).trans
    ((card_union_le M C).trans (Nat.add_le_add_left hCeil _))
  simpa only [List.toFinset_card_of_nodup hWordSimple] using hCard

end OverfullWork.DirectedRungCycle

end

-- From OverfullWork.DirectedLadderPartition
section

namespace OverfullWork.DirectedAbsorbingLadder

open Finset DirectedListRoutes
open scoped Classical
variable {V : Type*} {D : Digraph V} {u v : V} {q : ℕ}

def Ladder.ordinaryVertices (A : Ladder D u v q) (i : Fin (q+1)) : List V :=
  A.spine (evenLeft i) :: (A.middle i ++ [A.spine (evenRight i)])

theorem Ladder.ordinaryVertices_nodup (A : Ladder D u v q) (i : Fin (q+1)) :
    (A.ordinaryVertices i).Nodup := by
  induction i using Fin.lastCases with
  | last =>
    simp [Ladder.ordinaryVertices, Ladder.middle]
    intro he
    have h := congrArg Fin.val he
    simp only [evenLeft, evenRight, Fin.val_last] at h
    omega
  | cast i => simpa [Ladder.ordinaryVertices, Ladder.middle] using (A.ordinary_rung i).2

private theorem Ladder.middle_disjoint (A : Ladder D u v q) (i j : Fin (q+1)) (h : i ≠ j) :
    List.Disjoint (A.middle i) (A.middle j) := by
  induction i using Fin.lastCases with
  | last => simp [Ladder.middle]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [Ladder.middle]
    | cast j =>
      have hij : i ≠ j := fun he => h (congrArg Fin.castSucc he)
      simpa [Ladder.middle] using A.disjoint i j hij

private theorem Ladder.even_not_middle (A : Ladder D u v q) (i j : Fin (q+1)) :
    A.spine (evenLeft i) ∉ A.middle j ∧ A.spine (evenRight i) ∉ A.middle j := by
  induction j using Fin.lastCases with
  | last => simp [Ladder.middle]
  | cast j =>
    simp only [Ladder.middle, Fin.snoc_castSucc]
    have hi := i.isLt
    have hj := j.isLt
    constructor <;> intro h
    · rcases A.meets_spine j _ h ⟨_, rfl⟩ with he|he
      · have hv := congrArg Fin.val (A.spine.injective he)
        simp only [evenLeft, left] at hv
        omega
      · have hv := congrArg Fin.val (A.spine.injective he)
        simp only [evenLeft, right] at hv
        omega
    · rcases A.meets_spine j _ h ⟨_, rfl⟩ with he|he
      · have hv := congrArg Fin.val (A.spine.injective he)
        simp only [evenRight, left] at hv
        omega
      · have hv := congrArg Fin.val (A.spine.injective he)
        simp only [evenRight, right] at hv
        omega

theorem Ladder.ordinaryVertices_disjoint (A : Ladder D u v q) (i j : Fin (q+1))
    (h : i ≠ j) : List.Disjoint (A.ordinaryVertices i) (A.ordinaryVertices j) := by
  intro w hi hj
  simp only [Ladder.ordinaryVertices, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi hj
  have hLeft : A.spine (evenLeft i) ≠ A.spine (evenLeft j) := by
    intro he
    apply h
    apply Fin.ext
    have hv := congrArg Fin.val (A.spine.injective he)
    simp only [evenLeft] at hv
    omega
  have hRight : A.spine (evenRight i) ≠ A.spine (evenRight j) := by
    intro he
    apply h
    apply Fin.ext
    have h₁ := i.isLt
    have h₂ := j.isLt
    have hv := congrArg Fin.val (A.spine.injective he)
    simp only [evenRight] at hv
    omega
  have hApart : ∀ a b, A.spine (evenLeft a) ≠ A.spine (evenRight b) := by
    intro a b he
    have hb := b.isLt
    have hv := congrArg Fin.val (A.spine.injective he)
    simp only [evenLeft, evenRight] at hv
    omega
  have hOut := A.even_not_middle i j
  have hOut' := A.even_not_middle j i
  have hMiddle := A.middle_disjoint i j h
  rcases hi with rfl|hi|rfl
  · exact hj.elim hLeft (fun hm => hm.elim hOut.1 (hApart i j))
  · rcases hj with rfl|hj|rfl
    · exact hOut'.1 hi
    · exact hMiddle hi hj
    · exact hOut'.2 hi
  · exact hj.elim (fun he => hApart j i he.symm) (fun hm => hm.elim hOut.2 hRight)

theorem Ladder.ordinaryVertices_mem (A : Ladder D u v q) (i : Fin (q+1)) {w : V}
    (hw : w ∈ A.ordinaryVertices i) : w ∈ A.vertices := by
  simp only [Ladder.ordinaryVertices, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|hw|rfl
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ (evenLeft i)))
  · induction i using Fin.lastCases with
    | last => simp [Ladder.middle] at hw
    | cast i =>
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _,
        List.mem_toFinset.mpr (by simpa [Ladder.middle] using hw)⟩)
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ (evenRight i)))

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedAbsorberAssembly
section

namespace OverfullWork.DirectedAbsorbingLadder

open Finset DirectedRungCycle DirectedRobustExpansion
open scoped Classical
variable {V J : Type*} [Fintype V]

structure AbsorbingCycle (D : Digraph V) (d : ℕ) where
  root : V
  vertices : List V
  head : vertices.head? = some root
  simple : vertices.Nodup
  closed : (vertices ++ [root]).IsChain D.Adj
  absorbs : ∀ requests : List (PathRequest D), requests.length ≤ d →
    requests.Pairwise (fun P Q => List.Disjoint P.vertices Q.vertices) →
    (∀ P ∈ requests, List.Disjoint vertices P.vertices) →
    ∃ result : List V, result.Perm (vertices ++ requests.flatMap PathRequest.vertices) ∧
      result.Nodup ∧ result.head? = some root ∧ (result ++ [root]).IsChain D.Adj

theorem exists_absorbing_cycle_of_ladders [Fintype J] [Nonempty J] (D : Digraph V)
    {d r r' t L : ℕ} (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hL : Fintype.card V/r'+4 ≤ L)
    (s z : J → V) (q : J → ℕ) (A : ∀ j, Ladder D (s j) (z j) (q j))
    (hDisjoint : ∀ j k, j ≠ k → Disjoint (A j).vertices (A k).vertices)
    (hCover : ∀ x y, d ≤ (covering D s z x y).card)
    (M : Finset V) (hM : ∀ j, (A j).vertices ⊆ M)
    (hBudget : M.card+(∑ j, (q j+1))*L+r' ≤ r)
    (hIn : ∀ v, t ≤ inDegree D v)
    (hOut : ∀ v, t+M.card+(∑ j, (q j+1))*L ≤ outDegree D v) :
    ∃ C : AbsorbingCycle D d, C.vertices.length ≤ M.card+(∑ j, (q j+1))*L := by
  classical
  let K := Σ j : J, Fin (q j+1)
  let _ : Nonempty K := ⟨⟨Classical.choice ‹Nonempty J›, 0⟩⟩
  have hCard : Fintype.card K = ∑ j, (q j+1) := by simp [K]
  let m := Fintype.card K-1
  have hm : Fintype.card K = m+1 := by
    have h := Fintype.card_pos (α := K)
    dsimp [m]
    omega
  let e := Fintype.equivFinOfCardEq hm
  let a : Fin (m+1) → V := fun i => (A (e.symm i).1).spine (evenLeft (e.symm i).2)
  let b : Fin (m+1) → V := fun i => (A (e.symm i).1).spine (evenRight (e.symm i).2)
  let body : Fin (m+1) → List V := fun i => (A (e.symm i).1).middle (e.symm i).2
  let piece : Fin (m+1) → List V := fun i => a i :: (body i ++ [b i])
  have hPiece : ∀ i, piece i = (A (e.symm i).1).ordinaryVertices (e.symm i).2 := fun _ => rfl
  have hRoutes : ∀ i, DirectedListRoutes.Route D (a i) (b i) (body i ++ [b i]) :=
    fun i => (A (e.symm i).1).ordinary_middle_route _
  have hSimple : ∀ i, (piece i).Nodup := by
    intro i
    rw [hPiece]
    exact (A _).ordinaryVertices_nodup _
  have hApart : ∀ k l : K, k ≠ l → List.Disjoint
      ((A k.1).ordinaryVertices k.2) ((A l.1).ordinaryVertices l.2) := by
    rintro ⟨j,i⟩ ⟨k,f⟩ h
    by_cases hjk : j = k
    · subst k
      exact (A j).ordinaryVertices_disjoint i f (fun hi => h (by cases hi; rfl))
    · intro v hv hv'
      exact Finset.disjoint_left.mp (hDisjoint j k hjk)
        ((A j).ordinaryVertices_mem i hv) ((A k).ordinaryVertices_mem f hv')
  have hDisj : ∀ i j, i ≠ j → List.Disjoint (piece i) (piece j) := by
    intro i j hij
    rw [hPiece, hPiece]
    exact hApart _ _ (fun h => hij (e.symm.injective h))
  have hMarks : ∀ i w, w ∈ piece i → w ∈ M := by
    intro i w hw
    rw [hPiece] at hw
    exact hM _ ((A _).ordinaryVertices_mem _ hw)
  have haMem : ∀ i, a i ∈ piece i := by intro i; simp [piece]
  have hbMem : ∀ i, b i ∈ piece i := by intro i; simp [piece]
  have ha : Function.Injective a := by
    intro i j h
    by_contra hn
    exact hDisj i j hn (haMem i) (h ▸ haMem j)
  have hb : Function.Injective b := by
    intro i j h
    by_contra hn
    exact hDisj i j hn (hbMem i) (h ▸ hbMem j)
  have hab : ∀ i j, a i ≠ b j := by
    intro i j he
    by_cases h : i = j
    · subst j
      exact (List.nodup_cons.mp (hSimple i)).1 (he ▸ (by simp : b i ∈ body i ++ [b i]))
    · exact hDisj i j h (haMem i) (he ▸ hbMem j)
  have hSize : m+1 = ∑ j, (q j+1) := hm.symm.trans hCard
  obtain ⟨link, hOrder, hWord, hLength⟩ :=
    exists_embedded_rung_cycle D hRobust hr' hL a b body M ha hb hab hSimple
      hDisj hMarks (by rwa [hSize]) hIn (fun v => by rw [hSize]; exact hOut v)
  let rest := List.ofFn (fun i : Fin m => i.succ)
  have hEq : List.ofFn (id : Fin (m+1) → Fin (m+1)) = 0 :: rest := List.ofFn_succ
  rw [hEq] at hOrder hWord hLength
  have hDistinct : (0 :: rest).Nodup := by rw [← hEq]; exact List.nodup_ofFn.mpr Function.injective_id
  have hAll : ∀ i, i ∈ 0 :: rest := by
    intro i
    rw [← hEq]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  let index : ∀ j, Fin (q j+1) ↪ Fin (m+1) := fun j =>
    ⟨fun i => e ⟨j,i⟩, fun _ _ he => by exact eq_of_heq (Sigma.mk.inj (e.injective he)).2⟩
  have hIndices : ∀ j k, j ≠ k → Disjoint (Set.range (index j)) (Set.range (index k)) := by
    intro j k h
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨l, he⟩
    exact h (congrArg Sigma.fst (e.injective he)).symm
  have hIndex : ∀ j i, e.symm (index j i) = (⟨j,i⟩ : K) := fun j i => e.symm_apply_apply ⟨j,i⟩
  have hA : ∀ j i, a (index j i) = (A j).spine (evenLeft i) := by intro j i; dsimp only [a]; rw [hIndex]
  have hB : ∀ j i, b (index j i) = (A j).spine (evenRight i) := by intro j i; dsimp only [b]; rw [hIndex]
  have hBody : ∀ j i, body (index j i) = (A j).middle i := by intro j i; dsimp only [body]; rw [hIndex]
  obtain ⟨hHead, hClose⟩ := closed_word D a b link body 0 rest hRoutes hOrder
  let C : AbsorbingCycle D d := {
    root := a 0
    vertices := word a b link body (0 :: rest)
    head := hHead
    simple := hWord
    closed := hClose
    absorbs := fun requests hReq hP hOutside => by
      obtain ⟨final, hPerm, hFinal⟩ :=
        absorb_path_cover D d s z q A index hIndices a b link 0 rest hDistinct hAll
          hOrder hA hB hCover body hBody hRoutes hWord requests hReq hP hOutside
      exact ⟨word a b link final (0 :: rest), hPerm, hFinal⟩ }
  exact ⟨C, by simpa only [C, ← hSize] using hLength⟩

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.SigningMoments
section

namespace OverfullWork.SigningMoments

open Finset

end OverfullWork.SigningMoments

end

-- From OverfullWork.ExponentialSigning
section

namespace OverfullWork.ExponentialSigning
open Finset Real SigningMoments

end OverfullWork.ExponentialSigning

end

-- From OverfullWork.DoubleDegreeCutBudget
section

namespace OverfullWork.DoubleDegreeCutBudget
open Real

end OverfullWork.DoubleDegreeCutBudget

end

-- From OverfullWork.BiasedExponentialSigning
section

namespace OverfullWork.BiasedExponentialSigning
open Finset Real SigningMoments
open scoped Classical

end OverfullWork.BiasedExponentialSigning

end

-- From OverfullWork.BiasedDegreeCutSelection
section

namespace OverfullWork.BiasedDegreeCutSelection
open Finset Real
open scoped Classical
universe u v

end OverfullWork.BiasedDegreeCutSelection

end

-- From OverfullWork.DirectedArcSelection
section

namespace OverfullWork.DirectedArcSelection
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 16000000 in
theorem incidences_outDegree (D : Digraph V) (v : V) :
    incidences D {v} univ=outDegree D v := by
  simp only [incidences,inNeighbours,card_filter,sum_singleton]
  simp only [outDegree,card_filter]

set_option maxHeartbeats 16000000 in
theorem incidence_partition (D H : Digraph V) (hLe : H ≤ D) (S T : Finset V) :
    incidences (D\H) S T+incidences H S T=incidences D S T := by
  letI : DecidableRel (D\H).Adj := fun u v => Classical.propDecidable _
  have hPoint : ∀ u v : V,
      (if (D\H).Adj u v then (1:ℝ) else 0)+(if H.Adj u v then 1 else 0)=
        if D.Adj u v then 1 else 0 := by
    intro u v
    by_cases hH : H.Adj u v
    · have hD := hLe hH
      simp [Digraph.sdiff_adj,hH,hD]
    · by_cases hD : D.Adj u v <;> simp [Digraph.sdiff_adj,hH,hD]
  have hReal : (incidences (D\H) S T:ℝ)+(incidences H S T:ℝ)=(incidences D S T:ℝ) := by
    simp only [incidences_eq_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    exact hPoint u v
  exact_mod_cast hReal

end OverfullWork.DirectedArcSelection

end

-- From OverfullWork.DirectedBiasedSplit
section

namespace OverfullWork.DirectedBiasedSplit
open Finset DirectedRobustExpansion DirectedArcSelection
open scoped Classical
universe u

end OverfullWork.DirectedBiasedSplit

end

-- From OverfullWork.DirectedFractionalTransport
section

namespace OverfullWork.DirectedFractionalTransport
open Finset DirectedRobustExpansion DirectedArcSelection
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

end OverfullWork.DirectedFractionalTransport

end

-- From OverfullWork.DirectedRobustSplit
section

namespace OverfullWork.DirectedRobustSplit
open Finset DirectedRobustExpansion DirectedArcSelection
open scoped Classical
universe u

end OverfullWork.DirectedRobustSplit

end

-- From OverfullWork.RealDirectedRobustExpansion
section

namespace OverfullWork.DirectedRobustExpansion
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 16000000 in
noncomputable def realNeighbourhood (D : Digraph V) (ν : ℝ) (S : Finset V) : Finset V :=
  univ.filter fun v => ν*(Fintype.card V:ℝ) ≤ (inNeighbours D S v:ℝ)

set_option maxHeartbeats 16000000 in
def IsRealRobust (D : Digraph V) (ν τ : ℝ) : Prop :=
  ∀ S : Finset V,τ*(Fintype.card V:ℝ) ≤ (S.card:ℝ) →
    (S.card:ℝ) ≤ (1-τ)*(Fintype.card V:ℝ) →
    (S.card:ℝ)+ν*(Fintype.card V:ℝ) ≤ ((realNeighbourhood D ν S).card:ℝ)

set_option maxHeartbeats 16000000 in
theorem realNeighbourhood_eq_integer (D : Digraph V) (ν : ℝ) (S : Finset V) :
    realNeighbourhood D ν S=neighbourhood D ⌈ν*(Fintype.card V:ℝ)⌉₊ S := by
  ext v
  simp only [realNeighbourhood,neighbourhood,mem_filter,mem_univ,true_and,Nat.ceil_le]

set_option maxHeartbeats 16000000 in
theorem integer_of_real (D : Digraph V) (ν τ : ℝ) (hν : 0 ≤ ν)
    (hRobust : IsRealRobust D ν τ) :
    IsRobustAt D ⌈ν*(Fintype.card V:ℝ)⌉₊ ⌈τ*(Fintype.card V:ℝ)⌉₊ := by
  intro S hlo hhi
  have hLo : τ*(Fintype.card V:ℝ) ≤ (S.card:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hlo)
  have hHi : (S.card:ℝ) ≤ (1-τ)*(Fintype.card V:ℝ) := by
    have hh : (S.card:ℝ)+(⌈τ*(Fintype.card V:ℝ)⌉₊:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast hhi
    have hτ := Nat.le_ceil (τ*(Fintype.card V:ℝ))
    nlinarith only [hh,hτ]
  have hGrow := hRobust S hLo hHi
  rw [realNeighbourhood_eq_integer] at hGrow
  have hCeil := Nat.ceil_le.mpr hGrow
  rw [add_comm, Nat.ceil_add_natCast (mul_nonneg hν (Nat.cast_nonneg _))] at hCeil
  omega

set_option maxHeartbeats 16000000 in
theorem real_of_integer_at_ceil_interval (D : Digraph V) (r : ℕ) (ν τ : ℝ)
    (hτ : 0 ≤ τ) (hRobust : IsRobustAt D r ⌈τ*(Fintype.card V:ℝ)⌉₊)
    (hν : ν*(Fintype.card V:ℝ) ≤ (r:ℝ)) : IsRealRobust D ν τ := by
  intro S hlo hhi
  have hLo : ⌈τ*(Fintype.card V:ℝ)⌉₊ ≤ S.card := Nat.ceil_le.mpr hlo
  have hCombined : τ*(Fintype.card V:ℝ)+(S.card:ℝ) ≤ (Fintype.card V:ℝ) := by nlinarith only [hhi]
  have hCeil := Nat.ceil_le.mpr hCombined
  rw [Nat.ceil_add_natCast (mul_nonneg hτ (Nat.cast_nonneg _))] at hCeil
  have hHi : S.card+⌈τ*(Fintype.card V:ℝ)⌉₊ ≤ Fintype.card V := by omega
  have hGrow := hRobust S hLo hHi
  have hSub : neighbourhood D r S ⊆ realNeighbourhood D ν S := by
    intro v hv
    have hCount : (r:ℝ) ≤ (inNeighbours D S v:ℝ) := by exact_mod_cast (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,hν.trans hCount⟩
  have hh : (S.card:ℝ)+(r:ℝ) ≤ ((realNeighbourhood D ν S).card:ℝ) := by
    exact_mod_cast hGrow.trans (card_le_card hSub)
  linarith only [hh,hν]

end OverfullWork.DirectedRobustExpansion

namespace OverfullWork.DirectedRobustSplit
open Finset DirectedRobustExpansion
open scoped Classical
universe u

end OverfullWork.DirectedRobustSplit

end

-- From OverfullWork.DirectedRobustCycleFactor
section

namespace OverfullWork.DirectedRobustExpansion
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem exists_cycle_factor (D : Digraph V) (r t : ℕ)
    (hRobust : IsRobustAt D r t) (hr : 0 < r)
    (hIn : ∀ v,t < inDegree D v) (hOut : ∀ v,t ≤ outDegree D v) :
    ∃ σ : Equiv.Perm V,∀ v,D.Adj v (σ v) := by
  let N := fun v => univ.filter (D.Adj v)
  have hHall : ∀ S : Finset V,S.card ≤ (S.biUnion N).card := by
    intro S
    by_cases hSmall : S.card ≤ t
    · refine S.eq_empty_or_nonempty.elim (fun h => by simp [h]) ?_
      intro h
      obtain ⟨v,hv⟩ := h
      have hs : N v ⊆ S.biUnion N := fun x hx => mem_biUnion.mpr ⟨v,hv,hx⟩
      exact (hSmall.trans (hOut v)).trans (card_le_card hs)
    by_cases hLarge : Fintype.card V < S.card+t
    · have hAll : S.biUnion N=univ := by
        apply eq_univ_iff_forall.mpr
        intro v
        let I : Finset V := univ.filter (fun u => D.Adj u v)
        have hI : t < I.card := hIn v
        have he := card_union_add_card_inter S I
        have hb := card_le_univ (S∪I)
        obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (S∩I).card by omega)
        obtain ⟨huS,huI⟩ := mem_inter.mp hu
        exact mem_biUnion.mpr ⟨u,huS,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp huI).2⟩⟩
      rw [hAll]
      exact card_le_univ S
    have hSub : neighbourhood D r S ⊆ S.biUnion N := by
      intro v hv
      have hp : 0 < inNeighbours D S v := hr.trans_le (mem_filter.mp hv).2
      obtain ⟨u,hu⟩ := card_pos.mp hp
      obtain ⟨huS,huD⟩ := mem_filter.mp hu
      exact mem_biUnion.mpr ⟨u,huS,mem_filter.mpr ⟨mem_univ _,huD⟩⟩
    exact (Nat.le_add_right _ _).trans
      ((hRobust S (by omega) (by omega)).trans (card_le_card hSub))
  obtain ⟨σ,hInject,hAdj⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  exact ⟨Equiv.ofBijective σ ⟨hInject,Finite.surjective_of_injective hInject⟩,
    fun v => (mem_filter.mp (hAdj v)).2⟩

theorem exists_real_cycle_factor (D : Digraph V) (ν τ : ℝ)
    (hRobust : IsRealRobust D ν τ) (hν : 0 < ν*(Fintype.card V:ℝ)) (hτ : 0 ≤ τ)
    (hIn : ∀ v,τ*(Fintype.card V:ℝ)+1 ≤ (inDegree D v:ℝ))
    (hOut : ∀ v,τ*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ)) :
    ∃ σ : Equiv.Perm V,∀ v,D.Adj v (σ v) := by
  have hPos : 0 < ν := pos_of_mul_pos_left hν (Nat.cast_nonneg _)
  apply exists_cycle_factor D ⌈ν*(Fintype.card V:ℝ)⌉₊ ⌈τ*(Fintype.card V:ℝ)⌉₊
    (integer_of_real D ν τ hPos.le hRobust) (Nat.ceil_pos.mpr hν)
  · intro v
    exact_mod_cast (Nat.ceil_lt_add_one (mul_nonneg hτ (Nat.cast_nonneg _))).trans_le (hIn v)
  · intro v
    exact Nat.ceil_le.mpr (hOut v)

end OverfullWork.DirectedRobustExpansion

end

-- From OverfullWork.DirectedPrefactor
section

namespace OverfullWork.DirectedPrefactor

variable {V : Type*}

structure Prefactor (D : Digraph V) (origin : V) where
  successor : Equiv.Perm V
  adj : ∀ v, successor v ≠ origin → D.Adj v (successor v)

variable {D : Digraph V} {x : V}

def terminus (F : Prefactor D x) : V := F.successor.symm x

def ofFactor (σ : Equiv.Perm V) (hσ : ∀ v,D.Adj v (σ v)) (x : V) :
    Prefactor D x := ⟨σ,fun v _ => hσ v⟩

noncomputable def extend (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (h : D.Adj (terminus F) z) : Prefactor D x := by
  classical
  refine ⟨F.successor.trans (Equiv.swap x z),?_⟩
  intro v hv
  change Equiv.swap x z (F.successor v) ≠ x at hv
  change D.Adj v (Equiv.swap x z (F.successor v))
  by_cases hx : F.successor v=x
  · have he : v=terminus F := F.successor.symm_apply_eq.mpr hx.symm |>.symm
    rw [hx,Equiv.swap_apply_left,he]
    exact h
  · by_cases hzv : F.successor v=z
    · exact False.elim (hv (by simp [hzv]))
    · rw [Equiv.swap_apply_of_ne_of_ne hx hzv]
      exact F.adj v hx

theorem terminus_extend (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (h : D.Adj (terminus F) z) : terminus (extend F z hz h)=F.successor.symm z := by
  classical
  change F.successor.symm ((Equiv.swap x z).symm x)=_
  simp

theorem predecessor_extend_same (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (h : D.Adj (terminus F) z) (w : V) (hwx : w ≠ x) (hwz : w ≠ z) :
    (extend F z hz h).successor.symm w=F.successor.symm w := by
  classical
  change F.successor.symm ((Equiv.swap x z).symm w)=_
  rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hwx hwz]

theorem predecessor_extend_at (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (h : D.Adj (terminus F) z) :
    (extend F z hz h).successor.symm z=terminus F := by
  classical
  change F.successor.symm ((Equiv.swap x z).symm z)=_
  simp [terminus]

theorem close_factor (F : Prefactor D x) (h : D.Adj (terminus F) x) :
    ∀ v,D.Adj v (F.successor v) := by
  intro v
  by_cases hx : F.successor v=x
  · have he : terminus F=v := F.successor.symm_apply_eq.mpr hx.symm
    simpa [he,hx] using h
  · exact F.adj v hx

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.DirectedPrefactorReach
section

namespace OverfullWork.DirectedPrefactor
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {D : Digraph V} {x : V}

inductive Reach (B : Prefactor D x → Finset V) (F₀ : Prefactor D x) :
    ℕ → Prefactor D x → Prop
  | zero : Reach B F₀ 0 F₀
  | keep {k F} : Reach B F₀ k F → Reach B F₀ (k+1) F
  | step {k F} (hF : Reach B F₀ k F) (z : V) (hz : z ≠ x)
      (ha : D.Adj (terminus F) z) (hB : F.successor.symm z ∉ B F) :
      Reach B F₀ (k+1) (extend F z hz ha)

noncomputable def changed (F₀ F : Prefactor D x) : Finset V :=
  univ.filter fun w => w ≠ x ∧ F.successor.symm w ≠ F₀.successor.symm w

theorem changed_extend_subset (F₀ F : Prefactor D x) (z : V) (hz : z ≠ x)
    (ha : D.Adj (terminus F) z) :
    changed F₀ (extend F z hz ha) ⊆ insert z (changed F₀ F) := by
  intro w hw
  obtain ⟨hwx,hwChange⟩ := (mem_filter.mp hw).2
  by_cases h : w=z
  · exact mem_insert.mpr (Or.inl h)
  · apply mem_insert.mpr
    right
    rw [predecessor_extend_same F z hz ha w hwx h] at hwChange
    exact mem_filter.mpr ⟨mem_univ _,hwx,hwChange⟩

theorem changed_card_le {B : Prefactor D x → Finset V} {F₀ F : Prefactor D x}
    {k : ℕ} (h : Reach B F₀ k F) : (changed F₀ F).card ≤ k := by
  induction h with
  | zero => simp [changed]
  | keep _ ih => exact ih.trans (Nat.le_succ _)
  | step _ z hz ha _ ih =>
      exact ((card_le_card (changed_extend_subset _ _ z hz ha)).trans
        (card_insert_le _ _)).trans (Nat.succ_le_succ ih)

noncomputable def reachableTermini (B : Prefactor D x → Finset V)
    (F₀ : Prefactor D x) (k : ℕ) : Finset V :=
  univ.filter fun v => ∃ F, Reach B F₀ k F ∧ terminus F=v

theorem mem_reachableTermini {B : Prefactor D x → Finset V}
    {F₀ : Prefactor D x} {k : ℕ} {v : V} :
    v∈reachableTermini B F₀ k ↔ ∃ F,Reach B F₀ k F ∧ terminus F=v := by
  simp [reachableTermini]

theorem reachableTermini_mono (B : Prefactor D x → Finset V) (F₀ : Prefactor D x)
    (k : ℕ) : reachableTermini B F₀ k ⊆ reachableTermini B F₀ (k+1) := by
  intro v hv
  obtain ⟨F,hF,rfl⟩ := mem_reachableTermini.mp hv
  exact mem_reachableTermini.mpr ⟨F,.keep hF,rfl⟩

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.PrefactorPathPreservation
section

namespace OverfullWork.DirectedPrefactor
open Function Finset
open scoped Classical
variable {V : Type*} {D : Digraph V} {x : V}

private theorem iterate_agrees {f g : V → V} (v : V) (k : ℕ)
    (h : ∀ i < k, g (f^[i] v)=f (f^[i] v)) :
    ∀ i ≤ k, g^[i] v=f^[i] v := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    rw [iterate_succ_apply',iterate_succ_apply',ih (by omega)]
    exact h i (by omega)

theorem successor_extend_same (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (ha : D.Adj (terminus F) z) (v : V)
    (hOld : v ≠ terminus F) (hNew : v ≠ F.successor.symm z) :
    (extend F z hz ha).successor v=F.successor v := by
  classical
  change Equiv.swap x z (F.successor v)=F.successor v
  rw [Equiv.swap_apply_of_ne_of_ne]
  · intro h
    exact hOld (F.successor.symm_apply_eq.mpr h.symm).symm
  · intro h
    exact hNew (F.successor.symm_apply_eq.mpr h.symm).symm

theorem extend_preserves_prefix (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (ha : D.Adj (terminus F) z) (k : ℕ)
    (hOld : ∀ i < k, (F.successor : V → V)^[i] x ≠ terminus F)
    (hNew : ∀ i < k, (F.successor : V → V)^[i] x ≠ F.successor.symm z) :
    ∀ i ≤ k, ((extend F z hz ha).successor : V → V)^[i] x =
      (F.successor : V → V)^[i] x :=
  iterate_agrees x k fun i hi => successor_extend_same F z hz ha _ (hOld i hi) (hNew i hi)

theorem extend_preserves_backward_trace (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (ha : D.Adj (terminus F) z) (k : ℕ)
    (hOrig : ∀ i < k, (F.successor.symm : V → V)^[i] (terminus F) ≠ x)
    (hCut : ∀ i < k, (F.successor.symm : V → V)^[i] (terminus F) ≠ z) :
    ∀ i ≤ k, ((extend F z hz ha).successor.symm : V → V)^[i] (terminus F) =
      (F.successor.symm : V → V)^[i] (terminus F) :=
  iterate_agrees (terminus F) k fun i hi =>
    predecessor_extend_same F z hz ha _ (hOrig i hi) (hCut i hi)

theorem protected_prefix_survives {B : Prefactor D x → Finset V} {F₀ F : Prefactor D x}
    {steps : ℕ} (hReach : Reach B F₀ steps F) (k : ℕ)
    (hOpen : ∀ i < k,(F₀.successor : V → V)^[i] x ≠ terminus F₀)
    (hProtect : ∀ G : Prefactor D x,∀ i < k,(G.successor : V → V)^[i] x ∈ B G) :
    (∀ i ≤ k,(F.successor : V → V)^[i] x=(F₀.successor : V → V)^[i] x) ∧
      ∀ i < k,(F.successor : V → V)^[i] x ≠ terminus F := by
  induction hReach with
  | zero => exact ⟨fun _ _ => rfl,hOpen⟩
  | keep _ ih => exact ih
  | @step _ G _ z hz ha hAvoid ih =>
    have hNew : ∀ i < k,(G.successor : V → V)^[i] x ≠ G.successor.symm z := by
      intro i hi he
      exact hAvoid (he ▸ hProtect G i hi)
    have hEq := extend_preserves_prefix G z hz ha k ih.2 hNew
    refine ⟨fun i hi => (hEq i hi).trans (ih.1 i hi),?_⟩
    intro i hi
    rw [hEq i hi.le,terminus_extend]
    exact hNew i hi

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.PrefactorCycleBounds
section

namespace OverfullWork.DirectedPrefactor
open Finset Function
open scoped Classical
variable {V : Type*} [Fintype V] {D : Digraph V} {x : V}

noncomputable def orbit (σ : Equiv.Perm V) (v : V) : Finset V :=
  univ.filter (σ.SameCycle v)

theorem orbit_mem_iff (σ : Equiv.Perm V) (v w : V) :
    w∈orbit σ v ↔ σ.SameCycle v w := by simp [orbit]

theorem orbit_backward_mem (σ : Equiv.Perm V) (v : V) (i : ℕ) :
    (σ.symm : V → V)^[i] v∈orbit σ v := by
  apply (orbit_mem_iff σ v _).mpr
  apply Equiv.Perm.SameCycle.of_inv
  change Equiv.Perm.SameCycle (σ⁻¹) v (((σ⁻¹ : Equiv.Perm V) : V → V)^[i] v)
  have h : Equiv.Perm.SameCycle (σ⁻¹) v (((σ⁻¹)^i) v) :=
    Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)
  simpa only [Equiv.Perm.coe_pow] using h

theorem orbit_unchanged_of_avoids_origin_and_old_terminus (F : Prefactor D x)
    (z : V) (hz : z ≠ x) (ha : D.Adj (terminus F) z) (v : V)
    (hOrigin : x ∉ orbit (extend F z hz ha).successor v)
    (hEnd : terminus F ∉ orbit (extend F z hz ha).successor v) :
    orbit (extend F z hz ha).successor v = orbit F.successor v := by
  let G := extend F z hz ha
  change x ∉ orbit G.successor v at hOrigin
  change terminus F ∉ orbit G.successor v at hEnd
  have hZ : z ∉ orbit G.successor v := by
    intro hm
    have hc := (orbit_mem_iff G.successor v z).mp hm
    have hh : G.successor.SameCycle v (G.successor.symm z) :=
      Equiv.Perm.sameCycle_symm_apply_right.mpr hc
    rw [show G.successor.symm z=terminus F from predecessor_extend_at F z hz ha] at hh
    exact hEnd ((orbit_mem_iff _ _ _).mpr hh)
  have hIter : ∀ i : ℕ, (G.successor.symm : V → V)^[i] v =
      (F.successor.symm : V → V)^[i] v := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply',←ih]
      have hm := orbit_backward_mem G.successor v i
      apply predecessor_extend_same F z hz ha
      · intro he
        rw [he] at hm
        exact hOrigin hm
      · intro he
        rw [he] at hm
        exact hZ hm
  have hMem : ∀ (σ : Equiv.Perm V) w,
      w ∈ orbit σ v ↔ ∃ i : ℕ,(σ.symm : V → V)^[i] v=w := by
    intro σ w
    constructor
    · intro hm
      obtain ⟨i,_,hi⟩ := ((orbit_mem_iff σ v w).mp hm).inv.exists_pow_eq'
      refine ⟨i,?_⟩
      change (((σ⁻¹ : Equiv.Perm V) : V → V)^[i]) v=w
      simpa only [Equiv.Perm.coe_pow] using hi
    · rintro ⟨i,rfl⟩
      exact orbit_backward_mem σ v i
  ext w
  change w ∈ orbit G.successor v ↔ w ∈ orbit F.successor v
  simp only [hMem,hIter]

theorem extend_old_terminus_orbit_card (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (ha : D.Adj (terminus F) z) (k : ℕ)
    (hLength : k ≤ minimalPeriod (F.successor.symm : V → V) (terminus F))
    (hAvoid : ∀ i < k,(F.successor.symm : V → V)^[i] (terminus F) ≠ F.successor.symm z) :
    k ≤ (orbit (extend F z hz ha).successor (terminus F)).card := by
  let v := terminus F
  let f : V → V := F.successor.symm
  let G := extend F z hz ha
  have hTrace := extend_preserves_backward_trace F z hz ha (k-1) ?_ ?_
  · let C := (range k).image (fun i => f^[i] v)
    have hCard : C.card=k := by
      rw [show C=(range k).image (fun i => f^[i] v) from rfl,card_image_iff.mpr ?_,card_range]
      intro i hi j hj he
      exact iterate_injOn_Iio_minimalPeriod
        ((mem_range.mp hi).trans_le hLength) ((mem_range.mp hj).trans_le hLength) he
    rw [←hCard]
    apply card_le_card
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hh := hTrace i (by have := mem_range.mp hi; omega)
    change ((G.successor.symm : V → V)^[i]) v=f^[i] v at hh
    rw [←hh]
    exact orbit_backward_mem G.successor v i
  · intro i hi he
    have his : i+1 < k := by omega
    have hn : f^[i+1] v=f^[0] v := by rw [iterate_succ_apply',he]; rfl
    have heq := iterate_injOn_Iio_minimalPeriod (his.trans_le hLength)
      ((show 0<k by omega).trans_le hLength) hn
    omega
  · intro i hi he
    have his : i+1 < k := by omega
    apply hAvoid (i+1) his
    rw [iterate_succ_apply',he]

theorem old_terminus_stays_in_open_orbit (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (ha : D.Adj (terminus F) z) (k : ℕ)
    (hShort : ∃ i < k,(F.successor : V → V)^[i] x=terminus F)
    (hAvoid : ∀ i < k,(F.successor : V → V)^[i] x ≠ F.successor.symm z) :
    (extend F z hz ha).successor.SameCycle x (terminus F) := by
  classical
  let hEx : ∃ i : ℕ,(F.successor : V → V)^[i] x=terminus F :=
    ⟨hShort.choose,hShort.choose_spec.2⟩
  let m := Nat.find hEx
  have hm : m < k := (Nat.find_min' hEx hShort.choose_spec.2).trans_lt hShort.choose_spec.1
  have hOld : ∀ i < m,(F.successor : V → V)^[i] x ≠ terminus F :=
    fun _ hi => Nat.find_min hEx hi
  have he := extend_preserves_prefix F z hz ha m hOld
    (fun i hi => hAvoid i (hi.trans hm)) m le_rfl
  have hEnd := he.trans (Nat.find_spec hEx)
  have hc : (extend F z hz ha).successor.SameCycle x (((extend F z hz ha).successor^m) x) :=
    Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)
  simpa only [Equiv.Perm.coe_pow,hEnd] using hc

theorem short_closed_orbit_inherited (F : Prefactor D x) (z : V) (hz : z ≠ x)
    (ha : D.Adj (terminus F) z) (k : ℕ)
    (hEither : (∃ i < k,(F.successor : V → V)^[i] x=terminus F) ∨
      k ≤ minimalPeriod (F.successor.symm : V → V) (terminus F))
    (hPrefix : ∀ i < k,(F.successor : V → V)^[i] x ≠ F.successor.symm z)
    (hSuffix : ∀ i < k,(F.successor.symm : V → V)^[i] (terminus F) ≠ F.successor.symm z)
    (v : V) (hOrigin : x ∉ orbit (extend F z hz ha).successor v)
    (hShort : (orbit (extend F z hz ha).successor v).card < k) :
    orbit (extend F z hz ha).successor v = orbit F.successor v := by
  let G := extend F z hz ha
  have hEnd : terminus F ∉ orbit G.successor v := by
    intro hh
    have hc := (orbit_mem_iff _ _ _).mp hh
    rcases hEither with h|h
    · have hxo := old_terminus_stays_in_open_orbit F z hz ha k h hPrefix
      exact hOrigin ((orbit_mem_iff _ _ _).mpr (hc.trans hxo.symm))
    · have he : orbit G.successor v=orbit G.successor (terminus F) := by
        ext w
        rw [orbit_mem_iff,orbit_mem_iff]
        exact ⟨fun hw => hc.symm.trans hw,fun hw => hc.trans hw⟩
      have hBound := extend_old_terminus_orbit_card F z hz ha k h hSuffix
      change (orbit G.successor v).card < k at hShort
      rw [he] at hShort
      exact (not_lt_of_ge hBound) hShort
  exact orbit_unchanged_of_avoids_origin_and_old_terminus F z hz ha v hOrigin hEnd

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.PrefactorShortCycleInheritance
section

namespace OverfullWork.DirectedPrefactor
open Finset Function
open scoped Classical
variable {V : Type*} [Fintype V] {D : Digraph V} {x : V}

theorem path_short_or_has_long_backward_trace (F : Prefactor D x) (k : ℕ) :
    (∃ i < k,(F.successor : V → V)^[i] x=terminus F) ∨
      k ≤ minimalPeriod (F.successor.symm : V → V) (terminus F) := by
  let σ := F.successor
  let y := terminus F
  let m := minimalPeriod (σ.symm : V → V) y
  by_cases h : k ≤ m
  · exact Or.inr h
  have hm : 0 < m :=
    minimalPeriod_pos_of_mem_periodicPts (σ.symm.injective.mem_periodicPts y)
  have hBack : (σ⁻¹^m) y=y := by
    rw [Equiv.Perm.coe_pow]
    exact iterate_minimalPeriod
  have hFront : (σ^m) y=y := by
    symm
    apply (Equiv.symm_apply_eq (σ^m)).mp
    change ((σ^m)⁻¹) y=y
    rwa [←inv_pow]
  have hx : σ y=x := σ.apply_symm_apply x
  have hLast : (σ : V → V)^[m-1] x=y := by
    rw [←hx,←iterate_succ_apply, show (m-1).succ=m by omega]
    simpa only [Equiv.Perm.coe_pow] using hFront
  exact Or.inl ⟨m-1,by omega,hLast⟩

theorem short_closed_orbit_inherited_along_reach {B : Prefactor D x → Finset V}
    {F₀ F : Prefactor D x} {steps : ℕ} (hReach : Reach B F₀ steps F) (k : ℕ)
    (hPrefix : ∀ G : Prefactor D x,∀ i < k,(G.successor : V → V)^[i] x ∈ B G)
    (hSuffix : ∀ G : Prefactor D x,∀ i < k,
      (G.successor.symm : V → V)^[i] (terminus G) ∈ B G)
    (v : V) (hOrigin : x ∉ orbit F.successor v) (hShort : (orbit F.successor v).card < k) :
    orbit F.successor v = orbit F₀.successor v := by
  induction hReach with
  | zero => rfl
  | keep _ ih => exact ih hOrigin hShort
  | @step _ G _ z hz ha hAvoid ih =>
    have hEq := short_closed_orbit_inherited G z hz ha k
      (path_short_or_has_long_backward_trace G k)
      (fun i hi he => hAvoid (he ▸ hPrefix G i hi))
      (fun i hi he => hAvoid (he ▸ hSuffix G i hi)) v hOrigin hShort
    exact hEq.trans (ih (hEq ▸ hOrigin) (hEq ▸ hShort))

noncomputable def forbiddenEnds (k : ℕ) (F : Prefactor D x) : Finset V :=
  (range k).image (fun i => (F.successor : V → V)^[i] x) ∪
    (range k).image (fun i => (F.successor.symm : V → V)^[i] (terminus F))

theorem card_forbiddenEnds_le (k : ℕ) (F : Prefactor D x) :
    (forbiddenEnds k F).card ≤ 2*k := by
  unfold forbiddenEnds
  refine (card_union_le _ _).trans ?_
  simpa only [card_range,two_mul] using
    Nat.add_le_add (card_image_le (s:=range k) (f:=fun i => (F.successor : V → V)^[i] x))
      (card_image_le (s:=range k) (f:=fun i => (F.successor.symm : V → V)^[i] (terminus F)))

theorem short_cycle_inherited {F₀ F : Prefactor D x} {steps k : ℕ}
    (hReach : Reach (forbiddenEnds k) F₀ steps F) (v : V)
    (hOrigin : x ∉ orbit F.successor v) (hShort : (orbit F.successor v).card < k) :
    orbit F.successor v=orbit F₀.successor v :=
  short_closed_orbit_inherited_along_reach hReach k
    (fun _ i hi => mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
    (fun _ i hi => mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
    v hOrigin hShort

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.PrefactorOpenOrbit
section

namespace OverfullWork.DirectedPrefactor
open Finset Function
open scoped Classical
variable {V : Type*} [Fintype V] {D : Digraph V} {x : V}

theorem orbit_eq_forward_trace (σ : Equiv.Perm V) (v : V) :
    orbit σ v=(range (minimalPeriod (σ : V → V) v)).image
      (fun i => (σ : V → V)^[i] v) := by
  ext w
  rw [orbit_mem_iff,mem_image]
  constructor
  · intro hw
    obtain ⟨i,_,hi⟩ := hw.exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hi
    refine ⟨i % minimalPeriod (σ : V → V) v,mem_range.mpr (Nat.mod_lt _ ?_),?_⟩
    · exact minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts v)
    · rw [iterate_mod_minimalPeriod_eq,hi]
  · rintro ⟨i,_,rfl⟩
    rw [←Equiv.Perm.coe_pow,Equiv.Perm.sameCycle_pow_right]

theorem orbit_card_eq_period (σ : Equiv.Perm V) (v : V) :
    (orbit σ v).card=minimalPeriod (σ : V → V) v := by
  rw [orbit_eq_forward_trace,card_image_iff.mpr ?_,card_range]
  intro i hi j hj he
  exact iterate_injOn_Iio_minimalPeriod (mem_range.mp hi) (mem_range.mp hj) he

theorem open_orbit_grows {F₀ F : Prefactor D x} {steps k : ℕ}
    (hReach : Reach (forbiddenEnds k) F₀ steps F)
    (hK : (orbit F₀.successor x).card ≤ k)
    (hNew : terminus F ∉ orbit F₀.successor x) :
    (orbit F₀.successor x).card < (orbit F.successor x).card := by
  let s := (orbit F₀.successor x).card
  have hs : s=minimalPeriod (F₀.successor : V → V) x := orbit_card_eq_period _ _
  have hOpen : ∀ i < s-1,(F₀.successor : V → V)^[i] x ≠ terminus F₀ := by
    intro i hi he
    have hNext : (F₀.successor : V → V)^[i+1] x=(F₀.successor : V → V)^[0] x := by
      rw [iterate_succ_apply',he,iterate_zero_apply]
      exact F₀.successor.apply_symm_apply x
    have heq := iterate_injOn_Iio_minimalPeriod (show i+1 < _ by omega)
      (show 0 < _ by omega) hNext
    omega
  have hPrefix := protected_prefix_survives hReach (s-1) hOpen
    (fun G i hi => mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩))
  have hSub : orbit F₀.successor x ⊆ orbit F.successor x := by
    intro v hv
    rw [orbit_eq_forward_trace] at hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [←hPrefix.1 i (by have := mem_range.mp hi; omega),orbit_mem_iff,
      ←Equiv.Perm.coe_pow,Equiv.Perm.sameCycle_pow_right]
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,fun he =>
    hNew (he ▸ (orbit_mem_iff F.successor x _).mpr
      (Equiv.Perm.sameCycle_symm_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)))⟩)

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.DirectedResidualCycleAbsorption
section

namespace OverfullWork.DirectedAbsorbingLadder

open Finset Function DirectedPrefactor DirectedListRoutes
open scoped Classical
variable {V W : Type*} [Fintype W] {D : Digraph V}

private theorem request_of_orbit (e : W ↪ V) (σ : Equiv.Perm W)
    (hEdge : ∀ w, D.Adj (e w) (e (σ w))) (x : W) :
    ∃ P : PathRequest D, ∀ v, v ∈ P.vertices ↔ ∃ w ∈ orbit σ x, e w = v := by
  let n := minimalPeriod (σ : W → W) x
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
  let m := n-1
  have hm : m+1 = n := Nat.sub_add_cancel hn
  let f := fun i : Fin (m+1) => e ((σ : W → W)^[i.val] x)
  let T := List.ofFn f
  let z := e ((σ : W → W)^[m] x)
  let tail := List.ofFn (fun i : Fin m => e ((σ : W → W)^[i.val+1] x))
  have hT : T = e x :: tail := by
    simp only [T, List.ofFn_succ, f, Fin.val_zero, iterate_zero_apply, Fin.val_succ, tail]
  have hChain : T.IsChain D.Adj := by
    change (List.ofFn f).IsChain D.Adj
    rw [List.isChain_ofFn]
    intro i hi
    change D.Adj (e ((σ : W → W)^[i] x)) (e ((σ : W → W)^[i+1] x))
    rw [iterate_succ_apply']
    exact hEdge _
  have hSimple : T.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j he
    apply Fin.ext
    exact iterate_injOn_Iio_minimalPeriod (i.isLt.trans_le hm.le) (j.isLt.trans_le hm.le) (e.injective he)
  have hLast : T.getLast? = some z := by
    have hNonempty : T ≠ [] := by simp [hT]
    rw [List.getLast?_eq_some_getLast hNonempty]
    change some ((List.ofFn f).getLast hNonempty) = some z
    rw [List.getLast_ofFn_succ]
    rfl
  let P : PathRequest D := ⟨e x, z, tail, ⟨hT ▸ hChain, hT ▸ hLast⟩, hT ▸ hSimple⟩
  refine ⟨P, fun v => ?_⟩
  change v ∈ e x :: tail ↔ _
  rw [← hT]
  simp only [T, List.mem_ofFn, f, orbit_eq_forward_trace, mem_image, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i.val, i.isLt.trans_le hm.le, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi.trans_le hm.ge⟩, rfl⟩

private theorem orbit_eq_of_common (σ : Equiv.Perm W) {x y w : W}
    (hx : w ∈ orbit σ x) (hy : w ∈ orbit σ y) : orbit σ x = orbit σ y := by
  have h := ((orbit_mem_iff _ _ _).mp hx).trans ((orbit_mem_iff _ _ _).mp hy).symm
  ext z
  rw [orbit_mem_iff, orbit_mem_iff]
  exact ⟨h.symm.trans, h.trans⟩

theorem requests_of_directed_factor (e : W ↪ V) (σ : Equiv.Perm W)
    (hEdge : ∀ w, D.Adj (e w) (e (σ w))) :
    ∃ requests : List (PathRequest D),
      requests.length = ((univ : Finset W).image (orbit σ)).card ∧
      requests.Pairwise (fun P Q => List.Disjoint P.vertices Q.vertices) ∧
      ∀ v, v ∈ requests.flatMap PathRequest.vertices ↔ v ∈ Set.range e := by
  classical
  let O := (univ : Finset W).image (orbit σ)
  have hRep : ∀ o : O, ∃ x, orbit σ x = o.val := by
    intro o
    obtain ⟨x, _, hx⟩ := mem_image.mp o.prop
    exact ⟨x, hx⟩
  choose x hx using hRep
  choose P hP using fun o : O => request_of_orbit e σ hEdge (x o)
  have hSupport : ∀ o v, v ∈ (P o).vertices ↔ ∃ w ∈ o.val, e w = v := by
    intro o v
    rw [hP, hx]
  let T := O.attach.toList
  have hSize : (T.map P).length = O.card := by simp [T]
  have hDisj : ∀ a b : O, a ≠ b → List.Disjoint (P a).vertices (P b).vertices := by
    intro a b h v ha hb
    obtain ⟨w, hw, rfl⟩ := (hSupport a v).mp ha
    obtain ⟨z, hz, he⟩ := (hSupport b (e w)).mp hb
    have hzEq := e.injective he
    subst z
    have hxw : w ∈ orbit σ (x a) := (hx a).symm ▸ hw
    have hyw : w ∈ orbit σ (x b) := (hx b).symm ▸ hz
    exact h (Subtype.ext ((hx a).symm.trans ((orbit_eq_of_common σ hxw hyw).trans (hx b))))
  refine ⟨T.map P, hSize, List.pairwise_map.mpr (O.attach.nodup_toList.imp (fun h => hDisj _ _ h)), ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨R, hR, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hR
    obtain ⟨w, _, hw⟩ := (hSupport o v).mp hv
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    have hw : w ∈ orbit σ w := (orbit_mem_iff _ _ _).mpr (Equiv.Perm.SameCycle.refl _ _)
    let o : O := ⟨orbit σ w, mem_image_of_mem _ (mem_univ _)⟩
    exact List.mem_flatMap.mpr ⟨P o, List.mem_map.mpr ⟨o, by simp [T], rfl⟩,
      (hSupport o _).mpr ⟨w, hw, rfl⟩⟩

theorem AbsorbingCycle.hamilton_of_residual_factor {d : ℕ}
    (C : AbsorbingCycle D d) (e : W ↪ V)
    (hRange : ∀ v, v ∈ Set.range e ↔ v ∉ C.vertices)
    (σ : Equiv.Perm W)
    (hEdge : ∀ v, D.Adj (e v) (e (σ v)))
    (hCount : ((univ : Finset W).image (orbit σ)).card ≤ d) :
    ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧ T.head? = some C.root ∧
      (T ++ [C.root]).IsChain D.Adj := by
  obtain ⟨paths, hLen, hDisj, hCover⟩ := requests_of_directed_factor e σ hEdge
  have hOutside : ∀ P ∈ paths, List.Disjoint C.vertices P.vertices := by
    intro P hP w hw hwP
    exact (hRange w).mp ((hCover w).mp (List.mem_flatMap.mpr ⟨P, hP, hwP⟩)) hw
  obtain ⟨T, hT, hSimple, hHead, hClosed⟩ := C.absorbs paths (hLen ▸ hCount) hDisj hOutside
  refine ⟨T, hSimple, fun v => hT.mem_iff.mpr ?_, hHead, hClosed⟩
  apply List.mem_append.mpr
  by_cases hv : v ∈ C.vertices
  · exact Or.inl hv
  · exact Or.inr ((hCover v).mpr ((hRange v).mpr hv))

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedPrefactorGrowth
section

namespace OverfullWork.DirectedPrefactor
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V] {D : Digraph V} {x : V}

set_option maxHeartbeats 16000000 in
theorem missed_neighbours_budget (B : Prefactor D x → Finset V) (F₀ : Prefactor D x)
    (k r b : ℕ) (hB : ∀ F,(B F).card ≤ b) :
    let S := reachableTermini B F₀ k
    let T := reachableTermini B F₀ (k+1)
    let Y := ((neighbourhood D r S).erase x).filter (fun w => F₀.successor.symm w ∉ T)
    Y.card*r ≤ S.card*(b+k) := by
  dsimp only
  let S := reachableTermini B F₀ k
  let T := reachableTermini B F₀ (k+1)
  let Y := ((neighbourhood D r S).erase x).filter (fun w => F₀.successor.symm w ∉ T)
  change Y.card*r ≤ S.card*(b+k)
  have hIn : ∀ w ∈ Y,r ≤ inNeighbours D S w := by
    intro w hw
    exact (mem_filter.mp (mem_erase.mp (mem_filter.mp hw).1).2).2
  have hOut : ∀ v ∈ S,(Y.filter (D.Adj v)).card ≤ b+k := by
    intro v hv
    obtain ⟨F,hReach,hEnd⟩ := mem_reachableTermini.mp hv
    have hSub : Y.filter (D.Adj v) ⊆ (B F).image F₀.successor ∪ changed F₀ F := by
      intro w hw
      obtain ⟨hwy,ha⟩ := mem_filter.mp hw
      obtain ⟨hwx,_⟩ := mem_erase.mp (mem_filter.mp hwy).1
      have hn := (mem_filter.mp hwy).2
      by_cases he : F.successor.symm w=F₀.successor.symm w
      · apply mem_union_left
        have hForbidden : F₀.successor.symm w∈B F := by
          by_contra hh
          have hArc : D.Adj (terminus F) w := by
            rw [hEnd]
            exact ha
          have hStep := Reach.step hReach w hwx hArc (by simpa only [he] using hh)
          apply hn
          exact mem_reachableTermini.mpr ⟨_,hStep,(terminus_extend F w hwx hArc).trans he⟩
        exact mem_image.mpr ⟨_,hForbidden,F₀.successor.apply_symm_apply w⟩
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hwx,he⟩)
    have hu := card_union_le ((B F).image F₀.successor) (changed F₀ F)
    have hi := card_image_le (s:=B F) (f:=F₀.successor)
    have hc := changed_card_le hReach
    have hb := hB F
    have hs := card_le_card hSub
    omega
  calc
    Y.card*r = ∑ _w ∈ Y,r := by simp
    _ ≤ incidences D S Y := sum_le_sum hIn
    _ = ∑ v ∈ S,(Y.filter (D.Adj v)).card := by
      simp only [incidences,inNeighbours,card_filter]
      exact sum_comm
    _ ≤ ∑ _v ∈ S,(b+k) := sum_le_sum hOut
    _ = S.card*(b+k) := by simp

set_option maxHeartbeats 16000000 in
theorem growth_of_prefactor_termini (B : Prefactor D x → Finset V) (F₀ : Prefactor D x)
    (k r t b j : ℕ) (hB : ∀ F,(B F).card ≤ b)
    (hRobust : IsRobustAt D r t)
    (hlo : t ≤ (reachableTermini B F₀ k).card)
    (hhi : (reachableTermini B F₀ k).card+t ≤ Fintype.card V)
    (hBudget : (reachableTermini B F₀ k).card*(b+k) < (j+1)*r) :
    (reachableTermini B F₀ k).card+r ≤ (reachableTermini B F₀ (k+1)).card+j+1 := by
  let S := reachableTermini B F₀ k
  let T := reachableTermini B F₀ (k+1)
  let R := neighbourhood D r S
  let Y := (R.erase x).filter (fun w => F₀.successor.symm w ∉ T)
  have hLost : Y.card ≤ j := by
    have hCount : Y.card*r ≤ S.card*(b+k) := missed_neighbours_budget B F₀ k r b hB
    by_contra! hh
    exact (not_lt_of_ge ((Nat.mul_le_mul_right r (Nat.succ_le_of_lt hh)).trans hCount)) hBudget
  let G := (R.erase x).filter (fun w => F₀.successor.symm w ∈ T)
  have hG : G.card ≤ T.card := by
    rw [←card_image_of_injective G F₀.successor.symm.injective]
    apply card_le_card
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hw).2
  have hSplit : G.card+Y.card=(R.erase x).card := card_filter_add_card_filter_not _
  have hErase : R.card ≤ (R.erase x).card+1 := by
    by_cases hx : x∈R
    · rw [card_erase_of_mem hx]; omega
    · rw [erase_eq_of_notMem hx]; omega
  have hGrow := hRobust S hlo hhi
  change S.card+r ≤ T.card+j+1
  change S.card+r ≤ R.card at hGrow
  omega

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.DirectedPrefactorReachability
section

namespace OverfullWork.DirectedPrefactor
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V] {D : Digraph V} {x : V}

theorem first_termini_budget (B : Prefactor D x → Finset V) (F₀ : Prefactor D x) :
    outDegree D (terminus F₀) ≤ (reachableTermini B F₀ 1).card+(B F₀).card+1 := by
  let N : Finset V := univ.filter (D.Adj (terminus F₀))
  let Q := N.image F₀.successor.symm
  have hN : Q.card=outDegree D (terminus F₀) :=
    card_image_of_injective N F₀.successor.symm.injective
  have hSub : Q ⊆ (reachableTermini B F₀ 1 ∪ B F₀) ∪ {terminus F₀} := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    by_cases hx : z=x
    · subst z
      exact mem_union_right _ (mem_singleton_self _)
    by_cases hBad : F₀.successor.symm z ∈ B F₀
    · exact mem_union_left _ (mem_union_right _ hBad)
    have ha : D.Adj (terminus F₀) z := (mem_filter.mp hz).2
    exact mem_union_left _ (mem_union_left _ (mem_reachableTermini.mpr
      ⟨_,Reach.step Reach.zero z hx ha hBad,terminus_extend F₀ z hx ha⟩))
  have hCount := (card_le_card hSub).trans (card_union_le _ _)
  have hUnion := card_union_le (reachableTermini B F₀ 1) (B F₀)
  simp only [card_singleton] at hCount
  omega

theorem most_termini_reachable (B : Prefactor D x → Finset V) (F₀ : Prefactor D x)
    (r t b j g K : ℕ) (hB : ∀ F,(B F).card ≤ b)
    (hRobust : IsRobustAt D r t) (hOut : t+b+1 ≤ outDegree D (terminus F₀))
    (hBudget : Fintype.card V*(b+K) < (j+1)*r) (hGain : g+j+1 ≤ r)
    (hSteps : Fintype.card V < t+K*g) :
    Fintype.card V < (reachableTermini B F₀ (K+1)).card+t := by
  have hFirst := first_termini_budget B F₀
  have hB₀ := hB F₀
  have hIter : ∀ k ≤ K,
      Fintype.card V < (reachableTermini B F₀ (k+1)).card+t ∨
      t+k*g ≤ (reachableTermini B F₀ (k+1)).card := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      simp only [zero_mul,add_zero,zero_add]
      omega
    | succ k ih =>
      intro hk
      have hMono := card_le_card (reachableTermini_mono B F₀ (k+1))
      rcases ih (by omega) with hDone|hLower
      · left; omega
      by_cases hDone : Fintype.card V < (reachableTermini B F₀ (k+1)).card+t
      · left; omega
      have hPay :
          (reachableTermini B F₀ (k+1)).card*(b+(k+1)) < (j+1)*r :=
        (Nat.mul_le_mul (card_le_univ _) (by omega)).trans_lt hBudget
      have hNext := growth_of_prefactor_termini B F₀ (k+1) r t b j hB hRobust
        (by omega) (by omega) hPay
      right
      rw [Nat.succ_mul]
      omega
  rcases hIter K le_rfl with h|h
  · exact h
  · have hn := card_le_univ (reachableTermini B F₀ (K+1))
    omega

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.RealPrefactorReachability
section

namespace OverfullWork.DirectedPrefactor
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V] {D : Digraph V} {x : V}

set_option maxHeartbeats 18000000 in
theorem real_most_termini_reachable (B : Prefactor D x → Finset V) (F₀ : Prefactor D x)
    (ν τ ξ : ℝ) (hν : 0 < ν) (hν₁ : ν ≤ 1) (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ)
    (hSmall : ξ ≤ ν^2/8) (hOrder : 128 ≤ ν^3*(Fintype.card V:ℝ))
    (hB : ∀ F,((B F).card:ℝ) ≤ ξ*(Fintype.card V:ℝ))
    (hRobust : IsRealRobust D ν τ)
    (hOut : (τ+ξ)*(Fintype.card V:ℝ)+2 ≤ (outDegree D (terminus F₀):ℝ)) :
    (Fintype.card V:ℝ)-τ*(Fintype.card V:ℝ) ≤
      ((reachableTermini B F₀ (⌈12/ν⌉₊+1)).card:ℝ) := by
  let n := Fintype.card V
  let r := ⌈ν*(n:ℝ)⌉₊
  let t := ⌈τ*(n:ℝ)⌉₊
  let b := ⌊ξ*(n:ℝ)⌋₊
  let K := ⌈12/ν⌉₊
  let j := r/2
  let g := r/4
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hνSq : ν^2 ≤ 1 := by nlinarith only [hν,hν₁,mul_nonneg hν.le (sub_nonneg.mpr hν₁)]
  have hνn : 128 ≤ ν*(n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hνSq hν.le) hn
    change 128 ≤ ν^3*(n:ℝ) at hOrder
    nlinarith only [hh,hOrder]
  have hr : ν*(n:ℝ) ≤ (r:ℝ) := Nat.le_ceil _
  have hr8 : 8 ≤ r := by exact_mod_cast (show (8:ℝ) ≤ r by linarith)
  have hBr : (b:ℝ) ≤ ξ*(n:ℝ) := Nat.floor_le (by positivity)
  have hTr : (t:ℝ) ≤ τ*(n:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hKr : (K:ℝ) < 12/ν+1 := Nat.ceil_lt_add_one (by positivity)
  have hKlo : 12/ν ≤ (K:ℝ) := Nat.le_ceil _
  have hKup : (K:ℝ) ≤ ν^2*(n:ℝ)/8 := by
    have hh := (lt_div_iff₀ hν).mp (show (K:ℝ) < (12+ν)/ν by
        rw [add_div,div_self hν.ne']; exact hKr)
    apply (mul_le_mul_iff_right₀ hν).mp
    nlinarith only [hh,hOrder,hν₁]
  have hBsum : (b:ℝ)+(K:ℝ) ≤ ν^2*(n:ℝ)/4 := by
    have hh := mul_le_mul_of_nonneg_right hSmall hn
    linarith only [hh,hBr,hKup]
  have hj : (r:ℝ)/2 ≤ (j:ℝ)+1 := by
    have hh : r ≤ (j+1)*2 := by dsimp [j]; omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast hh)
  have hBudget : n*(b+K) < (j+1)*r := by
    have h1 : (n:ℝ)*((b:ℝ)+K) ≤ (n:ℝ)*(ν^2*(n:ℝ)/4) := mul_le_mul_of_nonneg_left hBsum hn
    have h2 := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg r : (0:ℝ)≤r)
    have h3 := pow_le_pow_left₀ (mul_nonneg hν.le hn) hr 2
    have h4 : (0:ℝ) < (r:ℝ)^2 := by positivity
    exact_mod_cast (show (n:ℝ)*((b:ℝ)+K) < ((j:ℝ)+1)*r by nlinarith only [h1,h2,h3,h4])
  have hg : (r:ℝ)/8 ≤ (g:ℝ) := by
    have hh : r≤g*8 := by dsimp [g]; omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr (by exact_mod_cast hh)
  have hSteps : n<t+K*g := by
    have hh := mul_le_mul hKlo hg (by positivity : (0:ℝ)≤(r:ℝ)/8)
      (Nat.cast_nonneg K)
    exact_mod_cast (show (n:ℝ) < (t:ℝ)+(K:ℝ)*g by
      have hNpos : (0:ℝ)<n := pos_of_mul_pos_right (by linarith only [hνn] : 0 < ν*(n:ℝ)) hν.le
      have hScale := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ (12/ν)/8 by positivity)
      have hEq : (12/ν)/8*(ν*(n:ℝ))=3*(n:ℝ)/2 := by field_simp; ring
      rw [hEq] at hScale
      have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
      nlinarith only [hh,hScale,hNpos,ht])
  have hf : ∀ F,(B F).card ≤ b := fun F => Nat.le_floor (hB F)
  have hout : t+b+1 ≤ outDegree D (terminus F₀) := by
    exact_mod_cast (show (t:ℝ)+(b:ℝ)+1 ≤ (outDegree D (terminus F₀):ℝ) by
      change (τ+ξ)*(n:ℝ)+2 ≤ _ at hOut
      nlinarith only [hOut,hBr,hTr])
  have hFinal := most_termini_reachable B F₀ r t b j g K hf
    (integer_of_real D ν τ hν.le hRobust) hout hBudget
    (by dsimp [g,j]; omega) hSteps
  let S := reachableTermini B F₀ (K+1)
  have hCard : S.card ≤ n := card_le_univ _
  have hMiss : n-S.card < t := by
    change n < S.card+t at hFinal
    omega
  have hReal := Nat.lt_ceil.mp hMiss
  rw [Nat.cast_sub hCard] at hReal
  change (n:ℝ)-τ*(n:ℝ) ≤ (S.card:ℝ)
  linarith only [hReal]

set_option maxHeartbeats 18000000 in
theorem exists_reachable_closed_factor (B : Prefactor D x → Finset V)
    (F₀ : Prefactor D x) (k : ℕ) (a : ℝ) (Z : Finset V)
    (hReach : (Fintype.card V:ℝ)-a ≤ ((reachableTermini B F₀ k).card:ℝ))
    (hIn : a+(Z.card:ℝ) < (inDegree D x:ℝ)) :
    ∃ F, Reach B F₀ k F ∧ terminus F ∉ Z ∧ ∀ v,D.Adj v (F.successor v) := by
  let S := reachableTermini B F₀ k
  let I : Finset V := univ.filter fun v => D.Adj v x
  have hI : a+(Z.card:ℝ) < (I.card:ℝ) := hIn
  have hDiff : (I.card:ℝ) ≤ ((I\Z).card:ℝ)+(Z.card:ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s:=I) (t:=Z)
  have hSum : Fintype.card V < S.card+(I\Z).card := by
    exact_mod_cast (show (Fintype.card V:ℝ) < (S.card:ℝ)+((I\Z).card:ℝ) by
      change (Fintype.card V:ℝ)-a ≤ (S.card:ℝ) at hReach
      linarith only [hReach,hI,hDiff])
  have hCount := card_union_add_card_inter S (I\Z)
  have hBound := card_le_univ (S∪(I\Z))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S∩(I\Z)).card by omega)
  obtain ⟨hyS,hyI⟩ := mem_inter.mp hy
  obtain ⟨hyArc,hyAvoid⟩ := mem_sdiff.mp hyI
  obtain ⟨F,hF,hEnd⟩ := mem_reachableTermini.mp hyS
  have hAdj : D.Adj y x := (mem_filter.mp hyArc).2
  refine ⟨F,hF,by simpa only [hEnd] using hyAvoid,close_factor F ?_⟩
  rw [hEnd]
  exact hAdj

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.LongDirectedCycleFactor
section

namespace OverfullWork.DirectedPrefactor
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V]

set_option maxHeartbeats 20000000 in
theorem exists_factor_with_long_cycles (D : Digraph V) (ν τ ξ : ℝ) (k : ℕ)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ)
    (hSmall : ξ ≤ ν^2/8) (hOrder : 128 ≤ ν^3*(Fintype.card V:ℝ))
    (hSize : 2*(k:ℝ) ≤ ξ*(Fintype.card V:ℝ))
    (hRobust : IsRealRobust D ν τ)
    (hIn : ∀ v,τ*(Fintype.card V:ℝ)+1 ≤ (inDegree D v:ℝ))
    (hClose : ∀ v,τ*(Fintype.card V:ℝ)+(k:ℝ) < (inDegree D v:ℝ))
    (hOut : ∀ v,(τ+ξ)*(Fintype.card V:ℝ)+2 ≤ (outDegree D v:ℝ)) :
    ∃ σ : Equiv.Perm V,(∀ v,D.Adj v (σ v)) ∧ ∀ v,k ≤ (orbit σ v).card := by
  have hn : (0:ℝ) < Fintype.card V :=
    pos_of_mul_pos_right (by linarith only [hOrder] : 0 < ν^3*(Fintype.card V:ℝ))
      (pow_nonneg hν.le _)
  obtain ⟨σ₀,hσ₀⟩ := exists_real_cycle_factor D ν τ hRobust (mul_pos hν hn) hτ hIn
    (fun v => by
      have hh := hOut v
      nlinarith only [hh,mul_nonneg hξ hn.le])
  have hStep : ∀ s ≤ k,∃ σ : Equiv.Perm V,(∀ v,D.Adj v (σ v)) ∧
      ∀ v,s ≤ (orbit σ v).card := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨σ₀,hσ₀,fun _ => Nat.zero_le _⟩
    | succ s ih =>
      intro hs
      obtain ⟨σ,hσ,hsσ⟩ := ih (by omega)
      let bad := fun π : Equiv.Perm V => univ.filter (fun v => (orbit π v).card ≤ s)
      let P := fun j : ℕ => ∃ π : Equiv.Perm V,
        (∀ v,D.Adj v (π v)) ∧ (∀ v,s ≤ (orbit π v).card) ∧ (bad π).card=j
      have hEx : ∃ j,P j := ⟨(bad σ).card,σ,hσ,hsσ,rfl⟩
      obtain ⟨π,hπ,hmin,hcard⟩ := Nat.find_spec hEx
      refine ⟨π,hπ,fun x => ?_⟩
      by_contra! hx
      have hxSize : (orbit π x).card=s := by have hh := hmin x; omega
      let F₀ := ofFactor (D:=D) π hπ x
      have hB : ∀ F : Prefactor D x,((forbiddenEnds k F).card:ℝ) ≤ ξ*(Fintype.card V:ℝ) := by
        intro F
        exact (by exact_mod_cast card_forbiddenEnds_le k F :
          ((forbiddenEnds k F).card:ℝ) ≤ 2*(k:ℝ)).trans hSize
      have hReach := real_most_termini_reachable (forbiddenEnds k) F₀ ν τ ξ
        hν hν₁ hτ hξ hSmall hOrder hB hRobust (hOut _)
      have hOriginIn : τ*(Fintype.card V:ℝ)+((orbit π x).card:ℝ) < (inDegree D x:ℝ) := by
        have hh : ((orbit π x).card:ℝ) ≤ k := by
          exact_mod_cast (show (orbit π x).card ≤ k by omega)
        linarith only [hh,hClose x]
      obtain ⟨F,hF,hEnd,hAdj⟩ := exists_reachable_closed_factor
        (forbiddenEnds k) F₀ _ _ (orbit π x) hReach hOriginIn
      have hGrow : s < (orbit F.successor x).card := hxSize ▸
        open_orbit_grows hF (show (orbit π x).card ≤ k by omega) hEnd
      have hInherited : ∀ v,(orbit F.successor v).card ≤ s →
          orbit F.successor v=orbit π v := by
        intro v hv
        have hNot : x ∉ orbit F.successor v := by
          intro h
          have hc := (orbit_mem_iff _ _ _).mp h
          have he : orbit F.successor v=orbit F.successor x := by
            ext w
            rw [orbit_mem_iff,orbit_mem_iff]
            exact ⟨fun hw => hc.symm.trans hw,fun hw => hc.trans hw⟩
          rw [he] at hv
          omega
        exact short_cycle_inherited hF v hNot (by omega)
      have hNewMin : ∀ v,s ≤ (orbit F.successor v).card := by
        intro v
        by_cases hh : (orbit F.successor v).card ≤ s
        · rw [hInherited v hh];exact hmin v
        · omega
      have hSub : bad F.successor ⊆ bad π := by
        intro v hv
        have hc := (mem_filter.mp hv).2
        exact mem_filter.mpr ⟨mem_univ _,by rw [←hInherited v hc];exact hc⟩
      have hStrict : bad F.successor ⊂ bad π := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hSub,fun he => ?_⟩
        have hxOld : x∈bad π := mem_filter.mpr ⟨mem_univ _,hxSize.le⟩
        have hxNew : x ∈ bad F.successor := he.symm ▸ hxOld
        have hxCard : (orbit F.successor x).card ≤ s := (mem_filter.mp hxNew).2
        exact (not_le_of_gt hGrow) hxCard
      have hLess := card_lt_card hStrict
      rw [hcard] at hLess
      exact (Nat.find_min hEx hLess) ⟨F.successor,hAdj,hNewMin,rfl⟩
  exact hStep k le_rfl

set_option maxHeartbeats 20000000 in
theorem orbit_count_mul_le (σ : Equiv.Perm V) (k : ℕ)
    (hk : ∀ v,k ≤ (orbit σ v).card) :
    ((univ : Finset V).image (orbit σ)).card*k ≤ Fintype.card V := by
  let C := (univ : Finset V).image (orbit σ)
  have hDis : (↑C : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hNe
    obtain ⟨u,_,rfl⟩ := mem_image.mp (show A∈C from hA)
    obtain ⟨v,_,rfl⟩ := mem_image.mp (show B∈C from hB)
    apply disjoint_left.mpr
    intro w hu hv
    have he := ((orbit_mem_iff _ _ _).mp hu).trans ((orbit_mem_iff _ _ _).mp hv).symm
    apply hNe
    ext a
    rw [orbit_mem_iff,orbit_mem_iff]
    exact ⟨fun ha => he.symm.trans ha,fun ha => he.trans ha⟩
  have hCard := card_biUnion (s:=C) hDis
  calc
    C.card*k = ∑ _A∈C,k := by simp
    _ ≤ ∑ A∈C,A.card := by
      apply sum_le_sum
      intro A hA
      obtain ⟨v,_,rfl⟩ := mem_image.mp hA
      exact hk v
    _ = (C.biUnion id).card := hCard.symm
    _ ≤ Fintype.card V := card_le_univ _

set_option maxHeartbeats 20000000 in
theorem exists_factor_with_few_cycles (D : Digraph V) (ν τ ξ : ℝ)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hτ : 0 ≤ τ) (hξ : 0 < ξ)
    (hSmall : ξ ≤ ν^2/8) (hOrder : 128 ≤ ν^3*(Fintype.card V:ℝ))
    (hRound : 4 ≤ ξ*(Fintype.card V:ℝ))
    (hRobust : IsRealRobust D ν τ)
    (hIn : ∀ v,(τ+ξ)*(Fintype.card V:ℝ)+1 ≤ (inDegree D v:ℝ))
    (hOut : ∀ v,(τ+ξ)*(Fintype.card V:ℝ)+2 ≤ (outDegree D v:ℝ)) :
    ∃ σ : Equiv.Perm V,(∀ v,D.Adj v (σ v)) ∧
      (((univ : Finset V).image (orbit σ)).card:ℝ) ≤ 4/ξ := by
  let n := Fintype.card V
  let k := ⌊ξ*(n:ℝ)/2⌋₊
  have hKUpper : (k:ℝ) ≤ ξ*(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hKLower : ξ*(n:ℝ)/4 ≤ (k:ℝ) := by
    have hh : ξ*(n:ℝ)/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,hRound]
  have hN : (0:ℝ) < n :=
    pos_of_mul_pos_right (by linarith only [hRound] : 0 < ξ*(n:ℝ)) hξ.le
  have hPos : 0 ≤ ξ*(n:ℝ) := mul_nonneg hξ.le hN.le
  obtain ⟨σ,hσ,hK⟩ := exists_factor_with_long_cycles D ν τ ξ k hν hν₁ hτ hξ.le
    hSmall hOrder (by linarith only [hKUpper]) hRobust
    (fun v => by have hh := hIn v; nlinarith only [hh,hPos])
    (fun v => by have hh := hIn v; nlinarith only [hh,hPos,hKUpper]) hOut
  refine ⟨σ,hσ,(le_div_iff₀ hξ).mpr ?_⟩
  let c := ((univ : Finset V).image (orbit σ)).card
  have hprod : (c:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast orbit_count_mul_le σ k hK
  have hScale := mul_le_mul_of_nonneg_left hKLower (Nat.cast_nonneg c : (0:ℝ) ≤ c)
  change (c:ℝ)*ξ ≤ 4
  apply (mul_le_mul_iff_right₀ hN).mp
  nlinarith only [hprod,hScale]

end OverfullWork.DirectedPrefactor

end

-- From OverfullWork.DirectedClusterQuotient
section

namespace OverfullWork.DirectedClusterQuotient
open Finset DirectedRobustExpansion
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

set_option maxHeartbeats 18000000 in
noncomputable def cluster (f : V → Option I) (i : I) : Finset V :=
  univ.filter fun v => f v=some i

set_option maxHeartbeats 18000000 in
noncomputable def exceptional (f : V → Option I) : Finset V :=
  univ.filter fun v => f v=none

set_option maxHeartbeats 18000000 in
noncomputable def lift (f : V → Option I) (S : Finset I) : Finset V :=
  S.biUnion (cluster f)

set_option maxHeartbeats 18000000 in
theorem mem_cluster (f : V → Option I) (i : I) (v : V) :
    v ∈ cluster f i ↔ f v=some i := by simp only [cluster,mem_filter,mem_univ,true_and]

set_option maxHeartbeats 18000000 in
theorem mem_exceptional (f : V → Option I) (v : V) :
    v ∈ exceptional f ↔ f v=none := by simp only [exceptional,mem_filter,mem_univ,true_and]

set_option maxHeartbeats 18000000 in
theorem mem_lift (f : V → Option I) (S : Finset I) (v : V) :
    v ∈ lift f S ↔ ∃ i ∈ S,f v=some i := by simp only [lift,mem_biUnion,mem_cluster]

set_option maxHeartbeats 18000000 in
theorem clusters_disjoint (f : V → Option I) {i j : I} (hij : i ≠ j) :
    Disjoint (cluster f i) (cluster f j) := by
  apply disjoint_left.mpr
  intro v hi hj
  have hh := (mem_cluster f i v).mp hi
  have hh' := (mem_cluster f j v).mp hj
  exact hij (Option.some.inj (hh.symm.trans hh'))

set_option maxHeartbeats 18000000 in
theorem lift_card (f : V → Option I) (m : ℕ) (hSize : ∀ i,(cluster f i).card=m)
    (S : Finset I) : (lift f S).card=m*S.card := by
  unfold lift
  rw [card_biUnion (fun i _ j _ hij => clusters_disjoint f hij)]
  simp only [hSize,sum_const,nsmul_eq_mul]
  exact Nat.mul_comm _ _

set_option maxHeartbeats 18000000 in
theorem exceptional_disjoint_lift (f : V → Option I) (S : Finset I) :
    Disjoint (exceptional f) (lift f S) := by
  apply disjoint_left.mpr
  intro v hv hLift
  obtain ⟨i,_,hi⟩ := (mem_lift f S v).mp hLift
  have hn := (mem_exceptional f v).mp hv
  rw [hn] at hi
  cases hi

set_option maxHeartbeats 18000000 in
theorem exceptional_union_lift (f : V → Option I) :
    exceptional f ∪ lift f univ=univ := by
  ext v
  simp only [mem_union,mem_exceptional,mem_lift,mem_univ,iff_true]
  cases h : f v <;> simp

set_option maxHeartbeats 18000000 in
theorem order_eq (f : V → Option I) (m : ℕ) (hSize : ∀ i,(cluster f i).card=m) :
    Fintype.card V=(exceptional f).card+m*Fintype.card I := by
  have hh := card_union_of_disjoint (exceptional_disjoint_lift f univ)
  rw [exceptional_union_lift,lift_card f m hSize,card_univ,card_univ] at hh
  exact hh

set_option maxHeartbeats 18000000 in
theorem card_le_exceptional_add_lift (f : V → Option I) (m : ℕ)
    (hSize : ∀ i,(cluster f i).card=m) (A : Finset V) (B : Finset I)
    (hMap : ∀ v ∈ A,∀ i,f v=some i → i ∈ B) :
    A.card ≤ (exceptional f).card+m*B.card := by
  have hSub : A ⊆ exceptional f ∪ lift f B := by
    intro v hv
    cases hh : f v with
    | none => exact mem_union_left _ ((mem_exceptional f v).mpr hh)
    | some i => exact mem_union_right _ ((mem_lift f B v).mpr ⟨i,hMap v hv i hh,hh⟩)
  have hCount := card_le_card hSub
  rw [card_union_of_disjoint (exceptional_disjoint_lift f B),lift_card f m hSize] at hCount
  exact hCount

end OverfullWork.DirectedClusterQuotient

end

-- From OverfullWork.RobustClusterQuotient
section

namespace OverfullWork.RobustClusterQuotient
open Finset DirectedRobustExpansion DirectedClusterQuotient
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

set_option maxHeartbeats 18000000 in
theorem inNeighbours_mono (D : Digraph V) {A B : Finset V} (hSub : A ⊆ B) (v : V) :
    inNeighbours D A v ≤ inNeighbours D B v :=
  card_le_card (filter_subset_filter _ hSub)

set_option maxHeartbeats 18000000 in
theorem neighbour_loss_of_deleted_indegree (D H : Digraph V) (hLe : H ≤ D)
    (L : ℕ) (hLoss : ∀ v,inDegree (D\H) v ≤ L) (A : Finset V) (v : V) :
    inNeighbours D A v ≤ inNeighbours H A v+L := by
  have hPart := DirectedArcSelection.incidence_partition D H hLe A {v}
  simp only [incidences,sum_singleton] at hPart
  have hBound := (inNeighbours_mono (D\H) (subset_univ A) v).trans (hLoss v)
  change inNeighbours (D\H) A v ≤ L at hBound
  omega

end OverfullWork.RobustClusterQuotient

end

-- From OverfullWork.TwoSidedClusterQuotient
section

namespace OverfullWork.TwoSidedClusterQuotient
open Finset DirectedRobustExpansion DirectedClusterQuotient
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

set_option maxHeartbeats 18000000 in
def quotient (D : Digraph V) (f g : V → Option I) : Digraph I where
  Adj i j := ∃ u v,f u=some i ∧ g v=some j ∧ D.Adj u v

set_option maxHeartbeats 18000000 in
theorem inNeighbours_lift_le (D : Digraph V) (f g : V → Option I) (m : ℕ)
    (hF : ∀ i,(cluster f i).card=m) (S : Finset I) (v : V) (j : I) (hv : g v=some j) :
    inNeighbours D (lift f S) v ≤ m*inNeighbours (quotient D f g) S j := by
  let A := (lift f S).filter fun u => D.Adj u v
  let B := S.filter fun i => (quotient D f g).Adj i j
  have hSub : A ⊆ lift f B := by
    intro u hu
    obtain ⟨i,hi,hui⟩ := (mem_lift f S u).mp (mem_filter.mp hu).1
    exact (mem_lift f B u).mpr ⟨i,mem_filter.mpr ⟨hi,⟨u,v,hui,hv,(mem_filter.mp hu).2⟩⟩,hui⟩
  have hCount := card_le_card hSub
  rw [lift_card f m hF] at hCount
  exact hCount

set_option maxHeartbeats 18000000 in
theorem robust_from_host (D H : Digraph V) (f g : V → Option I) (m : ℕ)
    (hm : 0 < m) (hF : ∀ i,(cluster f i).card=m) (hG : ∀ i,(cluster g i).card=m)
    (r t s T L : ℕ) (hRobust : IsRobustAt D r t)
    (hLoss : ∀ A v,g v ≠ none → inNeighbours D A v ≤ inNeighbours H A v+L)
    (hInterval : t ≤ m*T) (hBudget : (exceptional g).card+L+m*s ≤ r) :
    IsRobustAt (quotient H f g) s T := by
  intro S hLo hHi
  have hLiftLo : t ≤ (lift f S).card := by
    rw [lift_card f m hF]
    exact hInterval.trans (Nat.mul_le_mul_left m hLo)
  have hLiftHi : (lift f S).card+t ≤ Fintype.card V := by
    have hMul := Nat.mul_le_mul_left m hHi
    have hOrder := order_eq f m hF
    rw [lift_card f m hF]
    nlinarith only [hMul,hOrder,hInterval]
  have hGrow := hRobust (lift f S) hLiftLo hLiftHi
  rw [lift_card f m hF] at hGrow
  have hMap : ∀ v ∈ neighbourhood D r (lift f S),∀ i,g v=some i →
      i ∈ neighbourhood (quotient H f g) s S := by
    intro v hv i hgi
    have hSource : r ≤ inNeighbours D (lift f S) v := (mem_filter.mp hv).2
    have hPay := hLoss (lift f S) v (by rw [hgi];exact Option.some_ne_none i)
    have hUpper := inNeighbours_lift_le H f g m hF S v i hgi
    have hMul : m*s ≤ m*inNeighbours (quotient H f g) S i := by omega
    exact mem_filter.mpr ⟨mem_univ _,(mul_le_mul_iff_right₀ hm).mp hMul⟩
  have hUpper := card_le_exceptional_add_lift g m hG
    (neighbourhood D r (lift f S)) (neighbourhood (quotient H f g) s S) hMap
  have hMul : m*(S.card+s) ≤ m*(neighbourhood (quotient H f g) s S).card := by
    nlinarith only [hGrow,hUpper,hBudget]
  exact (mul_le_mul_iff_right₀ hm).mp hMul

end OverfullWork.TwoSidedClusterQuotient

end

-- From OverfullWork.NormalizedRobustQuotient
section

namespace OverfullWork.RobustClusterQuotient
open Finset DirectedRobustExpansion DirectedClusterQuotient
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

set_option maxHeartbeats 18000000 in
theorem paper_scale_budgets (f : V → Option I) (m L : ℕ)
    (hSize : ∀ i,(cluster f i).card=m) (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
    (hClusters : 4 ≤ ν*(Fintype.card I:ℝ))
    (hOrderLarge : 2 ≤ τ*(Fintype.card V:ℝ))
    (hException : ((exceptional f).card:ℝ) ≤ (Fintype.card V:ℝ)/4)
    (hLossSmall : ((exceptional f).card:ℝ)+(L:ℝ) ≤ ν*(Fintype.card V:ℝ)/4) :
    ((exceptional f).card:ℝ)+(L:ℝ)+(m:ℝ) ≤ ν*(Fintype.card V:ℝ)/2 ∧
      τ*(Fintype.card V:ℝ)+1 ≤ 2*τ*(m:ℝ)*(Fintype.card I:ℝ) := by
  have hOrder : (Fintype.card V:ℝ)=((exceptional f).card:ℝ)+(m:ℝ)*(Fintype.card I:ℝ) := by
    exact_mod_cast order_eq f m hSize
  have hM := mul_le_mul_of_nonneg_left hClusters (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hνOrder := congrArg (fun x : ℝ => ν*x) hOrder
  have hτOrder := congrArg (fun x : ℝ => τ*x) hOrder
  have hνException := mul_nonneg hν.le (Nat.cast_nonneg (exceptional f).card : (0:ℝ) ≤ (exceptional f).card)
  have hτException := mul_le_mul_of_nonneg_left hException hτ.le
  constructor
  · nlinarith only [hM,hνOrder,hνException,hLossSmall]
  · nlinarith only [hτOrder,hτException,hOrderLarge]

set_option maxHeartbeats 18000000 in
theorem outdegree_loss_of_deleted_outdegree (D H : Digraph V) (hLe : H ≤ D)
    (L : ℕ) (hLoss : ∀ v,outDegree (D\H) v ≤ L) (v : V) :
    outDegree D v ≤ outDegree H v+L := by
  have hPart := DirectedArcSelection.incidence_partition D H hLe {v} univ
  rw [DirectedArcSelection.incidences_outDegree,DirectedArcSelection.incidences_outDegree,
    DirectedArcSelection.incidences_outDegree] at hPart
  have hh := hLoss v
  omega

end OverfullWork.RobustClusterQuotient

end

-- From OverfullWork.TwoSidedRealTransfer
section

namespace OverfullWork.TwoSidedClusterQuotient
open Finset DirectedRobustExpansion DirectedClusterQuotient
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

set_option maxHeartbeats 18000000 in
theorem conditional_neighbour_loss (D H : Digraph V) (hLe : H ≤ D)
    (g : V → Option I) (L : ℕ)
    (hLoss : ∀ v,g v ≠ none → inDegree (D\H) v ≤ L) :
    ∀ A v,g v ≠ none → inNeighbours D A v ≤ inNeighbours H A v+L := by
  intro A v hv
  have hPart := DirectedArcSelection.incidence_partition D H hLe A {v}
  simp only [incidences,sum_singleton] at hPart
  have hBound := (RobustClusterQuotient.inNeighbours_mono (D\H) (subset_univ A) v).trans (hLoss v hv)
  change inNeighbours (D\H) A v ≤ L at hBound
  omega

set_option maxHeartbeats 18000000 in
theorem real_robust_from_host (D H : Digraph V) (hLe : H ≤ D)
    (f g : V → Option I) (m L : ℕ) (hm : 0 < m)
    (hF : ∀ i,(cluster f i).card=m) (hG : ∀ i,(cluster g i).card=m) (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
    (hRobust : IsRealRobust D ν τ) (hLoss : ∀ v,g v ≠ none → inDegree (D\H) v ≤ L)
    (hSmall : ((exceptional g).card:ℝ)+(L:ℝ)+(m:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hInterval : τ*(Fintype.card V:ℝ)+1 ≤ 2*τ*(m:ℝ)*(Fintype.card I:ℝ)) :
    IsRealRobust (quotient H f g) (ν/2) (2*τ) := by
  let r := ⌈ν*(Fintype.card V:ℝ)⌉₊
  let t := ⌈τ*(Fintype.card V:ℝ)⌉₊
  let s := ⌈(ν/2)*(Fintype.card I:ℝ)⌉₊
  let T := ⌈(2*τ)*(Fintype.card I:ℝ)⌉₊
  have hOrder : (Fintype.card V:ℝ)=((exceptional g).card:ℝ)+(m:ℝ)*(Fintype.card I:ℝ) := by
    exact_mod_cast order_eq g m hG
  have hOrderScaled := congrArg (fun x : ℝ => ν*x) hOrder
  have hT : t ≤ m*T := by
    have hSource : (t:ℝ) < τ*(Fintype.card V:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    have hTarget := mul_le_mul_of_nonneg_left (Nat.le_ceil ((2*τ)*(Fintype.card I:ℝ)))
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have hh : (t:ℝ) ≤ (m:ℝ)*(T:ℝ) := by nlinarith only [hSource,hTarget,hInterval]
    exact_mod_cast hh
  have hBudget : (exceptional g).card+L+m*s ≤ r := by
    have hSource : ν*(Fintype.card V:ℝ) ≤ (r:ℝ) := Nat.le_ceil _
    have hTarget : (s:ℝ) < (ν/2)*(Fintype.card I:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    have hScale := mul_le_mul_of_nonneg_left hTarget.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have hPay := mul_nonneg hν.le (Nat.cast_nonneg (exceptional g).card : (0:ℝ) ≤ (exceptional g).card)
    have hh : ((exceptional g).card:ℝ)+(L:ℝ)+(m:ℝ)*(s:ℝ) ≤ (r:ℝ) := by
      nlinarith only [hScale,hSmall,hSource,hOrderScaled,hPay]
    exact_mod_cast hh
  have hInteger := robust_from_host D H f g m hm hF hG r t s T L
    (integer_of_real D ν τ hν.le hRobust)
    (conditional_neighbour_loss D H hLe g L hLoss) hT hBudget
  exact real_of_integer_at_ceil_interval (quotient H f g) s (ν/2) (2*τ) (by positivity)
    hInteger (Nat.le_ceil _)

end OverfullWork.TwoSidedClusterQuotient

end

-- From OverfullWork.DirectedDegreeTrimming
section

namespace OverfullWork.DirectedDegreeTrimming
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V]

end OverfullWork.DirectedDegreeTrimming

end

-- From OverfullWork.DirectedRegularPairs
section

namespace OverfullWork.DirectedRegularPairs
open Finset Real DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V]

end OverfullWork.DirectedRegularPairs

end

-- From OverfullWork.ClusterExceptionalTrimming
section

namespace OverfullWork.DirectedClusterQuotient
open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

end OverfullWork.DirectedClusterQuotient

end

-- From OverfullWork.ClusterOccupancy
section

namespace OverfullWork.DirectedClusterQuotient
open Finset
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

end OverfullWork.DirectedClusterQuotient

end

-- From OverfullWork.ClusterLossRedistribution
section

namespace OverfullWork.DirectedClusterQuotient
open Finset
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

end OverfullWork.DirectedClusterQuotient

end

-- From OverfullWork.ClusterEqualization
section

namespace OverfullWork.DirectedClusterQuotient
open Finset DirectedRegularPairs
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

end OverfullWork.DirectedClusterQuotient

end

-- From OverfullWork.FiniteUniformChunks
section

namespace OverfullWork.DirectedClusterQuotient
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]

end OverfullWork.DirectedClusterQuotient

end

-- From OverfullWork.ChunkedCellPartitions
section

namespace OverfullWork.DirectedClusterQuotient
open Finset
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

set_option maxHeartbeats 18000000 in
noncomputable def mapCells (C : I → Finset V) : V → Option I :=
  fun v => if h : ∃ i,v ∈ C i then some h.choose else none

set_option maxHeartbeats 18000000 in
theorem cluster_mapCells (C : I → Finset V)
    (hDis : ∀ i j,i ≠ j → Disjoint (C i) (C j)) (i : I) : cluster (mapCells C) i=C i := by
  ext v
  rw [mem_cluster]
  by_cases hEx : ∃ j,v ∈ C j
  · simp only [mapCells,dif_pos hEx,Option.some.injEq]
    constructor
    · intro hh;rw [←hh];exact hEx.choose_spec
    · intro hv
      by_contra hNe
      exact disjoint_left.mp (hDis hEx.choose i hNe) hEx.choose_spec hv
  · have hn : v ∉ C i := fun hv => hEx ⟨i,hv⟩
    simp [mapCells,hEx,hn]

end OverfullWork.DirectedClusterQuotient

end

-- From OverfullWork.DirectedEndpointContraction
section

namespace OverfullWork.DirectedEndpointContraction
open Finset DirectedRobustExpansion DirectedClusterQuotient
open scoped Classical
variable {V W : Type*} [Fintype V] [Fintype W]

set_option maxHeartbeats 18000000 in
def contracted (D : Digraph V) (a b : W ↪ V) : Digraph W where
  Adj u v := D.Adj (a u) (b v)

set_option maxHeartbeats 18000000 in
noncomputable def partialIndex (e : W ↪ V) : V → Option W := mapCells fun w => {e w}

set_option maxHeartbeats 18000000 in
theorem partialIndex_cluster (e : W ↪ V) (w : W) : cluster (partialIndex e) w={e w} := by
  apply cluster_mapCells
  intro i j hij
  apply disjoint_left.mpr
  intro v hi hj
  simp only [mem_singleton] at hi hj
  exact hij (e.injective (hi.symm.trans hj))

set_option maxHeartbeats 18000000 in
theorem partialIndex_eq (e : W ↪ V) (v : V) (w : W) : partialIndex e v=some w ↔ v=e w := by
  rw [←mem_cluster,partialIndex_cluster,mem_singleton]

set_option maxHeartbeats 18000000 in
theorem partialIndex_size (e : W ↪ V) : ∀ w,(cluster (partialIndex e) w).card=1 := by
  intro w;rw [partialIndex_cluster,card_singleton]

set_option maxHeartbeats 18000000 in
theorem partialIndex_exceptional (e : W ↪ V) :
    (exceptional (partialIndex e)).card=Fintype.card V-Fintype.card W := by
  have hh := order_eq (partialIndex e) 1 (partialIndex_size e)
  simp only [one_mul] at hh
  omega

set_option maxHeartbeats 18000000 in
theorem quotient_eq_contracted (D : Digraph V) (a b : W ↪ V) :
    TwoSidedClusterQuotient.quotient D (partialIndex a) (partialIndex b)=contracted D a b := by
  ext i j
  constructor
  · rintro ⟨u,v,hu,hv,hAdj⟩
    rw [partialIndex_eq] at hu hv
    subst u;subst v;exact hAdj
  · intro hAdj
    exact ⟨a i,b j,(partialIndex_eq a _ _).mpr rfl,(partialIndex_eq b _ _).mpr rfl,hAdj⟩

set_option maxHeartbeats 18000000 in
theorem indegree_loss (D : Digraph V) (a b : W ↪ V) (w : W) :
    inDegree D (b w) ≤ inDegree (contracted D a b) w+(Fintype.card V-Fintype.card W) := by
  have hh := card_le_exceptional_add_lift (partialIndex a) 1 (partialIndex_size a)
    (univ.filter fun u => D.Adj u (b w))
    (univ.filter fun i => (contracted D a b).Adj i w) (by
      intro u hu i hi
      rw [partialIndex_eq] at hi
      subst u
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩)
  rw [partialIndex_exceptional,one_mul] at hh
  change inDegree D (b w) ≤ _+inDegree (contracted D a b) w at hh
  omega

set_option maxHeartbeats 18000000 in
theorem outdegree_loss (D : Digraph V) (a b : W ↪ V) (w : W) :
    outDegree D (a w) ≤ outDegree (contracted D a b) w+(Fintype.card V-Fintype.card W) := by
  have hh := card_le_exceptional_add_lift (partialIndex b) 1 (partialIndex_size b)
    (univ.filter fun u => D.Adj (a w) u)
    (univ.filter fun j => (contracted D a b).Adj w j) (by
      intro u hu j hj
      rw [partialIndex_eq] at hj
      subst u
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩)
  rw [partialIndex_exceptional,one_mul] at hh
  change outDegree D (a w) ≤ _+outDegree (contracted D a b) w at hh
  omega

end OverfullWork.DirectedEndpointContraction

end

-- From OverfullWork.LooplessEndpointContraction
section

namespace OverfullWork.DirectedEndpointContraction
open Finset DirectedRobustExpansion DirectedClusterQuotient
open scoped Classical
variable {V W : Type*} [Fintype V] [Fintype W]

set_option maxHeartbeats 18000000 in
def withoutMatchedArcs (D : Digraph V) (a b : W ↪ V) : Digraph V where
  Adj u v := D.Adj u v ∧ ¬∃ w,u=a w ∧ v=b w

set_option maxHeartbeats 18000000 in
def looplessContracted (D : Digraph V) (a b : W ↪ V) : Digraph W where
  Adj i j := i ≠ j ∧ D.Adj (a i) (b j)

set_option maxHeartbeats 18000000 in
theorem withoutMatchedArcs_le (D : Digraph V) (a b : W ↪ V) : withoutMatchedArcs D a b ≤ D :=
  fun _ _ h => h.1

set_option maxHeartbeats 18000000 in
theorem matched_indegree_loss (D : Digraph V) (a b : W ↪ V) (v : V) :
    inDegree (D\withoutMatchedArcs D a b) v ≤ 1 := by
  letI : DecidableRel (D\withoutMatchedArcs D a b).Adj := fun _ _ => Classical.propDecidable _
  unfold inDegree inNeighbours
  apply card_le_one.mpr
  intro u hu u' hu'
  obtain ⟨_,hD,hNot⟩ := mem_filter.mp hu
  obtain ⟨_,hD',hNot'⟩ := mem_filter.mp hu'
  have hMatch : ∃ w,u=a w ∧ v=b w := by by_contra hh;exact hNot ⟨hD,hh⟩
  have hMatch' : ∃ w,u'=a w ∧ v=b w := by by_contra hh;exact hNot' ⟨hD',hh⟩
  obtain ⟨w,rfl,hw⟩ := hMatch
  obtain ⟨w',rfl,hw'⟩ := hMatch'
  exact congrArg a (b.injective (hw.symm.trans hw'))

set_option maxHeartbeats 18000000 in
theorem matched_outdegree_loss (D : Digraph V) (a b : W ↪ V) (v : V) :
    outDegree (D\withoutMatchedArcs D a b) v ≤ 1 := by
  letI : DecidableRel (D\withoutMatchedArcs D a b).Adj := fun _ _ => Classical.propDecidable _
  unfold outDegree
  apply card_le_one.mpr
  intro u hu u' hu'
  obtain ⟨_,hD,hNot⟩ := mem_filter.mp hu
  obtain ⟨_,hD',hNot'⟩ := mem_filter.mp hu'
  have hMatch : ∃ w,v=a w ∧ u=b w := by by_contra hh;exact hNot ⟨hD,hh⟩
  have hMatch' : ∃ w,v=a w ∧ u'=b w := by by_contra hh;exact hNot' ⟨hD',hh⟩
  obtain ⟨w,hw,rfl⟩ := hMatch
  obtain ⟨w',hw',rfl⟩ := hMatch'
  exact congrArg b (a.injective (hw.symm.trans hw'))

set_option maxHeartbeats 18000000 in
theorem quotient_eq_loopless (D : Digraph V) (a b : W ↪ V) :
    TwoSidedClusterQuotient.quotient (withoutMatchedArcs D a b) (partialIndex a) (partialIndex b)=
      looplessContracted D a b := by
  ext i j
  constructor
  · rintro ⟨u,v,hu,hv,hD,hNot⟩
    rw [partialIndex_eq] at hu hv
    subst u;subst v
    exact ⟨fun hh => hNot ⟨i,rfl,congrArg b hh.symm⟩,hD⟩
  · rintro ⟨hij,hD⟩
    refine ⟨a i,b j,(partialIndex_eq a _ _).mpr rfl,(partialIndex_eq b _ _).mpr rfl,hD,?_⟩
    rintro ⟨w,ha,hb⟩
    exact hij ((a.injective ha).trans (b.injective hb).symm)

set_option maxHeartbeats 18000000 in
theorem robust_loopless_contracted (D : Digraph V) (a b : W ↪ V) (ν τ : ℝ)
    (hν : 0 < ν) (hτ : 0 < τ) (hRobust : IsRealRobust D ν τ)
    (hClusters : 4 ≤ ν*(Fintype.card W:ℝ)) (hOrder : 2 ≤ τ*(Fintype.card V:ℝ))
    (hDeficit : ((Fintype.card V-Fintype.card W:ℕ):ℝ) ≤ (Fintype.card V:ℝ)/4)
    (hLoss : ((Fintype.card V-Fintype.card W:ℕ):ℝ)+1 ≤ ν*(Fintype.card V:ℝ)/4) :
    IsRealRobust (looplessContracted D a b) (ν/2) (2*τ) := by
  let f := partialIndex a
  let g := partialIndex b
  let H := withoutMatchedArcs D a b
  have hG := partialIndex_size b
  have hException : ((exceptional g).card:ℝ) ≤ (Fintype.card V:ℝ)/4 := by
    simpa only [g,partialIndex_exceptional] using hDeficit
  have hSmall : ((exceptional g).card:ℝ)+(1:ℕ) ≤ ν*(Fintype.card V:ℝ)/4 := by
    simpa only [g,partialIndex_exceptional,Nat.cast_one] using hLoss
  obtain ⟨hPaid,hInterval⟩ := RobustClusterQuotient.paper_scale_budgets g 1 1 hG ν τ hν hτ
    hClusters hOrder hException hSmall
  have hR := TwoSidedClusterQuotient.real_robust_from_host D H (withoutMatchedArcs_le D a b) f g 1 1 (by omega)
    (partialIndex_size a) hG ν τ hν hτ hRobust (fun v _ => matched_indegree_loss D a b v) hPaid hInterval
  rw [quotient_eq_loopless] at hR
  exact hR

set_option maxHeartbeats 18000000 in
theorem loopless_indegree_loss (D : Digraph V) (a b : W ↪ V) (w : W) :
    inDegree D (b w) ≤ inDegree (looplessContracted D a b) w+(Fintype.card V-Fintype.card W)+1 := by
  let H := withoutMatchedArcs D a b
  have hLoss := RobustClusterQuotient.neighbour_loss_of_deleted_indegree D H
    (withoutMatchedArcs_le D a b) 1 (matched_indegree_loss D a b) univ (b w)
  change inDegree D (b w) ≤ inDegree H (b w)+1 at hLoss
  have hCount := indegree_loss H a b w
  have hEq := quotient_eq_loopless D a b
  rw [quotient_eq_contracted] at hEq
  change contracted H a b=looplessContracted D a b at hEq
  rw [hEq] at hCount
  omega

set_option maxHeartbeats 18000000 in
theorem loopless_outdegree_loss (D : Digraph V) (a b : W ↪ V) (w : W) :
    outDegree D (a w) ≤ outDegree (looplessContracted D a b) w+(Fintype.card V-Fintype.card W)+1 := by
  let H := withoutMatchedArcs D a b
  have hLoss := RobustClusterQuotient.outdegree_loss_of_deleted_outdegree D H
    (withoutMatchedArcs_le D a b) 1 (matched_outdegree_loss D a b) (a w)
  have hCount := outdegree_loss H a b w
  have hEq := quotient_eq_loopless D a b
  rw [quotient_eq_contracted] at hEq
  change contracted H a b=looplessContracted D a b at hEq
  rw [hEq] at hCount
  omega

set_option maxHeartbeats 18000000 in
theorem semidegrees_loopless_contracted (D : Digraph V) (a b : W ↪ V) (α : ℝ)
    (hα : 0 ≤ α) (hIn : ∀ v,α*(Fintype.card V:ℝ) ≤ (inDegree D v:ℝ))
    (hOut : ∀ v,α*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ))
    (hSmall : ((Fintype.card V-Fintype.card W:ℕ):ℝ)+1 ≤ α*(Fintype.card V:ℝ)/2) :
    (∀ w,(α/2)*(Fintype.card W:ℝ) ≤ (inDegree (looplessContracted D a b) w:ℝ)) ∧
    (∀ w,(α/2)*(Fintype.card W:ℝ) ≤ (outDegree (looplessContracted D a b) w:ℝ)) := by
  have hCard : (Fintype.card W:ℝ) ≤ (Fintype.card V:ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective a a.injective
  have hScale := mul_le_mul_of_nonneg_left hCard hα
  constructor
  · intro w
    have hh : (inDegree D (b w):ℝ) ≤ (inDegree (looplessContracted D a b) w:ℝ)+((Fintype.card V-Fintype.card W:ℕ):ℝ)+1 := by
      exact_mod_cast loopless_indegree_loss D a b w
    have hMin := hIn (b w)
    linarith only [hh,hMin,hSmall,hScale]
  · intro w
    have hh : (outDegree D (a w):ℝ) ≤ (outDegree (looplessContracted D a b) w:ℝ)+((Fintype.card V-Fintype.card W:ℕ):ℝ)+1 := by
      exact_mod_cast loopless_outdegree_loss D a b w
    have hMin := hOut (a w)
    linarith only [hh,hMin,hSmall,hScale]

end OverfullWork.DirectedEndpointContraction

end

-- From OverfullWork.DirectedHamiltonFromAbsorber
section

namespace OverfullWork.DirectedAbsorbingLadder

open Finset DirectedRobustExpansion DirectedPrefactor DirectedEndpointContraction
open scoped Classical
variable {V : Type*} [Fintype V]

theorem AbsorbingCycle.hamilton_of_robust (D : Digraph V) (ν τ γ : ℝ) {d : ℕ}
    (C : AbsorbingCycle D d)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτγ : 16*τ ≤ γ) (hγ : γ ≤ 1)
    (hRobust : IsRealRobust D ν τ)
    (hIn : ∀ v, γ*(Fintype.card V:ℝ) ≤ (inDegree D v:ℝ))
    (hOut : ∀ v, γ*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ))
    (hReserve : (C.vertices.length:ℝ)+1 ≤ ν*(Fintype.card V:ℝ)/4)
    (hN : 32 ≤ ν*(Fintype.card V:ℝ))
    (hBig : 128 ≤ (ν/2)^3*((Fintype.card V:ℝ)/2))
    (hRound : 4 ≤ (ν^2/32)*((Fintype.card V:ℝ)/2))
    (hd : 4/(ν^2/32) ≤ (d:ℝ)) :
    ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧ T.head? = some C.root ∧
      (T ++ [C.root]).IsChain D.Adj := by
  classical
  let E := C.vertices.toFinset
  let X := (univ : Finset V) \ E
  let W := ↥X
  let e : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hRange : ∀ x, x ∈ Set.range e ↔ x ∉ C.vertices := by
    intro x
    constructor
    · rintro ⟨w, rfl⟩ hw
      exact (mem_sdiff.mp w.prop).2 (List.mem_toFinset.mpr hw)
    · intro hw
      exact ⟨⟨x, mem_sdiff.mpr ⟨mem_univ _, fun h => hw (List.mem_toFinset.mp h)⟩⟩, rfl⟩
  have hCard : Fintype.card W = Fintype.card V-E.card := by
    exact (Fintype.card_coe X).trans (card_univ_sdiff E)
  have hEq : (Fintype.card W:ℝ)+(E.card:ℝ) = (Fintype.card V:ℝ) := by
    have h := card_le_univ E
    exact_mod_cast (show Fintype.card W+E.card = Fintype.card V by omega)
  have hDef : Fintype.card V-Fintype.card W = E.card := by
    have h := card_le_univ E
    omega
  have hEC : E.card = C.vertices.length := List.toFinset_card_of_nodup C.simple
  have hLoss : (E.card:ℝ)+1 ≤ ν*(Fintype.card V:ℝ)/4 := by rwa [hEC]
  have hν1 : ν ≤ 1 := by linarith only [hντ, hτγ, hν, hγ]
  have hνγ : ν ≤ γ := by linarith only [hντ, hτγ, hν]
  have hνScale := mul_le_mul_of_nonneg_right hν1 (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)
  have hγScale := mul_le_mul_of_nonneg_right hνγ (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)
  have hτScale := mul_le_mul_of_nonneg_right hντ (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)
  have hW : (Fintype.card V:ℝ)/2 ≤ (Fintype.card W:ℝ) := by linarith only [hEq, hLoss, hνScale]
  have hWν := mul_le_mul_of_nonneg_left hW hν.le
  have hR := robust_loopless_contracted D e e ν τ hν (hν.trans_le hντ) hRobust
    (by linarith only [hWν, hN]) (by linarith only [hτScale, hN])
    (by rw [hDef]; linarith only [hLoss, hνScale])
    (by rw [hDef]; exact hLoss)
  obtain ⟨hMinIn, hMinOut⟩ := semidegrees_loopless_contracted D e e γ
    (hν.le.trans hνγ) hIn hOut (by rw [hDef]; linarith only [hLoss, hγScale, hN])
  let ξ := ν^2/32
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξEq : ξ = (ν/2)^2/8 := by dsimp [ξ]; ring
  have hξBound : ξ ≤ ν/32 := by dsimp [ξ]; nlinarith [mul_le_mul_of_nonneg_left hν1 hν.le]
  have hDegree : 2*τ+ξ+γ/8 ≤ γ/2 := by linarith only [hξBound, hντ, hτγ, hν]
  have hPaid := mul_le_mul_of_nonneg_right hDegree (Nat.cast_nonneg (Fintype.card W) : (0:ℝ) ≤ _)
  have hWγ := mul_le_mul_of_nonneg_left hW (hν.le.trans hνγ)
  have hMargin : 2 ≤ (γ/8)*(Fintype.card W:ℝ) := by linarith only [hWγ, hγScale, hN]
  obtain ⟨σ, hEdge, hCount⟩ := exists_factor_with_few_cycles (looplessContracted D e e)
    (ν/2) (2*τ) ξ (by positivity) (by linarith only [hν1]) (by linarith only [hν,hντ])
    hξ hξEq.le (hBig.trans (mul_le_mul_of_nonneg_left hW (by positivity)))
    (hRound.trans (mul_le_mul_of_nonneg_left hW hξ.le)) hR
    (fun w => by have := hMinIn w; linarith only [this, hPaid, hMargin])
    (fun w => by have := hMinOut w; linarith only [this, hPaid, hMargin])
  exact C.hamilton_of_residual_factor e hRange σ (fun w => (hEdge w).2)
    (by exact_mod_cast hCount.trans hd)

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedCoveringPairs
section

namespace OverfullWork.DirectedCoveringPairs

open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V]

def Covers (D : Digraph V) (p x : V × V) : Prop := D.Adj p.1 x.1 ∧ D.Adj x.2 p.2

noncomputable def used (S : Finset (V × V)) : Finset V := S.image Prod.fst ∪ S.image Prod.snd

def DisjointPairs (S : Finset (V × V)) : Prop :=
  (∀ p ∈ S, p.1 ≠ p.2) ∧
    (S : Set (V × V)).Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

private noncomputable def available (S : Finset (V × V)) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ p.1 ∉ used S ∧ p.2 ∉ used S

omit [Fintype V] in
private theorem used_le (S : Finset (V × V)) : (used S).card ≤ 2*S.card := by
  exact (card_union_le _ _).trans (by simpa [two_mul] using Nat.add_le_add card_image_le card_image_le)

private theorem outside_of_available {S : Finset (V × V)} {p : V × V} (h : p ∈ available S) :
    p ∉ S := by
  intro hp
  exact (mem_filter.mp h).2.2.1 (mem_union_left _ (mem_image_of_mem _ hp))

private theorem disjoint_insert {S : Finset (V × V)} {p : V × V} (h : p ∈ available S)
    (hS : DisjointPairs S) : DisjointPairs (insert p S) := by
  obtain ⟨hne, hleft, hright⟩ := (mem_filter.mp h).2
  have hNew : ∀ q ∈ S, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro q hq
    have h₁ : q.1 ∈ used S := mem_union_left _ (mem_image_of_mem _ hq)
    have h₂ : q.2 ∈ used S := mem_union_right _ (mem_image_of_mem _ hq)
    exact ⟨fun he => hleft (he.symm ▸ h₁), fun he => hleft (he.symm ▸ h₂),
      fun he => hright (he.symm ▸ h₁), fun he => hright (he.symm ▸ h₂)⟩
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hne
    · exact hS.1 q hq
  · intro q hq x hx hqx
    rcases mem_insert.mp hq with rfl|hqS
    · exact hNew _ (mem_of_mem_insert_of_ne hx hqx.symm)
    · rcases mem_insert.mp hx with rfl|hxS
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hNew _ hqS
        exact ⟨h₁.symm, h₃.symm, h₂.symm, h₄.symm⟩
      · exact hS.2 hqS hxS hqx

private theorem available_cover_count (D : Digraph V) (S : Finset (V × V)) (x : V × V) (g : ℕ)
    (hIn : (used S).card+g ≤ inDegree D x.1) (hOut : (used S).card+g ≤ outDegree D x.2) :
    g*(g-1) ≤ ((available S).filter fun p => Covers D p x).card := by
  let A := (univ.filter fun u => D.Adj u x.1) \ used S
  let B := (univ.filter fun v => D.Adj x.2 v) \ used S
  have hA : g ≤ A.card := by
    have h := card_le_card_sdiff_add_card
      (s := univ.filter fun u => D.Adj u x.1) (t := used S)
    change inDegree D x.1 ≤ A.card+(used S).card at h
    omega
  have hB : g ≤ B.card := by
    have h := card_le_card_sdiff_add_card
      (s := univ.filter fun v => D.Adj x.2 v) (t := used S)
    change outDegree D x.2 ≤ B.card+(used S).card at h
    omega
  let rows := fun u => (B.erase u).image (Prod.mk u)
  have hRows : ((A : Set V)).PairwiseDisjoint rows := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr ?_
    intro p hu hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hu
    obtain ⟨b, _, hb⟩ := mem_image.mp hv
    exact huv (congrArg Prod.fst hb).symm
  have hEach : ∀ u ∈ A, g-1 ≤ (rows u).card := by
    intro u _
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    have h := (pred_card_le_card_erase (s := B) (a := u))
    omega
  have hSub : A.biUnion rows ⊆ (available S).filter (fun p => Covers D p x) := by
    intro p hp
    obtain ⟨u, hu, hp⟩ := mem_biUnion.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    obtain ⟨hvu, hvB⟩ := mem_erase.mp hv
    obtain ⟨huD, huS⟩ := mem_sdiff.mp hu
    obtain ⟨hvD, hvS⟩ := mem_sdiff.mp hvB
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvu.symm, huS, hvS⟩,
      (mem_filter.mp huD).2, (mem_filter.mp hvD).2⟩
  apply le_trans _ (card_le_card hSub)
  rw [card_biUnion hRows]
  have hSum : A.card*(g-1) ≤ ∑ u ∈ A, (rows u).card := by
    simpa using (sum_le_sum hEach :
      (∑ _u ∈ A, (g-1)) ≤ ∑ u ∈ A, (rows u).card)
  exact (Nat.mul_le_mul_right _ hA).trans hSum

private noncomputable def weight (D : Digraph V) (S : Finset (V × V)) (x : V × V) : ℝ :=
  (1/2:ℝ)^((S.filter fun p => Covers D p x).card)

private noncomputable def total (D : Digraph V) (S : Finset (V × V)) : ℝ :=
  ∑ x : V × V, weight D S x

private noncomputable def gain (D : Digraph V) (S : Finset (V × V)) (p : V × V) : ℝ :=
  ∑ x : V × V, if Covers D p x then weight D S x else 0

private theorem choose_pair [Nonempty V] (D : Digraph V) (S : Finset (V × V)) (g : ℕ) (δ : ℝ)
    (hg : 2 ≤ g) (hδ : 0 ≤ δ)
    (hDensity : δ*(Fintype.card V:ℝ)^2 ≤ (g:ℝ)*(g-1))
    (hIn : ∀ x, (used S).card+g ≤ inDegree D x)
    (hOut : ∀ x, (used S).card+g ≤ outDegree D x) :
    ∃ p ∈ available S, δ*total D S ≤ gain D S p := by
  let A := available S
  have hCount : ∀ x : V × V, g*(g-1) ≤ (A.filter (fun p => Covers D p x)).card :=
    fun x => available_cover_count D S x g (hIn x.1) (hOut x.2)
  have hA : A.Nonempty := by
    let x : V := Classical.choice ‹Nonempty V›
    have h := hCount (x,x)
    have hp : 0 < g*(g-1) := Nat.mul_pos (by omega) (by omega)
    exact (card_pos.mp (hp.trans_le h)).mono (filter_subset _ _)
  have hTotal : 0 ≤ total D S := sum_nonneg (fun _ _ => by unfold weight; positivity)
  have hCard : (A.card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by
    have h := card_le_univ A
    rw [Fintype.card_prod] at h
    exact_mod_cast (show A.card ≤ (Fintype.card V)^2 by simpa [pow_two] using h)
  have hBound : δ*(A.card:ℝ) ≤ (g:ℝ)*(g-1) :=
    (mul_le_mul_of_nonneg_left hCard hδ).trans hDensity
  have hSum : (A.card:ℝ)*(δ*total D S) ≤ ∑ p ∈ A, gain D S p := by
    unfold gain
    rw [sum_comm]
    calc
      _ = ∑ x : V × V, (δ*(A.card:ℝ))*weight D S x := by
        rw [← mul_sum]
        unfold total
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hCounts : (g:ℝ)*(g-1) ≤ ((A.filter (fun p => Covers D p x)).card:ℝ) := by
          have hg' : 1 ≤ g := by omega
          exact_mod_cast (hCount x : g*(g-1) ≤ _)
        exact mul_le_mul_of_nonneg_right (hBound.trans hCounts) (by unfold weight; positivity)
  by_contra h
  push Not at h
  have hlt := sum_lt_sum_of_nonempty hA (fun p hp => h p hp)
  simp only [sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hSum) hlt

private theorem total_insert (D : Digraph V) (S : Finset (V × V)) (p : V × V) (hp : p ∉ S) :
    total D (insert p S) = total D S - gain D S p/2 := by
  have hWeight : ∀ x : V × V, weight D (insert p S) x =
      weight D S x - (if Covers D p x then weight D S x else 0)/2 := by
    intro x
    by_cases h : Covers D p x
    · have hn : p ∉ S.filter (fun q => Covers D q x) := fun h => hp (mem_filter.mp h).1
      simp only [weight, filter_insert, if_pos h, card_insert_of_notMem hn, pow_succ]
      ring
    · simp [weight, filter_insert, h]
  unfold total gain
  simp only [div_eq_mul_inv]
  rw [sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl (fun x _ => by simpa only [div_eq_mul_inv] using hWeight x)

theorem exists_disjoint_cover [Nonempty V] (D : Digraph V) (m d g : ℕ) (δ : ℝ)
    (hg : 2 ≤ g) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hDensity : δ*(Fintype.card V:ℝ)^2 ≤ (g:ℝ)*(g-1))
    (hIn : ∀ v, 2*m+g ≤ inDegree D v) (hOut : ∀ v, 2*m+g ≤ outDegree D v)
    (hSmall : (Fintype.card V:ℝ)^2*(1-δ/2)^m < (1/2:ℝ)^d) :
    ∃ S : Finset (V × V), S.card = m ∧ DisjointPairs S ∧
      ∀ x : V × V, d ≤ (S.filter fun p => Covers D p x).card := by
  have hNonneg : 0 ≤ 1-δ/2 := by linarith
  have hMain : ∀ k ≤ m, ∃ S : Finset (V × V), S.card = k ∧ DisjointPairs S ∧
      total D S ≤ (Fintype.card V:ℝ)^2*(1-δ/2)^k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, rfl, by simp [DisjointPairs], by simp [total, weight, Fintype.card_prod, pow_two]⟩
    | succ k ih =>
      intro hk
      obtain ⟨S, hCard, hDisj, hTotal⟩ := ih (by omega)
      have hUsed := used_le S
      obtain ⟨p, hp, hGain⟩ := choose_pair D S g δ hg hδ hDensity
        (fun v => by have := hIn v; omega) (fun v => by have := hOut v; omega)
      have hNo := outside_of_available hp
      refine ⟨insert p S, by rw [card_insert_of_notMem hNo, hCard], disjoint_insert hp hDisj, ?_⟩
      rw [total_insert D S p hNo, pow_succ (1-δ/2) k, ← mul_assoc]
      calc
        total D S - gain D S p/2 ≤ total D S*(1-δ/2) := by linarith only [hGain]
        _ ≤ _ := mul_le_mul_of_nonneg_right hTotal hNonneg
  obtain ⟨S, hCard, hDisj, hTotal⟩ := hMain m le_rfl
  refine ⟨S, hCard, hDisj, fun x => ?_⟩
  by_contra h
  have hPow : (1/2:ℝ)^d ≤ weight D S x := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hw : weight D S x ≤ total D S :=
    single_le_sum (f := weight D S) (fun _ _ => by unfold weight; positivity) (mem_univ x)
  exact (not_lt_of_ge (hPow.trans (hw.trans hTotal))) hSmall

end OverfullWork.DirectedCoveringPairs

end

-- From OverfullWork.DirectedDisjointLadders
section

namespace OverfullWork.DirectedAbsorbingLadder
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V] {ι : Type*}

omit [Fintype V] in
private theorem disjoint_of_avoids_union {A B Z : Finset V} (h : Disjoint A (Z ∪ B)) :
    Disjoint A B :=
  disjoint_left.mpr (fun _ ha hb => disjoint_left.mp h ha (mem_union_right _ hb))

theorem exists_disjoint_ladders (D : Digraph V) {r s t r' L P B : ℕ}
    (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t)
    (hRevBudget : s*Fintype.card V ≤ r*(r-s))
    (hIn : ∀ v, 2*t+s ≤ inDegree D v) (hOut : ∀ v, 2*t+s ≤ outDegree D v)
    (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hL : Fintype.card V/r'+4 ≤ L)
    (hP : Fintype.card V/s+8 ≤ P) (hB : P+P/4*L ≤ B)
    (M : Finset V) (x y : ι → V) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (hMarks : ∀ i, x i ∈ M ∧ y i ∈ M) :
    ∀ (I : Finset ι) (Z : Finset V),
      (∀ i ∈ I, x i ∉ Z ∧ y i ∉ Z) →
      Z.card+M.card+I.card*B+P ≤ s →
      Z.card+M.card+I.card*B+B+r' ≤ r →
      (∀ w, t+Z.card+M.card+I.card*B+B ≤ outDegree D w) →
      ∃ F : (i : ι) → Option (Σ q, Ladder D (x i) (y i) q),
        (∀ i ∈ I, ∃ q, ∃ A : Ladder D (x i) (y i) q,
          F i = some ⟨q, A⟩ ∧ 4*q+2 ≤ P ∧ A.vertices.card ≤ B ∧
          Disjoint A.vertices Z ∧ ∀ v ∈ A.vertices, v ∈ M → v = x i ∨ v = y i) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          ∀ a b, F i = some a → F j = some b → Disjoint a.2.vertices b.2.vertices) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro Z _ _ _ _
    exact ⟨fun _ => none, by simp, by simp⟩
  | @insert i I hi ih =>
    intro Z hEnds hSpine hRoute hOutRoute
    let W := Z ∪ ((M.erase (x i)).erase (y i))
    have hW : W.card ≤ Z.card+M.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_erase_le.trans card_erase_le) _)
    have hxW : x i ∉ W := by simp [W, (hEnds i (mem_insert_self _ _)).1]
    have hyW : y i ∉ W := by simp [W, (hEnds i (mem_insert_self _ _)).2]
    have hBL : (Fintype.card V/s+8)+(Fintype.card V/s+8)/4*L ≤ B := by
      exact (Nat.add_le_add hP (Nat.mul_le_mul_right L (Nat.div_le_div_right hP))).trans hB
    obtain ⟨q, hSize, A, hCard, hAvoid⟩ :=
      exists_ladder_avoiding D hs hsr hrt hRevBudget hIn hOut hRobust hr' hL
        W (x i) (y i) hxW hyW (hxy i i)
        (by have := Nat.zero_le ((insert i I).card*B); omega)
        (by have := Nat.zero_le ((insert i I).card*B); omega)
        (fun v => by have := hOutRoute v; omega)
    have hCard' : A.vertices.card ≤ B := by
      have hq : q ≤ P/4 := by omega
      exact hCard.trans ((Nat.add_le_add (hSize.trans hP) (Nat.mul_le_mul_right L hq)).trans hB)
    have hMeet : ∀ v ∈ A.vertices, v ∈ M → v = x i ∨ v = y i := by
      intro v hv hm
      by_contra h
      push Not at h
      exact disjoint_left.mp hAvoid hv
        (mem_union_right _ (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, hm⟩⟩))
    let Z' := Z ∪ A.vertices
    have hPaid : Z'.card+M.card+I.card*B ≤ Z.card+M.card+(insert i I).card*B := by
      have hZ' := (card_union_le Z A.vertices).trans (Nat.add_le_add_left hCard' _)
      change Z'.card ≤ Z.card+B at hZ'
      rw [card_insert_of_notMem hi, Nat.succ_mul]
      omega
    have hEnds' : ∀ j ∈ I, x j ∉ Z' ∧ y j ∉ Z' := by
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      obtain ⟨hjx, hjy⟩ := hEnds j (mem_insert_of_mem hj)
      constructor
      · intro hh
        rcases mem_union.mp hh with hz|ha
        · exact hjx hz
        · rcases hMeet _ ha (hMarks j).1 with he|he
          · exact hji (hx he)
          · exact hxy j i he
      · intro hh
        rcases mem_union.mp hh with hz|ha
        · exact hjy hz
        · rcases hMeet _ ha (hMarks j).2 with he|he
          · exact hxy i j he.symm
          · exact hji (hy he)
    obtain ⟨F, hF, hDisj⟩ := ih Z' hEnds' (by omega) (by omega)
      (fun v => by have := hOutRoute v; omega)
    refine ⟨Function.update F i (some ⟨q, A⟩), ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hjI
      · exact ⟨q, A, Function.update_self .., hSize.trans hP, hCard',
          disjoint_left.mpr (fun _ ha hz => disjoint_left.mp hAvoid ha (mem_union_left _ hz)),
          hMeet⟩
      · have hji : j ≠ i := fun h => hi (h ▸ hjI)
        obtain ⟨q', A', hEq, hSize', hCardA', hD, hM⟩ := hF j hjI
        exact ⟨q', A', (Function.update_of_ne hji ..).trans hEq, hSize', hCardA',
          disjoint_left.mpr (fun _ ha hz => disjoint_left.mp hD ha (mem_union_left _ hz)), hM⟩
    · have hCross : ∀ j ∈ I, ∀ b, F j = some b → Disjoint b.2.vertices A.vertices := by
        intro j hj b hb
        obtain ⟨q', A', he, _, _, hD, _⟩ := hF j hj
        have hb' : b = ⟨q', A'⟩ := Option.some.inj (hb.symm.trans he)
        subst b
        exact disjoint_of_avoids_union hD
      intro j hj k hk hjk a b ha hb
      rcases mem_insert.mp hj with rfl|hjI
      · have hkI := mem_of_mem_insert_of_ne hk (Ne.symm hjk)
        rw [Function.update_self] at ha
        rw [Function.update_of_ne (Ne.symm hjk)] at hb
        obtain rfl := Option.some.inj ha.symm
        exact (hCross k hkI b hb).symm
      · rcases mem_insert.mp hk with rfl|hkI
        · rw [Function.update_of_ne hjk] at ha
          rw [Function.update_self] at hb
          obtain rfl := Option.some.inj hb.symm
          exact hCross j hjI a ha
        · have hji : j ≠ i := fun h => hi (h ▸ hjI)
          have hki : k ≠ i := fun h => hi (h ▸ hkI)
          rw [Function.update_of_ne hji] at ha
          rw [Function.update_of_ne hki] at hb
          exact hDisj j hjI k hkI hjk a b ha hb

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedRobustAbsorber
section

namespace OverfullWork.DirectedAbsorbingLadder

open Finset DirectedRobustExpansion DirectedCoveringPairs
open scoped Classical
variable {V : Type*} [Fintype V] [Nonempty V]

set_option maxHeartbeats 4000000 in
theorem exists_robust_absorbing_cycle (D : Digraph V) {m d g r s t r' L P B : ℕ} (δ : ℝ)
    (hm : 0 < m) (hg : 2 ≤ g) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hDensity : δ*(Fintype.card V:ℝ)^2 ≤ (g:ℝ)*(g-1))
    (hCoverIn : ∀ v, 2*m+g ≤ inDegree D v) (hCoverOut : ∀ v, 2*m+g ≤ outDegree D v)
    (hSmall : (Fintype.card V:ℝ)^2*(1-δ/2)^m < (1/2:ℝ)^d)
    (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t)
    (hRevBudget : s*Fintype.card V ≤ r*(r-s))
    (hIn : ∀ v, 2*t+s ≤ inDegree D v) (hOut : ∀ v, 2*t+s ≤ outDegree D v)
    (hRobust : IsRobustAt D r t) (hr' : 0 < r') (hL : Fintype.card V/r'+4 ≤ L)
    (hP : Fintype.card V/s+8 ≤ P) (hB : P+P/4*L ≤ B)
    (hSpine : 2*m+m*B+P ≤ s)
    (hLadders : 2*m+m*B+B+r' ≤ r)
    (hConnect : m*B+m*(P/4+1)*L+r' ≤ r)
    (hOutLadders : ∀ v, t+2*m+m*B+B ≤ outDegree D v)
    (hOutConnect : ∀ v, t+m*B+m*(P/4+1)*L ≤ outDegree D v) :
    ∃ C : AbsorbingCycle D d, C.vertices.length ≤ m*B+m*(P/4+1)*L := by
  classical
  obtain ⟨S, hSize, hDisj, hCov⟩ :=
    exists_disjoint_cover D m d g δ hg hδ hδ' hDensity hCoverIn hCoverOut hSmall
  let J := {p : V × V // p ∈ S}
  let _ : Nonempty J :=
    ⟨⟨(card_pos.mp (hSize.symm ▸ hm)).choose, (card_pos.mp (hSize.symm ▸ hm)).choose_spec⟩⟩
  have hJ : Fintype.card J = m := (Fintype.card_coe S).trans hSize
  let x : J → V := fun p => p.val.1
  let y : J → V := fun p => p.val.2
  have hPair : ∀ p q : J, p ≠ q →
      x p ≠ x q ∧ x p ≠ y q ∧ y p ≠ x q ∧ y p ≠ y q :=
    fun p q hn => hDisj.2 p.prop q.prop (fun he => hn (Subtype.ext he))
  have hx : Function.Injective x := by
    intro p q he
    by_contra hn
    exact (hPair p q hn).1 he
  have hy : Function.Injective y := by
    intro p q he
    by_contra hn
    exact (hPair p q hn).2.2.2 he
  have hxy : ∀ p q, x p ≠ y q := by
    intro p q
    by_cases h : p = q
    · subst q
      exact hDisj.1 p.val p.prop
    · exact (hPair p q h).2.1
  have hUsed : (used S).card ≤ 2*m :=
    (card_union_le _ _).trans (by
      have he : (S.image Prod.fst).card+(S.image Prod.snd).card ≤ S.card+S.card :=
        Nat.add_le_add card_image_le card_image_le
      rwa [hSize, ← two_mul] at he)
  have hMarks : ∀ p, x p ∈ used S ∧ y p ∈ used S := fun p =>
    ⟨mem_union_left _ (mem_image_of_mem _ p.prop), mem_union_right _ (mem_image_of_mem _ p.prop)⟩
  obtain ⟨F, hF, hFDisj⟩ :=
    exists_disjoint_ladders D hs hsr hrt hRevBudget hIn hOut hRobust hr' hL hP hB
      (used S) x y hx hy hxy hMarks univ ∅ (by simp)
      (by simp only [card_empty, zero_add, card_univ, hJ]; omega)
      (by simp only [card_empty, zero_add, card_univ, hJ]; omega)
      (fun v => by simp only [card_empty, add_zero, card_univ, hJ]; have := hOutLadders v; omega)
  choose q A hEq hPq hBq _ _ using fun j => hF j (mem_univ j)
  have hDisjoint : ∀ j k, j ≠ k → Disjoint (A j).vertices (A k).vertices :=
    fun j k h => hFDisj j (mem_univ _) k (mem_univ _) h _ _ (hEq j) (hEq k)
  let M := (univ : Finset J).biUnion (fun j => (A j).vertices)
  have hM : ∀ j, (A j).vertices ⊆ M := fun j => subset_biUnion_of_mem (fun j : J => (A j).vertices) (mem_univ j)
  have hMCard : M.card ≤ m*B := by
    apply card_biUnion_le.trans
    simpa [hJ] using
      (sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => hBq j) :
        (∑ j : J, (A j).vertices.card) ≤ ∑ _j : J, B)
  have hQ : (∑ j : J, (q j+1)) ≤ m*(P/4+1) := by
    have hEach : ∀ j, q j+1 ≤ P/4+1 := by intro j; have := hPq j; omega
    simpa [hJ] using
      (sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => hEach j) :
        (∑ j : J, (q j+1)) ≤ ∑ _j : J, (P/4+1))
  have hPaid := Nat.add_le_add hMCard (Nat.mul_le_mul_right L hQ)
  have hCover : ∀ u v, d ≤ (covering D x y u v).card := by
    intro u v
    let e : J ↪ (V × V) := ⟨Subtype.val, Subtype.val_injective⟩
    have he : (covering D x y u v).map e = S.filter (fun p => Covers D p (u,v)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hp
        exact mem_filter.mpr ⟨j.prop, (mem_filter.mp hj).2⟩
      · intro hp
        obtain ⟨hS, hEdge⟩ := mem_filter.mp hp
        exact mem_map.mpr ⟨⟨p,hS⟩, mem_filter.mpr ⟨mem_univ _, hEdge⟩, rfl⟩
    rw [← card_map e, he]
    exact hCov (u,v)
  obtain ⟨C, hC⟩ := exists_absorbing_cycle_of_ladders D hRobust hr' hL x y q A
    hDisjoint hCover M hM (by omega) (fun v => by have := hIn v; omega)
    (fun v => by have := hOutConnect v; omega)
  exact ⟨C, hC.trans hPaid⟩

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.RealDirectedRobustHamilton
section

namespace OverfullWork.DirectedAbsorbingLadder

open Filter Finset DirectedRobustExpansion
open scoped Classical Topology
universe u

set_option maxHeartbeats 12000000 in
private theorem eventually_scale (c k : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, k ≤ c*(n:ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (k/c)
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn => ?_⟩
  exact (div_le_iff₀ hc).mp (hN.trans (by exact_mod_cast hn)) |>.trans_eq (mul_comm _ _)

set_option maxHeartbeats 12000000 in
private theorem eventually_cover_weight (A d : ℕ) (hA : 0 < A) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 0 < n/A ∧ (n:ℝ)^2*(1-δ/2)^(n/A) < (1/2:ℝ)^d := by
  let z := 1-δ/2
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hz' : z < 1 := by dsimp [z]; linarith
  have hLim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hz hz').const_mul (4*(A:ℝ)^2)
  have hEv : ∀ᶠ k : ℕ in atTop, 4*(A:ℝ)^2*((k:ℝ)^2*z^k) < (1/2:ℝ)^d :=
    (show Tendsto (fun k : ℕ => 4*(A:ℝ)^2*((k:ℝ)^2*z^k)) atTop (𝓝 0) by
      simpa only [mul_zero] using hLim).eventually (gt_mem_nhds (by positivity))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hEv
  refine eventually_atTop.mpr ⟨(M+1)*A, fun n hn => ?_⟩
  let k := n/A
  have hk : M+1 ≤ k := (Nat.le_div_iff_mul_le hA).mpr hn
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hBase : (n:ℝ) ≤ (A:ℝ)*((k:ℝ)+1) :=
    (by exact_mod_cast (Nat.lt_mul_div_succ n hA) : (n:ℝ) < (A:ℝ)*((k:ℝ)+1)).le
  have hA0 : (0:ℝ) ≤ A := by positivity
  have hN : (n:ℝ) ≤ 2*(A:ℝ)*(k:ℝ) := by
    nlinarith only [hBase, mul_nonneg hA0 (sub_nonneg.mpr hk₁)]
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ) ≤ n) hN 2
  have hUpper := mul_le_mul_of_nonneg_right hSq (pow_nonneg hz k)
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ 4*(A:ℝ)^2*((k:ℝ)^2*z^k) := by
      have hEq : (2*(A:ℝ)*(k:ℝ))^2*z^k = 4*(A:ℝ)^2*((k:ℝ)^2*z^k) := by ring
      rw [hEq] at hUpper
      exact hUpper
    _ < _ := hM k (by omega)

set_option maxHeartbeats 12000000 in
theorem exists_hamilton_threshold (ν τ γ : ℝ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτγ : 16*τ ≤ γ) (hγ : γ ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N ≤ Fintype.card V → IsRealRobust D ν τ →
      (∀ v, γ*(Fintype.card V:ℝ) ≤ (inDegree D v:ℝ)) →
      (∀ v, γ*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ)) →
      ∃ T : List V, ∃ x : V, T.Nodup ∧ (∀ v, v ∈ T) ∧ T.head? = some x ∧
        (T ++ [x]).IsChain D.Adj := by
  have hτ : 0 < τ := hν.trans_le hντ
  have hν1 : ν ≤ 1 := by linarith
  have hνγ : ν ≤ γ := by linarith
  have hγ0 : 0 < γ := hν.trans_le hνγ
  let d := ⌈4/(ν^2/32)⌉₊
  let δ := γ^2/32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hγsq : γ^2 ≤ γ := by nlinarith only [mul_le_mul_of_nonneg_left hγ hγ0.le]
  have hδ' : δ ≤ 1 := by dsimp [δ]; linarith
  let P := ⌈16/ν^2⌉₊+8
  let L := ⌈8/ν⌉₊+4
  let B := P+P/4*L
  let Q := P/4+1
  let K := 2+B+Q*L+P+B+2
  obtain ⟨A, hA⟩ := exists_nat_ge ((K:ℝ)/(ν^2/64)+1)
  have hνs : 0 < ν^2/64 := by positivity
  have hA' : 0 < A := by
    have hh : (0:ℝ) < A := by
      have hNonneg : (0:ℝ) ≤ (K:ℝ)/(ν^2/64) := by positivity
      linarith only [hA,hNonneg]
    exact_mod_cast hh
  have hAK : (K:ℝ) ≤ (ν^2/64)*(A:ℝ) := by
    rw [mul_comm]
    apply (div_le_iff₀ hνs).mp
    linarith
  have hEventually : ∀ᶠ n : ℕ in atTop,
      (K:ℝ) ≤ (ν^2/64)*(n:ℝ) ∧ 32 ≤ ν*(n:ℝ) ∧
      128 ≤ (ν/2)^3*((n:ℝ)/2) ∧ 4 ≤ (ν^2/32)*((n:ℝ)/2) ∧
      0 < n/A ∧ (n:ℝ)^2*(1-δ/2)^(n/A) < (1/2:ℝ)^d := by
    filter_upwards [eventually_scale (ν^2/64) K hνs, eventually_scale ν 32 hν,
      eventually_scale ((ν/2)^3/2) 128 (by positivity),
      eventually_scale ((ν^2/32)/2) 4 (by positivity),
      eventually_cover_weight A d hA' δ hδ hδ'] with n hK hn hn' hnd hCover
    exact ⟨hK, hn, by linarith only [hn'], by linarith only [hnd], hCover⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEventually
  refine ⟨N, ?_⟩
  intro V _ D hn hRobust hIn hOut
  let n := Fintype.card V
  obtain ⟨hK, hN₁, hN₂, hN₃, hm, hSmall⟩ := hN n hn
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (fun he => by simp [he] at hm)
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn₀
  let m := n/A
  let r := ⌈ν*(n:ℝ)⌉₊
  let t := ⌈τ*(n:ℝ)⌉₊
  let s := ⌊ν^2*(n:ℝ)/8⌋₊
  let r' := ⌊ν*(n:ℝ)/4⌋₊
  let g := ⌊γ*(n:ℝ)/2⌋₊
  have hmA : (m:ℝ)*(A:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n A
  have hMK : (m:ℝ)*(K:ℝ) ≤ (ν^2/64)*(n:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hAK (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have h2 := mul_le_mul_of_nonneg_left hmA hνs.le
    nlinarith only [h1,h2]
  let bulk := m*K+K
  have hBulk : (bulk:ℝ) ≤ (ν^2/32)*(n:ℝ) := by
    simp only [bulk, Nat.cast_add, Nat.cast_mul]
    linarith only [hMK,hK]
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hOne : 1 ≤ (ν^2/64)*(n:ℝ) := (by exact_mod_cast hK1 : (1:ℝ) ≤ K).trans hK
  have hνsn : ν^2*(n:ℝ) ≤ ν*(n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hν1 hν.le
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hνγn := mul_le_mul_of_nonneg_right hνγ (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hτγn := mul_le_mul_of_nonneg_right hτγ (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hr : ν*(n:ℝ) ≤ (r:ℝ) := Nat.le_ceil _
  have ht : (t:ℝ) < τ*(n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hsUpper : (s:ℝ) ≤ ν^2*(n:ℝ)/8 := Nat.floor_le (by positivity)
  have hsLower : ν^2*(n:ℝ)/16 ≤ (s:ℝ) := by
    have h := Nat.lt_floor_add_one (ν^2*(n:ℝ)/8)
    change _ < (s:ℝ)+1 at h
    linarith only [h,hOne]
  have hs : 0 < s := by
    exact_mod_cast (show (0:ℝ) < s by linarith only [hsLower,hOne])
  have hsr : s ≤ r := by exact_mod_cast (show (s:ℝ) ≤ r by linarith only [hsUpper,hνsn,hr,hN₁])
  have hrt : r ≤ t := Nat.ceil_mono (mul_le_mul_of_nonneg_right hντ (Nat.cast_nonneg n))
  have hRev : s*n ≤ r*(r-s) := by
    have hDiff : ν*(n:ℝ)/2 ≤ (r:ℝ)-(s:ℝ) := by linarith only [hsUpper,hνsn,hr,hN₁]
    have hLow := mul_le_mul hr hDiff (by linarith only [hN₁]) (Nat.cast_nonneg r : (0:ℝ) ≤ _)
    have hHi := mul_le_mul_of_nonneg_right hsUpper (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have h : (s:ℝ)*(n:ℝ) ≤ (r:ℝ)*((r:ℝ)-(s:ℝ)) := by
      nlinarith only [hLow,hHi,sq_nonneg (ν*(n:ℝ))]
    exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_sub hsr] using h : ((s*n:ℕ):ℝ) ≤ ((r*(r-s):ℕ):ℝ))
  have hSemidegree : (2*t+s:ℕ) ≤ γ*(n:ℝ) := by
    push_cast
    linarith only [ht, hsUpper,hνsn,hνγn,hτγn,hN₁]
  have hr'Upper : (r':ℝ) ≤ ν*(n:ℝ)/4 := Nat.floor_le (by positivity)
  have hr'Lower : ν*(n:ℝ)/8 ≤ (r':ℝ) := by
    have h := Nat.lt_floor_add_one (ν*(n:ℝ)/4)
    change _ < (r':ℝ)+1 at h
    linarith only [h,hN₁]
  have hr' : 0 < r' := by exact_mod_cast (show (0:ℝ) < r' by linarith only [hr'Lower,hN₁])
  have hP : n/s+8 ≤ P := by
    apply Nat.add_le_add_right
    apply Nat.div_le_of_le_mul
    have hCeil := Nat.le_ceil (16/ν^2)
    have hLe : (n:ℝ) ≤ (16/ν^2)*(s:ℝ) := by
      have h := mul_le_mul_of_nonneg_left hsLower (show 0 ≤ 16/ν^2 by positivity)
      have hEq : (16/ν^2)*(ν^2*(n:ℝ)/16) = n := by field_simp [hν.ne']
      rwa [hEq] at h
    change n ≤ s*⌈16/ν^2⌉₊
    rw [Nat.mul_comm s]
    exact_mod_cast hLe.trans (mul_le_mul_of_nonneg_right hCeil (Nat.cast_nonneg s))
  have hL : n/r'+4 ≤ L := by
    apply Nat.add_le_add_right
    apply Nat.div_le_of_le_mul
    have hLe : (n:ℝ) ≤ (8/ν)*(r':ℝ) := by
      have h := mul_le_mul_of_nonneg_left hr'Lower (show 0 ≤ 8/ν by positivity)
      have hEq : (8/ν)*(ν*(n:ℝ)/8) = n := by field_simp [hν.ne']
      rwa [hEq] at h
    change n ≤ r'*⌈8/ν⌉₊
    rw [Nat.mul_comm r']
    exact_mod_cast hLe.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (8/ν)) (Nat.cast_nonneg r'))
  have hgUpper : (g:ℝ) ≤ γ*(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hgLower : γ*(n:ℝ)/4 ≤ (g:ℝ) := by
    have h := Nat.lt_floor_add_one (γ*(n:ℝ)/2)
    change _ < (g:ℝ)+1 at h
    linarith only [h,hN₁,hνγn]
  have hg : 2 ≤ g := by exact_mod_cast (show (2:ℝ) ≤ g by linarith only [hgLower,hN₁,hνγn])
  have hgLower' : γ*(n:ℝ)/8 ≤ (g:ℝ)-1 := by linarith only [hgLower,hN₁,hνγn]
  have hDensity : δ*(n:ℝ)^2 ≤ (g:ℝ)*(g-1) := by
    have h := mul_le_mul hgLower hgLower' (by nlinarith only [hgLower',hνγn,hN₁])
      (Nat.cast_nonneg g : (0:ℝ) ≤ g)
    dsimp [δ]
    nlinarith only [h]
  have hPay : 2*m+g ≤ bulk+g := by
    have hK' : 2 ≤ K := by dsimp [K]; omega
    have hh := Nat.mul_le_mul_left m hK'
    rw [Nat.mul_comm m 2] at hh
    dsimp [bulk]
    omega
  have hCoverDegree : ((2*m+g:ℕ):ℝ) ≤ γ*(n:ℝ) := by
    have hh : ((2*m+g:ℕ):ℝ) ≤ (bulk:ℝ)+(g:ℝ) := by exact_mod_cast hPay
    linarith only [hh,hBulk,hgUpper,hνsn,hνγn,hN₁]
  have hBulk₁ : 2*m+m*B+P ≤ bulk := by
    have hKB : 2+B ≤ K := by dsimp [K]; omega
    have hKP : P ≤ K := by dsimp [K]; omega
    have hh := Nat.mul_le_mul_left m hKB
    rw [Nat.mul_add, Nat.mul_comm m 2] at hh
    change _ ≤ m*K+K
    omega
  have hBulk₂ : 2*m+m*B+B ≤ bulk := by
    have hKB : 2+B ≤ K := by dsimp [K]; omega
    have hKP : B ≤ K := by dsimp [K]; omega
    have hh := Nat.mul_le_mul_left m hKB
    rw [Nat.mul_add, Nat.mul_comm m 2] at hh
    change _ ≤ m*K+K
    omega
  have hBulk₃ : m*B+m*Q*L ≤ bulk := by
    have hKB : B+Q*L ≤ K := by dsimp [K]; omega
    have hh := Nat.mul_le_mul_left m hKB
    rw [Nat.mul_add, ← Nat.mul_assoc] at hh
    change _ ≤ m*K+K
    omega
  have hSpine : bulk ≤ s := by exact_mod_cast
    (show (bulk:ℝ) ≤ s by linarith only [hBulk,hsLower,hOne])
  have hRoute : bulk+r' ≤ r := by exact_mod_cast
    (show (bulk:ℝ)+(r':ℝ) ≤ r by linarith only [hBulk,hr'Upper,hr,hνsn,hN₁])
  have hOutDegree : (t:ℝ)+(bulk:ℝ) ≤ γ*(n:ℝ) := by
    linarith only [ht,hBulk,hτγn,hνsn,hνγn,hN₁]
  have pay_degree {a b : ℕ} (hab : a ≤ b) (h : (b:ℝ) ≤ γ*(n:ℝ)) {z : ℕ}
      (hz : γ*(n:ℝ) ≤ (z:ℝ)) : a ≤ z := by exact_mod_cast
    ((by exact_mod_cast hab : (a:ℝ) ≤ b).trans (h.trans hz))
  obtain ⟨C,hC⟩ := exists_robust_absorbing_cycle D (m := m) (d := d)
    (g := g) (r := r) (s := s) (t := t) (r' := r') (L := L) (P := P) (B := B) δ hm hg hδ.le hδ' hDensity
    (fun v => pay_degree le_rfl hCoverDegree (hIn v))
    (fun v => pay_degree le_rfl hCoverDegree (hOut v)) hSmall hs hsr hrt hRev
    (fun v => pay_degree le_rfl hSemidegree (hIn v))
    (fun v => pay_degree le_rfl hSemidegree (hOut v))
    (integer_of_real D ν τ hν.le hRobust) hr' hL hP (le_refl B)
    (hBulk₁.trans hSpine) ((Nat.add_le_add_right hBulk₂ _).trans hRoute)
    ((Nat.add_le_add_right hBulk₃ _).trans hRoute)
    (fun v => pay_degree (by simpa only [Nat.add_assoc] using Nat.add_le_add_left hBulk₂ t)
      (by push_cast; exact hOutDegree) (hOut v))
    (fun v => pay_degree (by simpa only [Nat.add_assoc] using Nat.add_le_add_left hBulk₃ t)
      (by push_cast; exact hOutDegree) (hOut v))
  have hC' : (C.vertices.length:ℝ) ≤ (bulk:ℝ) := by exact_mod_cast hC.trans hBulk₃
  obtain ⟨T,hT⟩ := C.hamilton_of_robust D ν τ γ hν hντ hτγ hγ hRobust hIn hOut
    (by linarith only [hC',hBulk,hνsn,hN₁]) hN₁ hN₂ hN₃ (Nat.le_ceil _)
  exact ⟨T,C.root,hT⟩

end OverfullWork.DirectedAbsorbingLadder

end

-- From OverfullWork.DirectedPrescribedVertexPath
section

namespace OverfullWork.DirectedPrescribedVertexPath
open Finset DirectedRobustExpansion DirectedListRoutes DirectedRobustShortPaths
open scoped Classical
variable {V : Type*} [Fintype V]

set_option maxHeartbeats 12000000 in
theorem exists_ordered_path (D : Digraph V) (r r' t L : ℕ)
    (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hL : Fintype.card V/r'+3 ≤ L) :
    ∀ (marks : List V) (Z : Finset V) (x : V),
      (x :: marks).Nodup →
      (∀ v∈x :: marks,v∉Z) →
      Z.card+marks.length*(L+2)+r' ≤ r →
      (∀ v∈x :: marks,t+Z.card+marks.length*(L+2) ≤ outDegree D v) →
      (∀ v∈x :: marks,t ≤ inDegree D v) →
      ∃ l,(x :: l).IsChain D.Adj ∧
        (x :: l).getLast?=(x :: marks).getLast? ∧
        (x :: l).Nodup ∧ marks.Sublist l ∧ l.length ≤ marks.length*L ∧
        ∀ v∈x :: l,v∉Z := by
  intro marks
  induction marks with
  | nil =>
    intro Z x _ hAvoid _ _ _
    exact ⟨[],.singleton _,rfl,by simp,by simp,by simp,hAvoid⟩
  | cons y ys ih =>
    intro Z x hDistinct hAvoid hBudget hOut hIn
    have hXY : x≠y := by
      intro he
      exact (List.nodup_cons.mp hDistinct).1 (by simp [he])
    have hxYS : x∉ys := fun hh => (List.nodup_cons.mp hDistinct).1 (List.mem_cons_of_mem _ hh)
    have hyYS : y∉ys := (List.nodup_cons.mp (List.nodup_cons.mp hDistinct).2).1
    let F := Z∪ys.toFinset
    have hF : F.card ≤ Z.card+ys.length :=
      (card_union_le _ _).trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
    have hxF : x∉F := by
      intro hh
      rcases mem_union.mp hh with hh|hh
      · exact hAvoid x (by simp) hh
      · exact hxYS (List.mem_toFinset.mp hh)
    have hyF : y∉F := by
      intro hh
      rcases mem_union.mp hh with hh|hh
      · exact hAvoid y (by simp) hh
      · exact hyYS (List.mem_toFinset.mp hh)
    have hCount : Z.card+ys.length ≤ Z.card+(y :: ys).length*(L+2) := by
      simp only [List.length_cons]
      nlinarith only [Nat.zero_le (ys.length*L)]
    obtain ⟨l,hRoute,hSimple,hLength,hPathAvoid⟩ := exists_short_path_avoiding D F r r' t
      hRobust hr' (by omega) x y hxF hyF
      (by have hh := hOut x (by simp);omega) (hIn y (by simp))
    have hLen : l.length ≤ L := hLength.trans hL
    let Z' := Z∪((x :: l).toFinset.erase y)
    have hZ' : Z'.card ≤ Z.card+L+1 := by
      have h₁ := card_union_le Z ((x :: l).toFinset.erase y)
      have h₂ := card_erase_le (s:=(x :: l).toFinset) (a:=y)
      have h₃ := List.toFinset_card_le (x :: l)
      simp only [List.length_cons] at h₃
      dsimp only [Z']
      omega
    have hFuture : ∀ v∈y :: ys,v∉Z' := by
      intro v hv hh
      rcases mem_union.mp hh with hh|hh
      · exact hAvoid v (List.mem_cons_of_mem _ hv) hh
      · obtain ⟨hvy,hvL⟩ := mem_erase.mp hh
        rcases List.mem_cons.mp hv with rfl|hv
        · exact hvy rfl
        · exact hPathAvoid v (List.mem_toFinset.mp hvL)
            (mem_union_right _ (List.mem_toFinset.mpr hv))
    have hPaid : Z'.card+ys.length*(L+2) ≤ Z.card+(y :: ys).length*(L+2) := by
      simp only [List.length_cons]
      nlinarith only [hZ']
    obtain ⟨s,hsChain,hsLast,hsSimple,hsSub,hsLen,hsAvoid⟩ := ih Z' y
      (List.nodup_cons.mp hDistinct).2 hFuture (by omega)
      (fun v hv => by have hh := hOut v (List.mem_cons_of_mem _ hv);omega)
      (fun v hv => hIn v (List.mem_cons_of_mem _ hv))
    have hsNoY : y∉s := (List.nodup_cons.mp hsSimple).1
    have hsDisjoint : ∀ v∈s,v∉x :: l := by
      intro v hv hvL
      have hvy : v≠y := by intro he;subst v;exact hsNoY hv
      exact hsAvoid v (List.mem_cons_of_mem _ hv)
        (mem_union_right _ (mem_erase.mpr ⟨hvy,List.mem_toFinset.mpr hvL⟩))
    have hyL : y∈l := by
      have hh : y∈x :: l := List.mem_of_mem_getLast? (by rw [hRoute.2];rfl)
      rcases List.mem_cons.mp hh with hh|hh
      · exact False.elim (hXY hh.symm)
      · exact hh
    refine ⟨l++s,join_chain D hRoute hsChain,?_,?_,?_,?_,?_⟩
    · rw [join_last hRoute.2,hsLast,List.getLast?_cons_cons]
    · change ((x :: l)++s).Nodup
      apply List.nodup_append.mpr
      refine ⟨hSimple,(List.nodup_cons.mp hsSimple).2,?_⟩
      intro v hv w hw he
      subst w
      exact hsDisjoint v hw hv
    · exact (List.singleton_sublist.mpr hyL).append hsSub
    · simp only [List.length_append,List.length_cons]
      nlinarith only [hLen,hsLen]
    · intro v hv hh
      change v∈(x :: l)++s at hv
      rcases List.mem_append.mp hv with hv|hv
      · exact hPathAvoid v hv (mem_union_left _ hh)
      · exact hsAvoid v (List.mem_cons_of_mem _ hv) (mem_union_left _ hh)

end OverfullWork.DirectedPrescribedVertexPath

end

-- From OverfullWork.RealDirectedOrderedPath
section

namespace OverfullWork.DirectedPrescribedVertexPath
open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

set_option maxHeartbeats 16000000 in
theorem ordered_path_budgets (n q : ℕ) (ν τ α : ℝ)
    (hν : 0 < ν) (hSmall : ν ≤ 1/64) (hντ : ν ≤ τ) (hτα : 4*τ ≤ α)
    (hLarge : 64 ≤ ν*(n:ℝ)) (hQ : (q:ℝ) ≤ ν^3*(n:ℝ)) :
    let r := ⌈ν*(n:ℝ)⌉₊
    let t := ⌈τ*(n:ℝ)⌉₊
    let s := ⌈ν*(n:ℝ)/2⌉₊
    let L := n/s+3
    0 < s ∧ q*(L+2)+s ≤ r ∧
      ((t+q*(L+2):ℕ):ℝ) ≤ α*(n:ℝ) ∧
      ((q*L+1:ℕ):ℝ) ≤ ν*(n:ℝ)/4 := by
  dsimp only
  let s := ⌈ν*(n:ℝ)/2⌉₊
  let d := n/s
  let L := d+3
  have hn : (0:ℝ) < n := by
    by_contra hh
    have he : (n:ℝ)=0 := le_antisymm (le_of_not_gt hh) (Nat.cast_nonneg n)
    rw [he,mul_zero] at hLarge
    norm_num at hLarge
  have hs : 0 < s := Nat.ceil_pos.mpr (by nlinarith only [hLarge])
  have hsLo : ν*(n:ℝ)/2 ≤ (s:ℝ) := Nat.le_ceil _
  have hsHi : (s:ℝ) ≤ ν*(n:ℝ)/2+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hd : (d:ℝ)*(s:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.div_mul_le_self n s
  have hDν : ν*(d:ℝ) ≤ 2 := by
    by_contra hh
    have hp := mul_pos hn (show 0 < ν*(d:ℝ)-2 by linarith)
    have hm := mul_le_mul_of_nonneg_left hsLo (Nat.cast_nonneg d : (0:ℝ) ≤ d)
    nlinarith only [hp,hm,hd]
  have hLν : ν*((L+2:ℕ):ℝ) ≤ 3 := by
    simp only [L,Nat.cast_add,Nat.cast_ofNat]
    nlinarith only [hDν,hSmall]
  have hMulQ := mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (L+2) : (0:ℝ) ≤ ((L+2:ℕ):ℝ))
  have hMulL := mul_le_mul_of_nonneg_left hLν
    (mul_nonneg (sq_nonneg ν) hn.le)
  have hNuBound : 3*ν^2 ≤ ν/8 := by
    have hh := mul_le_mul_of_nonneg_left hSmall hν.le
    nlinarith only [hh,hν]
  have hMulN := mul_le_mul_of_nonneg_right hNuBound hn.le
  have hReserve : ((q*(L+2):ℕ):ℝ) ≤ ν*(n:ℝ)/8 := by
    push_cast at hMulQ hMulL hMulN ⊢
    nlinarith only [hMulQ,hMulL,hMulN]
  have hR : ν*(n:ℝ) ≤ (⌈ν*(n:ℝ)⌉₊:ℝ) := Nat.le_ceil _
  have hBudget : q*(L+2)+s ≤ ⌈ν*(n:ℝ)⌉₊ := by
    exact_mod_cast (show ((q*(L+2):ℕ):ℝ)+(s:ℝ) ≤ (⌈ν*(n:ℝ)⌉₊:ℝ) by
      linarith only [hReserve,hsHi,hR,hLarge])
  have hτ : 0 ≤ τ := hν.le.trans hντ
  have hT : (⌈τ*(n:ℝ)⌉₊:ℝ) ≤ τ*(n:ℝ)+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hτ hn.le)).le
  have hScale := mul_le_mul_of_nonneg_right hτα hn.le
  have hNuScale := mul_le_mul_of_nonneg_right hντ hn.le
  have hDegree : ((⌈τ*(n:ℝ)⌉₊+q*(L+2):ℕ):ℝ) ≤ α*(n:ℝ) := by
    rw [Nat.cast_add]
    nlinarith only [hT,hReserve,hScale,hNuScale,hLarge]
  have hLength : ((q*L+1:ℕ):ℝ) ≤ ν*(n:ℝ)/4 := by
    have hh : q*L ≤ q*(L+2) := Nat.mul_le_mul_left q (by omega)
    have hc : ((q*L:ℕ):ℝ) ≤ ((q*(L+2):ℕ):ℝ) := by exact_mod_cast hh
    have hs : ((q*L+1:ℕ):ℝ) ≤ ((q*(L+2):ℕ):ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right hh 1
    linarith only [hs,hReserve,hLarge]
  exact ⟨hs,hBudget,hDegree,hLength⟩

set_option maxHeartbeats 16000000 in
theorem exists_real_ordered_path {V : Type*} [Fintype V] (D : Digraph V)
    (ν τ α : ℝ) (hν : 0 < ν) (hSmall : ν ≤ 1/64)
    (hντ : ν ≤ τ) (hτα : 4*τ ≤ α) (hLarge : 64 ≤ ν*(Fintype.card V:ℝ))
    (hRobust : IsRealRobust D ν τ)
    (hIn : ∀ v,α*(Fintype.card V:ℝ) ≤ (inDegree D v:ℝ))
    (hOut : ∀ v,α*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ))
    (x : V) (marks : List V) (hDistinct : (x :: marks).Nodup)
    (hCount : (marks.length:ℝ) ≤ ν^3*(Fintype.card V:ℝ)) :
    ∃ l,(x :: l).IsChain D.Adj ∧
      (x :: l).getLast?=(x :: marks).getLast? ∧
      (x :: l).Nodup ∧ marks.Sublist l ∧
      ((x :: l).length:ℝ) ≤ ν*(Fintype.card V:ℝ)/4 := by
  obtain ⟨hS,hBudget,hDegree,hLength⟩ := ordered_path_budgets
    (Fintype.card V) marks.length ν τ α hν hSmall hντ hτα hLarge hCount
  obtain ⟨l,hChain,hLast,hSimple,hSub,hLen,_⟩ := exists_ordered_path D
    ⌈ν*(Fintype.card V:ℝ)⌉₊ ⌈ν*(Fintype.card V:ℝ)/2⌉₊ ⌈τ*(Fintype.card V:ℝ)⌉₊
    (Fintype.card V/⌈ν*(Fintype.card V:ℝ)/2⌉₊+3)
    (integer_of_real D ν τ hν.le hRobust) hS le_rfl marks ∅ x hDistinct
    (by simp) (by simpa using hBudget)
    (fun v _ => by
      have hh := hDegree.trans (hOut v)
      have hn : ⌈τ*(Fintype.card V:ℝ)⌉₊ +
          marks.length*(Fintype.card V/⌈ν*(Fintype.card V:ℝ)/2⌉₊+3+2) ≤ outDegree D v := by
        exact_mod_cast hh
      simpa only [card_empty,add_zero] using hn)
    (fun v _ => by
      have hh := hDegree.trans (hIn v)
      have hn : ⌈τ*(Fintype.card V:ℝ)⌉₊ +
          marks.length*(Fintype.card V/⌈ν*(Fintype.card V:ℝ)/2⌉₊+3+2) ≤ inDegree D v := by
        exact_mod_cast hh
      omega)
  refine ⟨l,hChain,hLast,hSimple,hSub,?_⟩
  have hc : ((l.length+1:ℕ):ℝ) ≤
      ((marks.length*(Fintype.card V/⌈ν*(Fintype.card V:ℝ)/2⌉₊+3)+1:ℕ):ℝ) := by
    exact_mod_cast Nat.add_le_add_right hLen 1
  simpa only [List.length_cons] using hc.trans hLength

end OverfullWork.DirectedPrescribedVertexPath

end

-- From OverfullWork.PairedEndpointContraction
section

namespace OverfullWork.DirectedEndpointContraction
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V]

set_option maxHeartbeats 18000000 in
noncomputable def pairedSet {p : ℕ} (a b : Fin p → V) : Finset V := univ.image a ∪ univ.image b

set_option maxHeartbeats 18000000 in
abbrev Outside (E : Finset V) := {v : V // v ∉ E}

set_option maxHeartbeats 18000000 in
def replacementEmbedding {p : ℕ} (E : Finset V) (e : Fin p ↪ V)
    (hE : ∀ i,e i ∈ E) : (Outside E ⊕ Fin p) ↪ V where
  toFun x := match x with | .inl v => v.val | .inr i => e i
  inj' := by
    intro x y hh
    cases x with
    | inl v =>
      cases y with
      | inl w => exact congrArg Sum.inl (Subtype.ext hh)
      | inr i =>
        change v.val=e i at hh
        exact False.elim (v.property (by rw [hh];exact hE i))
    | inr i =>
      cases y with
      | inl w =>
        change e i=w.val at hh
        exact False.elim (w.property (by rw [←hh];exact hE i))
      | inr j => exact congrArg Sum.inr (e.injective hh)

set_option maxHeartbeats 18000000 in
theorem pairedSet_card {p : ℕ} (a b : Fin p → V)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j,a i ≠ b j) :
    (pairedSet a b).card=2*p := by
  have hDis : Disjoint (univ.image a) (univ.image b) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,hh⟩ := mem_image.mp hw
    exact hab i j hh.symm
  unfold pairedSet
  rw [card_union_of_disjoint hDis,card_image_of_injective _ ha,card_image_of_injective _ hb]
  simp only [card_univ,Fintype.card_fin]
  omega

set_option maxHeartbeats 18000000 in
theorem outside_card (E : Finset V) : Fintype.card (Outside E)=Fintype.card V-E.card := by
  simpa only [Fintype.card_coe] using Fintype.card_subtype_compl (fun v : V => v ∈ E)

set_option maxHeartbeats 18000000 in
theorem paired_carrier_card {p : ℕ} (a b : Fin p → V)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j,a i ≠ b j) :
    Fintype.card (Outside (pairedSet a b) ⊕ Fin p)+p=Fintype.card V := by
  rw [Fintype.card_sum,outside_card,pairedSet_card a b ha hb hab,Fintype.card_fin]
  have hBound : 2*p ≤ Fintype.card V := by
    have hh := card_le_univ (pairedSet a b)
    rw [pairedSet_card a b ha hb hab] at hh
    exact hh
  omega

set_option maxHeartbeats 18000000 in
noncomputable def outgoingRepresentative {p : ℕ} (a b : Fin p → V) (ha : Function.Injective a)
    (next : Fin p ≃ Fin p) : (Outside (pairedSet a b) ⊕ Fin p) ↪ V :=
  replacementEmbedding (pairedSet a b) (next.toEmbedding.trans ⟨a,ha⟩)
    (fun i => mem_union_left _ (mem_image.mpr ⟨next i,mem_univ _,rfl⟩))

set_option maxHeartbeats 18000000 in
noncomputable def incomingRepresentative {p : ℕ} (a b : Fin p → V) (hb : Function.Injective b) :
    (Outside (pairedSet a b) ⊕ Fin p) ↪ V :=
  replacementEmbedding (pairedSet a b) ⟨b,hb⟩
    (fun i => mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

set_option maxHeartbeats 18000000 in
noncomputable def pairedContraction {p : ℕ} (D : Digraph V) (a b : Fin p → V)
    (ha : Function.Injective a) (hb : Function.Injective b) (next : Fin p ≃ Fin p) :
    Digraph (Outside (pairedSet a b) ⊕ Fin p) :=
  looplessContracted D (outgoingRepresentative a b ha next) (incomingRepresentative a b hb)

end OverfullWork.DirectedEndpointContraction

end

-- From OverfullWork.SinglePathContraction
section

namespace OverfullWork.DirectedEndpointContraction
open Finset DirectedRobustExpansion
open scoped Classical
variable {V : Type*} [Fintype V]

set_option maxHeartbeats 12000000 in
def pointRepresentative (E : Finset V) (v : V) (hv : v∈E) :
    (Outside E ⊕ Fin 1) ↪ V :=
  replacementEmbedding E ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => hv)

set_option maxHeartbeats 12000000 in
def singleContraction (D : Digraph V) (E : Finset V) (x y : V) (hx : x∈E) (hy : y∈E) :
    Digraph (Outside E ⊕ Fin 1) :=
  looplessContracted D (pointRepresentative E y hy) (pointRepresentative E x hx)

set_option maxHeartbeats 12000000 in
theorem single_carrier_order (E : Finset V) (hE : E.Nonempty) :
    Fintype.card (Outside E ⊕ Fin 1)+(E.card-1)=Fintype.card V := by
  rw [Fintype.card_sum,outside_card,Fintype.card_fin]
  have hCard := card_le_univ E
  have hPos := card_pos.mpr hE
  omega

set_option maxHeartbeats 12000000 in
theorem single_contraction_robust (D : Digraph V) (E : Finset V) (x y : V)
    (hx : x∈E) (hy : y∈E) (ν τ : ℝ) (hν : 0 < ν) (hνOne : ν ≤ 1) (hτ : 0 < τ)
    (hLarge : 16 ≤ ν*(Fintype.card V:ℝ)) (hOrder : 2 ≤ τ*(Fintype.card V:ℝ))
    (hSmall : (E.card:ℝ) ≤ ν*(Fintype.card V:ℝ)/4)
    (hRobust : IsRealRobust D ν τ) :
    IsRealRobust (singleContraction D E x y hx hy) (ν/2) (2*τ) := by
  have hE : E.Nonempty := ⟨x,hx⟩
  have hCard := single_carrier_order E hE
  have hDeficit : Fintype.card V-Fintype.card (Outside E ⊕ Fin 1)=E.card-1 := by omega
  have hPos := card_pos.mpr hE
  have hLoss : (((Fintype.card V-Fintype.card (Outside E ⊕ Fin 1):ℕ):ℝ)+1)=(E.card:ℝ) := by
    have hh : Fintype.card V-Fintype.card (Outside E ⊕ Fin 1)+1=E.card := by omega
    exact_mod_cast hh
  have hN := mul_le_mul_of_nonneg_right hνOne
    (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ Fintype.card V)
  have hQuarter : (E.card:ℝ) ≤ (Fintype.card V:ℝ)/4 := by linarith
  have hCast : (Fintype.card (Outside E ⊕ Fin 1):ℝ)+(E.card:ℝ)-1=(Fintype.card V:ℝ) := by
    have hh : Fintype.card (Outside E ⊕ Fin 1)+E.card=Fintype.card V+1 := by omega
    have hr : (Fintype.card (Outside E ⊕ Fin 1):ℝ)+(E.card:ℝ)=(Fintype.card V:ℝ)+1 := by exact_mod_cast hh
    linarith only [hr]
  have hScale : 4 ≤ ν*(Fintype.card (Outside E ⊕ Fin 1):ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hQuarter hν.le
    have he := congrArg (fun t : ℝ => ν*t) hCast
    nlinarith only [hh,he,hLarge,hν]
  apply robust_loopless_contracted D (pointRepresentative E y hy) (pointRepresentative E x hx)
    ν τ hν hτ hRobust hScale hOrder
  · have hh : ((Fintype.card V-Fintype.card (Outside E ⊕ Fin 1):ℕ):ℝ) ≤ (E.card:ℝ) := by linarith
    exact hh.trans hQuarter
  · rw [hLoss]
    exact hSmall

set_option maxHeartbeats 12000000 in
theorem single_contraction_semidegrees (D : Digraph V) (E : Finset V) (x y : V)
    (hx : x∈E) (hy : y∈E) (α : ℝ) (hα : 0 ≤ α)
    (hSmall : (E.card:ℝ) ≤ α*(Fintype.card V:ℝ)/2)
    (hIn : ∀ v,α*(Fintype.card V:ℝ) ≤ (inDegree D v:ℝ))
    (hOut : ∀ v,α*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ)) :
    (∀ w,(α/2)*(Fintype.card (Outside E ⊕ Fin 1):ℝ) ≤
      (inDegree (singleContraction D E x y hx hy) w:ℝ)) ∧
    (∀ w,(α/2)*(Fintype.card (Outside E ⊕ Fin 1):ℝ) ≤
      (outDegree (singleContraction D E x y hx hy) w:ℝ)) := by
  have hCard := single_carrier_order E ⟨x,hx⟩
  have hPos := card_pos.mpr (show E.Nonempty from ⟨x,hx⟩)
  have hLoss : Fintype.card V-Fintype.card (Outside E ⊕ Fin 1)+1=E.card := by omega
  apply semidegrees_loopless_contracted D (pointRepresentative E y hy)
    (pointRepresentative E x hx) α hα hIn hOut
  have hh : (((Fintype.card V-Fintype.card (Outside E ⊕ Fin 1):ℕ):ℝ)+1)=(E.card:ℝ) := by exact_mod_cast hLoss
  rw [hh]
  exact hSmall

end OverfullWork.DirectedEndpointContraction

end

-- From OverfullWork.OrderedPathContraction
section

namespace OverfullWork.DirectedPrescribedVertexPath
open Finset DirectedRobustExpansion DirectedEndpointContraction
open scoped Classical
variable {V : Type*} [Fintype V]

set_option maxHeartbeats 16000000 in
noncomputable def pathVertices (x : V) (l : List V) : Finset V := (x :: l).toFinset

set_option maxHeartbeats 16000000 in
def pathEnd (x : V) (l : List V) : V := (x :: l).getLast (by simp)

set_option maxHeartbeats 16000000 in
theorem path_start_mem (x : V) (l : List V) : x∈pathVertices x l := by
  simp [pathVertices]

set_option maxHeartbeats 16000000 in
theorem path_end_mem (x : V) (l : List V) : pathEnd x l∈pathVertices x l := by
  apply List.mem_toFinset.mpr
  have hh : (x :: l).getLast?=some (pathEnd x l) :=
    List.getLast?_eq_some_getLast (by simp)
  exact List.mem_of_mem_getLast? (by rw [hh];rfl)

set_option maxHeartbeats 16000000 in
noncomputable def contractedPath (D : Digraph V) (x : V) (l : List V) :
    Digraph (Outside (pathVertices x l) ⊕ Fin 1) :=
  singleContraction D (pathVertices x l) x (pathEnd x l)
    (path_start_mem x l) (path_end_mem x l)

set_option maxHeartbeats 16000000 in
theorem exists_contractible_ordered_path (D : Digraph V) (ν τ α : ℝ)
    (hν : 0 < ν) (hSmall : ν ≤ 1/64) (hντ : ν ≤ τ) (hτα : 4*τ ≤ α)
    (hLarge : 64 ≤ ν*(Fintype.card V:ℝ)) (hRobust : IsRealRobust D ν τ)
    (hIn : ∀ v,α*(Fintype.card V:ℝ) ≤ (inDegree D v:ℝ))
    (hOut : ∀ v,α*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ))
    (x : V) (marks : List V) (hDistinct : (x :: marks).Nodup)
    (hCount : (marks.length:ℝ) ≤ ν^3*(Fintype.card V:ℝ)) :
    ∃ l,(x :: l).IsChain D.Adj ∧
      (x :: l).getLast?=(x :: marks).getLast? ∧
      (x :: l).Nodup ∧ marks.Sublist l ∧
      ((pathVertices x l).card:ℝ) ≤ ν*(Fintype.card V:ℝ)/4 ∧
      IsRealRobust (contractedPath D x l) (ν/2) (2*τ) ∧
      (∀ w,(α/2)*(Fintype.card (Outside (pathVertices x l) ⊕ Fin 1):ℝ) ≤
        (inDegree (contractedPath D x l) w:ℝ)) ∧
      (∀ w,(α/2)*(Fintype.card (Outside (pathVertices x l) ⊕ Fin 1):ℝ) ≤
        (outDegree (contractedPath D x l) w:ℝ)) := by
  obtain ⟨l,hChain,hLast,hSimple,hOrdered,hLength⟩ := exists_real_ordered_path D ν τ α
    hν hSmall hντ hτα hLarge hRobust hIn hOut x marks hDistinct hCount
  have hCard : ((pathVertices x l).card:ℝ) ≤ ν*(Fintype.card V:ℝ)/4 := by
    simpa only [pathVertices,List.toFinset_card_of_nodup hSimple] using hLength
  have hτ : 0 < τ := hν.trans_le hντ
  have hνα : ν ≤ α := by linarith only [hν,hντ,hτα]
  have hNuScale := mul_le_mul_of_nonneg_right hνα
    (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ Fintype.card V)
  have hR := single_contraction_robust D (pathVertices x l) x (pathEnd x l)
    (path_start_mem x l) (path_end_mem x l) ν τ hν (by linarith only [hSmall]) hτ
    (by linarith only [hLarge])
    (by have hh := mul_le_mul_of_nonneg_right hντ
          (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ Fintype.card V)
        linarith only [hLarge,hh]) hCard hRobust
  have hSemi := single_contraction_semidegrees D (pathVertices x l) x (pathEnd x l)
    (path_start_mem x l) (path_end_mem x l) α (hν.le.trans hνα)
    (by linarith only [hCard,hNuScale,hLarge]) hIn hOut
  exact ⟨l,hChain,hLast,hSimple,hOrdered,hCard,hR,hSemi⟩

end OverfullWork.DirectedPrescribedVertexPath

end

-- From OverfullWork.OrderedPathCycleExpansion
section

namespace OverfullWork.DirectedPrescribedVertexPath
open Finset DirectedRobustExpansion DirectedEndpointContraction DirectedListRoutes
open scoped Classical
variable {V : Type*} [Fintype V]

set_option maxHeartbeats 12000000 in
theorem list_outside_of_missing_marker {X : Type*} (init : List (X ⊕ Fin 1))
    (h : Sum.inr (0 : Fin 1)∉init) : ∃ S : List X,init=S.map Sum.inl := by
  induction init with
  | nil => exact ⟨[],rfl⟩
  | cons v vs ih =>
    have hTail : Sum.inr (0 : Fin 1)∉vs := fun hh => h (List.mem_cons_of_mem _ hh)
    cases v with
    | inr j =>
      have he : j=0 := Subsingleton.elim _ _
      subst j
      exact False.elim (h (by simp))
    | inl v =>
      obtain ⟨S,hS⟩ := ih hTail
      exact ⟨v::S,by simp only [List.map_cons,←hS]⟩

set_option maxHeartbeats 12000000 in
theorem return_terminal_chain (D : Digraph V) (x : V) (l : List V)
    (S : List (Outside (pathVertices x l)))
    (h : (S.map Sum.inl ++ [Sum.inr (0 : Fin 1)]).IsChain (contractedPath D x l).Adj) :
    (S.map Subtype.val ++ [x]).IsChain D.Adj := by
  induction S with
  | nil => exact .singleton _
  | cons v vs ih =>
    have ht := ih h.tail
    cases vs with
    | nil => exact List.IsChain.cons_cons h.rel.2 ht
    | cons w ws => exact List.IsChain.cons_cons h.rel.2 ht

set_option maxHeartbeats 12000000 in
theorem return_chain (D : Digraph V) (x : V) (l : List V)
    (S : List (Outside (pathVertices x l)))
    (h : (Sum.inr (0 : Fin 1) :: (S.map Sum.inl ++ [Sum.inr 0])).IsChain
      (contractedPath D x l).Adj) :
    (pathEnd x l :: (S.map Subtype.val ++ [x])).IsChain D.Adj := by
  have ht := return_terminal_chain D x l S h.tail
  cases S with
  | nil => exact List.IsChain.cons_cons h.rel.2 ht
  | cons v vs => exact List.IsChain.cons_cons h.rel.2 ht

set_option maxHeartbeats 12000000 in
theorem expand_contracted_cycle (D : Digraph V) (x : V) (l marks : List V)
    (hPath : (x :: l).IsChain D.Adj) (hSimple : (x :: l).Nodup)
    (hMarks : marks.Sublist l)
    (init : List (Outside (pathVertices x l) ⊕ Fin 1))
    (hCycleSimple : (init ++ [Sum.inr (0 : Fin 1)]).Nodup)
    (hCycleCover : ∀ w,w∈init ++ [Sum.inr (0 : Fin 1)])
    (hCycle : (Sum.inr (0 : Fin 1) :: (init ++ [Sum.inr 0])).IsChain
      (contractedPath D x l).Adj) :
    ∃ T : List V,T.Nodup ∧ (∀ v,v∈T) ∧ T.head?=some x ∧
      (T++[x]).IsChain D.Adj ∧ (x :: marks).Sublist T := by
  have hNoMarker : Sum.inr (0 : Fin 1)∉init := by
    intro hh
    exact (List.nodup_append.mp hCycleSimple).2.2 _ hh _ (by simp) rfl
  obtain ⟨S,hInit⟩ := list_outside_of_missing_marker init hNoMarker
  have hS : S.Nodup := by
    have hh := (List.nodup_append.mp hCycleSimple).1
    rw [hInit] at hh
    exact hh.of_map Sum.inl
  have hMapped := hS.map Subtype.val_injective
  have hApart : ∀ v∈x :: l,∀ w∈S.map Subtype.val,v≠w := by
    intro v hv w hw he
    obtain ⟨z,_,hz⟩ := List.mem_map.mp hw
    apply z.property
    apply List.mem_toFinset.mpr
    change z.val∈x :: l
    rw [hz,←he]
    exact hv
  let T := (x :: l)++S.map Subtype.val
  have hReturn : (pathEnd x l :: (S.map Subtype.val ++ [x])).IsChain D.Adj := by
    apply return_chain D x l S
    simpa only [←hInit] using hCycle
  have hEnd : (x :: l).getLast?=some (pathEnd x l) :=
    List.getLast?_eq_some_getLast (by simp)
  refine ⟨T,List.nodup_append.mpr ⟨hSimple,hMapped,hApart⟩,?_,by simp [T],?_,?_⟩
  · intro v
    by_cases hv : v∈pathVertices x l
    · exact List.mem_append_left _ (List.mem_toFinset.mp hv)
    · let z : Outside (pathVertices x l) := ⟨v,hv⟩
      have hz := hCycleCover (Sum.inl z)
      rw [hInit] at hz
      have hzS : z∈S := by simpa using hz
      exact List.mem_append_right _ (List.mem_map.mpr ⟨z,hzS,rfl⟩)
  · have hh := join_chain D (show Route D x (pathEnd x l) l from ⟨hPath,hEnd⟩) hReturn
    simpa only [T,List.cons_append,List.append_assoc] using hh
  · exact (hMarks.cons_cons x).trans (List.sublist_append_left (x :: l) (S.map Subtype.val))

end OverfullWork.DirectedPrescribedVertexPath

end

-- From OverfullWork.RealRobustOrderedHamilton
section

namespace OverfullWork.DirectedPrescribedVertexPath

open Finset DirectedRobustExpansion DirectedEndpointContraction DirectedListRoutes
open scoped Classical
universe u

set_option maxHeartbeats 5000000 in
theorem rotate_closed_word {V : Type*} (D : Digraph V) (T : List V) (root x : V)
    (hHead : T.head? = some root) (hClosed : (T ++ [root]).IsChain D.Adj) (hx : x ∈ T) :
    ∃ l, (x :: l).Perm T ∧ (x :: (l ++ [x])).IsChain D.Adj := by
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hx
  cases A with
  | nil =>
    have hx' : x = root := Option.some.inj hHead
    exact ⟨B, .refl _, by simpa [← hx'] using hClosed⟩
  | cons y A =>
    have hy : y = root := Option.some.inj hHead
    subst root
    have hChain : ((y :: A) ++ x :: (B ++ [y])).IsChain D.Adj := by
      simpa only [List.append_assoc, List.cons_append] using hClosed
    obtain ⟨hBefore,hAfter⟩ := List.isChain_split.mp hChain
    have hR : Route D x y (B ++ [y]) :=
      ⟨hAfter, by
        change ((x :: B) ++ [y]).getLast? = _
        exact (List.getLast?_append_of_ne_nil (x :: B) (by simp)).trans rfl⟩
    have hJoin := join_chain D hR hBefore
    refine ⟨B ++ y :: A, ?_, ?_⟩
    · change ((x :: B) ++ (y :: A)).Perm ((y :: A) ++ (x :: B))
      exact List.perm_append_comm
    · change (x :: ((B ++ [y]) ++ (A ++ [x]))).IsChain D.Adj at hJoin
      have hEq : (B ++ [y]) ++ (A ++ [x]) = (B ++ y :: A) ++ [x] := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rwa [hEq] at hJoin

set_option maxHeartbeats 5000000 in
theorem exists_ordered_hamilton_threshold (ν τ α : ℝ) (hν : 0 < ν)
    (hSmall : ν ≤ 1/64) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α) (hα : α ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N ≤ Fintype.card V → IsRealRobust D ν τ →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (inDegree D v:ℝ)) →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ)) →
      ∀ (x : V) (marks : List V), (x :: marks).Nodup →
      (marks.length:ℝ) ≤ ν^3*(Fintype.card V:ℝ) →
      ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧ T.head? = some x ∧
        (T ++ [x]).IsChain D.Adj ∧ (x :: marks).Sublist T := by
  obtain ⟨N₀,hHam⟩ := DirectedAbsorbingLadder.exists_hamilton_threshold.{u}
    (ν/2) (2*τ) (α/2) (by positivity) (by linarith)
    (by linarith only [hτα]) (by linarith)
  obtain ⟨N₁,hN₁⟩ := exists_nat_ge (64/ν)
  refine ⟨max (2*N₀) N₁,?_⟩
  intro V _ D hn hRobust hIn hOut x marks hSimple hCount
  have hLarge : 64 ≤ ν*(Fintype.card V:ℝ) := by
    have hCast : (N₁:ℝ) ≤ Fintype.card V := by exact_mod_cast (show N₁ ≤ Fintype.card V by omega)
    rw [mul_comm]
    exact (div_le_iff₀ hν).mp (hN₁.trans hCast)
  obtain ⟨l,hPath,_,hPathSimple,hMarks,hSmallPath,hR,hdIn,hdOut⟩ :=
    exists_contractible_ordered_path D ν τ α hν hSmall hντ (by linarith)
      hLarge hRobust hIn hOut x marks hSimple hCount
  let W := Outside (pathVertices x l) ⊕ Fin 1
  have hCard : Fintype.card W+(pathVertices x l).card-1 = Fintype.card V := by
    have h := single_carrier_order (pathVertices x l) ⟨x,path_start_mem x l⟩
    change Fintype.card W+((pathVertices x l).card-1) = Fintype.card V at h
    have hp := card_pos.mpr (show (pathVertices x l).Nonempty from ⟨x,path_start_mem x l⟩)
    omega
  have hSmallNat : 2*(pathVertices x l).card ≤ Fintype.card V := by
    have hh := mul_le_mul_of_nonneg_right (show ν ≤ 1 by linarith) (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)
    exact_mod_cast (show (2:ℝ)*((pathVertices x l).card:ℝ) ≤ Fintype.card V by linarith only [hh,hSmallPath])
  obtain ⟨T,y,hND,hAll,hHead,hClosed⟩ :=
    hHam (contractedPath D x l) (by change N₀ ≤ Fintype.card W; omega)
      hR hdIn hdOut
  obtain ⟨init,hPerm,hRotate⟩ := rotate_closed_word (contractedPath D x l) T y
    (Sum.inr 0) hHead hClosed (hAll _)
  have hRPerm : (init ++ [Sum.inr (0:Fin 1)]).Perm T := List.perm_append_comm.trans hPerm
  exact expand_contracted_cycle D x l marks hPath hPathSimple hMarks init
    (hRPerm.nodup_iff.mpr hND) (fun v => hRPerm.mem_iff.mpr (hAll v)) hRotate

end OverfullWork.DirectedPrescribedVertexPath

end

-- From OverfullWork.OrderedContractionBudgets
section

namespace OverfullWork.DirectedEndpointContraction

end OverfullWork.DirectedEndpointContraction

end

-- From OverfullWork.OrderedCycleCutting
section

namespace OverfullWork.OrderedCycleCutting
variable {I X : Type*}

def block (body : I → List X) (i : I) : List (X ⊕ I) :=
  (body i).map Sum.inl ++ [Sum.inr i]

def word (body : I → List X) (order : List I) : List (X ⊕ I) :=
  order.flatMap (block body)

theorem cut_chain (R : (X ⊕ I) → (X ⊕ I) → Prop) (body : I → List X)
    (order : List I) (start : I)
    (h : (Sum.inr start :: word body order).IsChain R) :
    (start :: order).IsChain (fun j i =>
      (Sum.inr j :: block body i).IsChain R) := by
  induction order generalizing start with
  | nil => exact .singleton _
  | cons i rest ih =>
    have hh : ((Sum.inr start :: (body i).map Sum.inl) ++
        Sum.inr i :: word body rest).IsChain R := by
      simpa [word,block,List.flatMap_cons,List.append_assoc] using h
    obtain ⟨hFirst,hRest⟩ := List.isChain_split.mp hh
    apply List.IsChain.cons_cons
    · simpa [block,List.cons_append] using hFirst
    · exact ih i hRest

theorem prescribed_steps (next : I ≃ I) (Q : I → I → Prop)
    (order : List I) (start : I)
    (hOrder : (start :: order).IsChain (fun j i => next j=i))
    (hQ : (start :: order).IsChain Q) :
    ∀ i ∈ order,Q (next.symm i) i := by
  induction order generalizing start with
  | nil => simp
  | cons i rest ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · have he := hOrder.rel
      have he' : next.symm k=start := by rw [←he,next.symm_apply_apply]
      rw [he']
      exact hQ.rel
    · exact ih i hOrder.tail hQ.tail k hk

end OverfullWork.OrderedCycleCutting

end

-- From OverfullWork.OrderedCycleParsing
section

namespace OverfullWork.OrderedCycleCutting
open scoped Classical
variable {I X : Type*}

set_option maxHeartbeats 6000000 in
def rawBlock (q : I × List X) : List (X ⊕ I) :=
  q.2.map Sum.inl ++ [Sum.inr q.1]

set_option maxHeartbeats 6000000 in
def markers (l : List (X ⊕ I)) : List I :=
  l.filterMap fun x => match x with | .inl _ => none | .inr i => some i

set_option maxHeartbeats 6000000 in
theorem raw_blocks_exist (init : List (X ⊕ I)) (last : I) :
    ∃ B : List (I × List X),init ++ [Sum.inr last]=B.flatMap rawBlock := by
  induction init with
  | nil => exact ⟨[(last,[])],by simp [rawBlock]⟩
  | cons x xs ih =>
    obtain ⟨B,hB⟩ := ih
    cases x with
    | inr i =>
      refine ⟨(i,[])::B,?_⟩
      simp only [List.cons_append,List.flatMap_cons,rawBlock,List.map_nil,List.nil_append,
        List.singleton_append]
      rw [←hB]
    | inl x =>
      cases B with
      | nil => simp at hB
      | cons q rest =>
        refine ⟨(q.1,x::q.2)::rest,?_⟩
        simpa only [List.flatMap_cons,rawBlock,List.map_cons,List.cons_append] using
          congrArg (List.cons (Sum.inl x)) hB

set_option maxHeartbeats 6000000 in
theorem markers_raw_blocks (B : List (I × List X)) :
    markers (B.flatMap rawBlock)=B.map Prod.fst := by
  induction B with
  | nil => rfl
  | cons q rest ih =>
    simpa [List.flatMap_cons,rawBlock,markers,List.filterMap_append,List.filterMap_map] using ih

set_option maxHeartbeats 6000000 in
theorem raw_block_index_unique (B : List (I × List X))
    (hSimple : (B.flatMap rawBlock).Nodup)
    (q r : I × List X) (hq : q∈B) (hr : r∈B) (hIndex : q.1=r.1) : q=r := by
  by_contra hne
  have hPairs := (List.nodup_flatMap.mp hSimple).2
  letI : Std.Symm (fun q r : I × List X => List.Disjoint (rawBlock q) (rawBlock r)) :=
    ⟨fun _ _ hh => hh.symm⟩
  have hh := hPairs.forall hq hr hne
  exact hh (a:=Sum.inr q.1) (by simp [rawBlock]) (by simp [rawBlock,hIndex])

set_option maxHeartbeats 6000000 in
noncomputable def parsedBody (B : List (I × List X)) (i : I) : List X :=
  if h : ∃ L,(i,L)∈B then Classical.choose h else []

set_option maxHeartbeats 6000000 in
theorem parsedBody_eq (B : List (I × List X))
    (hSimple : (B.flatMap rawBlock).Nodup) (q : I × List X) (hq : q∈B) :
    parsedBody B q.1=q.2 := by
  have h : ∃ L,(q.1,L)∈B := ⟨q.2,hq⟩
  rw [parsedBody,dif_pos h]
  have he := raw_block_index_unique B hSimple (q.1,Classical.choose h) q
    (Classical.choose_spec h) hq rfl
  exact congrArg Prod.snd he

set_option maxHeartbeats 6000000 in
theorem exists_cycle_blocks (init : List (X ⊕ I)) (last : I)
    (hSimple : (init ++ [Sum.inr last]).Nodup) :
    ∃ body : I → List X,
      word body (markers (init ++ [Sum.inr last]))=init ++ [Sum.inr last] := by
  obtain ⟨B,hB⟩ := raw_blocks_exist init last
  have hSimpleB : (B.flatMap rawBlock).Nodup := by rw [←hB];exact hSimple
  refine ⟨parsedBody B,?_⟩
  rw [hB,markers_raw_blocks]
  unfold word
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro q hq
  simp only [Function.comp_apply,block,parsedBody_eq B hSimpleB q hq,rawBlock]

set_option maxHeartbeats 6000000 in
theorem mem_markers (l : List (X ⊕ I)) (i : I) :
    i∈markers l ↔ Sum.inr i∈l := by
  simp only [markers,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,he⟩
    cases x with
    | inl x => simp at he
    | inr j =>
      have hji : j=i := Option.some.inj he
      subst j
      exact hx
  · intro hi
    exact ⟨Sum.inr i,hi,rfl⟩

end OverfullWork.OrderedCycleCutting

end

-- From OverfullWork.PairedHamiltonDecode
section

namespace OverfullWork.PairedHamiltonDecode
open Finset DirectedEndpointContraction OrderedCycleCutting
open scoped Classical
variable {V : Type*} [Fintype V] {p : ℕ}
variable (a b : Fin p → V) (ha : Function.Injective a) (hb : Function.Injective b)
  (next : Fin p ≃ Fin p)

set_option maxHeartbeats 12000000 in
abbrev Interior := Outside (pairedSet a b)

set_option maxHeartbeats 12000000 in
def decoded (body : Fin p → List (Interior a b)) (i : Fin p) : List V :=
  a i :: (body i).map Subtype.val ++ [b i]

set_option maxHeartbeats 12000000 in
theorem interior_ne_a (x : Interior a b) (i : Fin p) : x.val ≠ a i := by
  intro hh
  apply x.property
  rw [hh]
  exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

set_option maxHeartbeats 12000000 in
theorem interior_ne_b (x : Interior a b) (i : Fin p) : x.val ≠ b i := by
  intro hh
  apply x.property
  rw [hh]
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

set_option maxHeartbeats 12000000 in
theorem terminal_chain_of_relation (D : Digraph V) (R : V → V → Prop)
    (hDG : ∀ {u v},D.Adj u v → R u v)
    (L : List (Interior a b)) (i : Fin p)
    (h : ((L.map Sum.inl) ++ [Sum.inr i]).IsChain
      (pairedContraction D a b ha hb next).Adj) :
    ((L.map Subtype.val) ++ [b i]).IsChain R := by
  induction L with
  | nil => exact .singleton _
  | cons x xs ih =>
    have hTail := ih h.tail
    cases xs with
    | nil =>
      apply List.IsChain.cons_cons _ hTail
      exact hDG h.rel.2
    | cons y ys =>
      apply List.IsChain.cons_cons _ hTail
      exact hDG h.rel.2

set_option maxHeartbeats 12000000 in
theorem decoded_chain_of_relation (D : Digraph V) (R : V → V → Prop)
    (hDG : ∀ {u v},D.Adj u v → R u v)
    (body : Fin p → List (Interior a b)) (i : Fin p)
    (h : (Sum.inr (next.symm i) :: block body i).IsChain
      (pairedContraction D a b ha hb next).Adj) :
    (decoded a b body i).IsChain R := by
  have hTail := terminal_chain_of_relation a b ha hb next D R hDG (body i) i h.tail
  have hEq : next (next.symm i)=i := next.apply_symm_apply i
  cases hL : body i with
  | nil =>
    simp only [decoded,hL,List.map_nil,List.nil_append] at ⊢ hTail
    simp only [block,hL,List.map_nil,List.nil_append] at h
    apply List.IsChain.cons_cons _ hTail
    have he := hDG h.rel.2
    change R (a (next (next.symm i))) (b i) at he
    simpa only [hEq] using he
  | cons x xs =>
    simp only [decoded,hL,List.map_cons,List.cons_append] at ⊢ hTail
    simp only [block,hL,List.map_cons,List.cons_append] at h
    apply List.IsChain.cons_cons _ hTail
    have he := hDG h.rel.2
    change R (a (next (next.symm i))) x.val at he
    simpa only [hEq] using he

set_option maxHeartbeats 12000000 in
theorem decoded_mem (body : Fin p → List (Interior a b)) (i : Fin p) (v : V) :
    v ∈ decoded a b body i ↔
      v=a i ∨ v=b i ∨ ∃ x∈body i,x.val=v := by
  simp only [decoded,List.mem_cons,List.mem_append,List.mem_map,List.mem_singleton,List.not_mem_nil,or_false]
  aesop

set_option maxHeartbeats 12000000 in
theorem decoded_nodup (hab : ∀ i j,a i ≠ b j)
    (body : Fin p → List (Interior a b)) (i : Fin p) (hBody : (body i).Nodup) :
    (decoded a b body i).Nodup := by
  have hMap := hBody.map Subtype.val_injective
  apply List.nodup_cons.mpr
  constructor
  · intro hv
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨x,_,he⟩ := List.mem_map.mp hv
      exact interior_ne_a a b x i he
    · exact hab i i (List.mem_singleton.mp hv)
  · apply List.nodup_append.mpr
    refine ⟨hMap,by simp,?_⟩
    intro x hx y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    have he := List.mem_singleton.mp hy
    subst y
    exact interior_ne_b a b z i

set_option maxHeartbeats 12000000 in
theorem decoded_disjoint (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j,a i ≠ b j)
    (body : Fin p → List (Interior a b)) (i j : Fin p) (hij : i≠j)
    (hDisjoint : List.Disjoint (body i) (body j)) :
    ∀ v,v∈decoded a b body i → v∉decoded a b body j := by
  intro v hi hj
  rw [decoded_mem] at hi hj
  rcases hi with hi|hi|⟨x,hx,rfl⟩ <;>
    rcases hj with hj|hj|⟨y,hy,he⟩
  · exact hij (ha (hi.symm.trans hj))
  · exact hab i j (hi.symm.trans hj)
  · exact interior_ne_a a b y i (he.trans hi)
  · exact hab j i (hj.symm.trans hi)
  · exact hij (hb (hi.symm.trans hj))
  · exact interior_ne_b a b y i (he.trans hi)
  · exact interior_ne_a a b x j hj
  · exact interior_ne_b a b x j hj
  · have hxy : y=x := Subtype.ext he
    subst y
    exact List.disjoint_left.mp hDisjoint hx hy

set_option maxHeartbeats 12000000 in
theorem lists_of_ordered_cycle (D : Digraph V) (R : V → V → Prop)
    (hDG : ∀ {u v},D.Adj u v → R u v)
    (hab : ∀ i j,a i ≠ b j)
    (body : Fin p → List (Interior a b)) (order : List (Fin p)) (start : Fin p)
    (hAll : ∀ i,i∈order)
    (hOrder : (start :: order).IsChain (fun j i => next j=i))
    (hSimple : (word body order).Nodup)
    (hCover : ∀ w,w∈word body order)
    (hCycle : (Sum.inr start :: word body order).IsChain
      (pairedContraction D a b ha hb next).Adj) :
    ∃ body : Fin p → List (Interior a b),
      (∀ i,(decoded a b body i).IsChain R) ∧ (∀ i,(decoded a b body i).Nodup) ∧
      (∀ i j,i≠j → List.Disjoint (decoded a b body i) (decoded a b body j)) ∧
      ∀ v,∃ i,v ∈ decoded a b body i := by
  have hCut := cut_chain (pairedContraction D a b ha hb next).Adj body order start hCycle
  have hSteps := prescribed_steps next _ order start hOrder hCut
  have hChains : ∀ i,(decoded a b body i).IsChain R :=
    fun i => decoded_chain_of_relation a b ha hb next D R hDG body i (hSteps i (hAll i))
  have hBlocks := (List.nodup_flatMap.mp hSimple).1
  have hPairs := (List.nodup_flatMap.mp hSimple).2
  have hBodies : ∀ i,(body i).Nodup := by
    intro i
    have hh := (hBlocks i (hAll i)).of_append_left
    exact hh.of_map Sum.inl
  have hDis : ∀ i j,i≠j → List.Disjoint (body i) (body j) := by
    intro i j hij
    letI : Std.Symm (fun i j : Fin p => List.Disjoint (block body i) (block body j)) :=
      ⟨fun _ _ hh => hh.symm⟩
    have hh := hPairs.forall (hAll i) (hAll j) hij
    apply List.disjoint_left.mpr
    intro x hx hx'
    have hxBlock : Sum.inl x ∈ block body i := by simp [block,hx]
    have hxBlock' : Sum.inl x ∈ block body j := by simp [block,hx']
    exact List.disjoint_left.mp hh hxBlock hxBlock'
  refine ⟨body,hChains,fun i => decoded_nodup a b hab body i (hBodies i),?_,?_⟩
  · intro i j hij v hv hv'
    exact decoded_disjoint a b ha hb hab body i j hij (hDis i j hij) v hv hv'
  · intro v
    by_cases hvA : ∃ i,a i=v
    · obtain ⟨i,rfl⟩ := hvA
      refine ⟨i,?_⟩
      rw [decoded_mem]
      exact Or.inl rfl
    by_cases hvB : ∃ i,b i=v
    · obtain ⟨i,rfl⟩ := hvB
      refine ⟨i,?_⟩
      rw [decoded_mem]
      exact Or.inr (Or.inl rfl)
    have hv : v∉pairedSet a b := by
      simpa only [pairedSet,mem_union,mem_image,mem_univ,true_and,not_or] using
        And.intro hvA hvB
    let x : Interior a b := ⟨v,hv⟩
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp (hCover (Sum.inl x))
    have hx : x∈body i := by simpa [block] using hi
    refine ⟨i,?_⟩
    rw [decoded_mem]
    exact Or.inr (Or.inr ⟨x,hx,rfl⟩)

set_option maxHeartbeats 12000000 in
theorem paths_of_ordered_cycle (D : Digraph V) (G : SimpleGraph V)
    (hDG : ∀ {u v},D.Adj u v → G.Adj u v)
    (hab : ∀ i j,a i ≠ b j)
    (body : Fin p → List (Interior a b)) (order : List (Fin p)) (start : Fin p)
    (hAll : ∀ i,i∈order)
    (hOrder : (start :: order).IsChain (fun j i => next j=i))
    (hSimple : (word body order).Nodup)
    (hCover : ∀ w,w∈word body order)
    (hCycle : (Sum.inr start :: word body order).IsChain
      (pairedContraction D a b ha hb next).Adj) :
    ∃ P : ∀ i,G.Walk (a i) (b i),
      (∀ i,(P i).IsPath) ∧
      (∀ i j,i≠j → ∀ v,v∈(P i).support → v∉(P j).support) ∧
      ∀ v,∃ i,v∈(P i).support := by
  obtain ⟨pieces,hChain,hND,hDisjoint,hSpan⟩ :=
    lists_of_ordered_cycle a b ha hb next D G.Adj hDG hab body order start
      hAll hOrder hSimple hCover hCycle
  let P : ∀ i,G.Walk (a i) (b i) := fun i =>
    (SimpleGraph.Walk.ofSupport (decoded a b pieces i) (by simp [decoded]) (hChain i)).copy
      (by simp [decoded]) (by simp [decoded])
  have hSupport : ∀ i,(P i).support = decoded a b pieces i := by
    intro i
    simp only [P,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_ofSupport]
  refine ⟨P,?_,?_,?_⟩
  · intro i
    rw [SimpleGraph.Walk.isPath_def,hSupport]
    exact hND i
  · intro i j hij v hi hj
    rw [hSupport] at hi hj
    exact hDisjoint i j hij hi hj
  · intro v
    obtain ⟨i,hi⟩ := hSpan v
    exact ⟨i,by rwa [hSupport]⟩

set_option maxHeartbeats 12000000 in
theorem lists_of_hamilton_cycle (D : Digraph V) (R : V → V → Prop)
    (hDG : ∀ {u v},D.Adj u v → R u v)
    (hab : ∀ i j,a i ≠ b j)
    (init : List (Interior a b ⊕ Fin p)) (start : Fin p)
    (hSimple : (init ++ [Sum.inr start]).Nodup)
    (hCover : ∀ w,w∈init ++ [Sum.inr start])
    (hOrder : (start :: markers (init ++ [Sum.inr start])).IsChain
      (fun j i => next j=i))
    (hCycle : (Sum.inr start :: (init ++ [Sum.inr start])).IsChain
      (pairedContraction D a b ha hb next).Adj) :
    ∃ body : Fin p → List (Interior a b),
      (∀ i,(decoded a b body i).IsChain R) ∧ (∀ i,(decoded a b body i).Nodup) ∧
      (∀ i j,i≠j → List.Disjoint (decoded a b body i) (decoded a b body j)) ∧
      ∀ v,∃ i,v ∈ decoded a b body i := by
  obtain ⟨body,hWord⟩ := exists_cycle_blocks init start hSimple
  apply lists_of_ordered_cycle a b ha hb next D R hDG hab body
    (markers (init ++ [Sum.inr start])) start
  · intro i
    exact (mem_markers _ i).mpr (hCover (Sum.inr i))
  · exact hOrder
  · rw [hWord]
    exact hSimple
  · rw [hWord]
    exact hCover
  · rw [hWord]
    exact hCycle

set_option maxHeartbeats 12000000 in
theorem paths_of_hamilton_cycle (D : Digraph V) (G : SimpleGraph V)
    (hDG : ∀ {u v},D.Adj u v → G.Adj u v)
    (hab : ∀ i j,a i ≠ b j)
    (init : List (Interior a b ⊕ Fin p)) (start : Fin p)
    (hSimple : (init ++ [Sum.inr start]).Nodup)
    (hCover : ∀ w,w∈init ++ [Sum.inr start])
    (hOrder : (start :: markers (init ++ [Sum.inr start])).IsChain
      (fun j i => next j=i))
    (hCycle : (Sum.inr start :: (init ++ [Sum.inr start])).IsChain
      (pairedContraction D a b ha hb next).Adj) :
    ∃ P : ∀ i,G.Walk (a i) (b i),
      (∀ i,(P i).IsPath) ∧
      (∀ i j,i≠j → ∀ v,v∈(P i).support → v∉(P j).support) ∧
      ∀ v,∃ i,v∈(P i).support := by
  obtain ⟨body,hWord⟩ := exists_cycle_blocks init start hSimple
  apply paths_of_ordered_cycle a b ha hb next D G hDG hab body
    (markers (init ++ [Sum.inr start])) start
  · intro i
    exact (mem_markers _ i).mpr (hCover (Sum.inr i))
  · exact hOrder
  · rw [hWord]
    exact hSimple
  · rw [hWord]
    exact hCover
  · rw [hWord]
    exact hCycle

end OverfullWork.PairedHamiltonDecode

end

-- From OverfullWork.RealRobustExpansion
section

namespace OverfullWork.RobustExpansion
open SimpleGraph Finset PrunedCore
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 8000000 in
noncomputable def realNeighbourhood (G : SimpleGraph V) [DecidableRel G.Adj]
    (ν : ℝ) (S : Finset V) : Finset V :=
  univ.filter fun v=>ν*(Fintype.card V:ℝ)≤(neighboursIn G S v:ℝ)

set_option maxHeartbeats 8000000 in
def IsRealRobust (G : SimpleGraph V) [DecidableRel G.Adj] (ν τ : ℝ) : Prop :=
  ∀S : Finset V,τ*(Fintype.card V:ℝ)≤(S.card:ℝ) →
    (S.card:ℝ)≤(1-τ)*(Fintype.card V:ℝ) →
    (S.card:ℝ)+ν*(Fintype.card V:ℝ)≤((realNeighbourhood G ν S).card:ℝ)

end OverfullWork.RobustExpansion

end

-- From OverfullWork.RealRobustSpanningLinkage
section

namespace OverfullWork.RobustSpanningLinkage

open Finset DirectedEndpointContraction DirectedPrescribedVertexPath OrderedCycleCutting
open scoped Classical
universe u

set_option maxHeartbeats 800000 in
private def symmetric {V : Type*} (G : SimpleGraph V) : Digraph V := ⟨G.Adj⟩

set_option maxHeartbeats 800000 in
private theorem symmetric_robust {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ν τ : ℝ)
    (h : RobustExpansion.IsRealRobust G ν τ) :
    DirectedRobustExpansion.IsRealRobust (symmetric G) ν τ := by
  intro S hlo hhi
  have hCounts (v : V) : DirectedRobustExpansion.inNeighbours (symmetric G) S v =
      PrunedCore.neighboursIn G S v := by
    rw [RobustExpansion.neighboursIn_eq_filter_card]
    change (S.filter fun u => (symmetric G).Adj u v).card = (S.filter (G.Adj v)).card
    apply congrArg Finset.card
    ext u
    rw [mem_filter, mem_filter]
    exact and_congr_right (fun _ => G.adj_comm u v)
  have hEq : DirectedRobustExpansion.realNeighbourhood (symmetric G) ν S =
      RobustExpansion.realNeighbourhood G ν S := by
    ext v
    rw [DirectedRobustExpansion.realNeighbourhood, RobustExpansion.realNeighbourhood,
      mem_filter, mem_filter, hCounts]
  rw [hEq]
  exact h S hlo hhi

set_option maxHeartbeats 800000 in
private theorem symmetric_inDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    DirectedRobustExpansion.inDegree (symmetric G) v = G.degree v := by
  have hEq : (univ.filter fun u => (symmetric G).Adj u v) = G.neighborFinset v := by
    ext u
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and]
    exact G.adj_comm u v
  exact (congrArg Finset.card hEq).trans (G.card_neighborFinset_eq_degree v)

set_option maxHeartbeats 800000 in
private theorem symmetric_outDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    DirectedRobustExpansion.outDegree (symmetric G) v = G.degree v := by
  have hEq : (univ.filter fun u => (symmetric G).Adj v u) = G.neighborFinset v := by
    ext u
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and]
    rfl
  exact (congrArg Finset.card hEq).trans (G.card_neighborFinset_eq_degree v)

set_option maxHeartbeats 800000 in
private theorem markers_nodup {X I : Type*} {T : List (X ⊕ I)} (h : T.Nodup) :
    (markers T).Nodup := by
  apply h.filterMap
  intro a b i ha hb
  cases a <;> cases b <;> simp_all

set_option maxHeartbeats 800000 in
private theorem marker_order {X : Type*} {k : ℕ} {T : List (X ⊕ Fin (k+1))}
    (hND : T.Nodup) (hSub : (List.ofFn (Sum.inr : Fin (k+1) → X ⊕ Fin (k+1))).Sublist T) :
    markers T = List.ofFn (id : Fin (k+1) → Fin (k+1)) := by
  have hFun : List.ofFn (Sum.inr : Fin (k+1) → X ⊕ Fin (k+1)) =
      (List.ofFn (id : Fin (k+1) → Fin (k+1))).map Sum.inr := by
    rw [List.map_ofFn]
    rfl
  have hSub' : (List.ofFn (id : Fin (k+1) → Fin (k+1))).Sublist (markers T) := by
    rw [hFun] at hSub
    let f : X ⊕ Fin (k+1) → Option (Fin (k+1)) :=
      fun w => match w with | Sum.inl _ => none | Sum.inr i => some i
    have h := hSub.filterMap f
    have hf : f ∘ Sum.inr = some := rfl
    rw [List.filterMap_map, hf, List.filterMap_some] at h
    have hFT : T.filterMap f = markers T := by
      unfold markers
      apply congrArg (fun g => T.filterMap g)
      funext w
      cases w <;> rfl
    rwa [hFT] at h
  have hCard : (markers T).length ≤ k+1 := by
    rw [← List.toFinset_card_of_nodup (markers_nodup hND)]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact (hSub'.eq_of_length_le (by simpa using hCard)).symm

set_option maxHeartbeats 800000 in
theorem exists_paired_ordered_cycle_threshold (ν τ α : ℝ) (hν : 0 < ν)
    (hSmall : ν ≤ 1/64) (hντ : ν ≤ τ) (hτα : 256*τ ≤ α) (hα : α ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N ≤ Fintype.card V → DirectedRobustExpansion.IsRealRobust D ν τ →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (DirectedRobustExpansion.inDegree D v:ℝ)) →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (DirectedRobustExpansion.outDegree D v:ℝ)) →
      ∀ (k : ℕ), ((k+1:ℕ):ℝ) ≤ (ν/4)^3*(Fintype.card V:ℝ) →
      ∀ (a b : Fin (k+1) → V) (ha : Function.Injective a) (hb : Function.Injective b),
        (∀ i j, a i ≠ b j) →
        ∃ init : List (Outside (pairedSet a b) ⊕ Fin (k+1)),
          (init ++ [Sum.inr 0]).Nodup ∧ (∀ w,w ∈ init ++ [Sum.inr 0]) ∧
          (0 :: markers (init ++ [Sum.inr 0])).IsChain
            (fun i j => finRotate (k+1) i = j) ∧
          (Sum.inr 0 :: (init ++ [Sum.inr 0])).IsChain
            (pairedContraction D a b ha hb (finRotate (k+1))).Adj := by
  obtain ⟨N₀,hOrdered⟩ := exists_ordered_hamilton_threshold.{u} (ν/2) (2*τ) (α/2)
    (by positivity) (by linarith only [hSmall]) (by linarith only [hντ,hν])
    (by linarith only [hτα]) (by linarith only [hα])
  obtain ⟨N₁,hN₁⟩ := exists_nat_ge (16/ν)
  refine ⟨max (2*N₀) N₁,?_⟩
  intro V _ D hN hRD hIn hOut k hpBound a b ha hb hab
  let next := finRotate (k+1)
  let H := pairedContraction D a b ha hb next
  let W := Outside (pairedSet a b) ⊕ Fin (k+1)
  have hLarge : 16 ≤ ν*(Fintype.card V:ℝ) := by
    have hCast : (N₁:ℝ) ≤ Fintype.card V := by exact_mod_cast (show N₁ ≤ Fintype.card V by omega)
    rw [mul_comm]
    exact (div_le_iff₀ hν).mp (hN₁.trans hCast)
  have hτ : 0 < τ := hν.trans_le hντ
  have hOrder : 2 ≤ τ*(Fintype.card V:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hντ (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)
    linarith only [h,hLarge]
  let n := Fintype.card V
  have hCarrier : Fintype.card W+(k+1) = n := paired_carrier_card a b ha hb hab
  have hDeficit : n-Fintype.card W = k+1 := by omega
  have hν1 : ν ≤ 1 := by linarith only [hSmall]
  have hν3 : ν^3 ≤ ν := by
    have hν2 := pow_le_pow_left₀ hν.le hν1 2
    have hh := mul_le_mul_of_nonneg_right hν2 hν.le
    nlinarith only [hh]
  have hν3n := mul_le_mul_of_nonneg_right hν3 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hνn := mul_le_mul_of_nonneg_right hν1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hPart : ((k+1:ℕ):ℝ) ≤ ν*(n:ℝ)/64 := by
    change ((k+1:ℕ):ℝ) ≤ (ν/4)^3*(n:ℝ) at hpBound
    nlinarith only [hpBound,hν3n]
  have hLoss : ((k+1:ℕ):ℝ)+1 ≤ ν*(n:ℝ)/4 := by linarith only [hPart,hLarge]
  have hQuarter : ((k+1:ℕ):ℝ) ≤ (n:ℝ)/4 := by linarith only [hLoss,hνn]
  have hQuarterNat : 4*(k+1) ≤ n := by
    exact_mod_cast (show (4:ℝ)*((k+1:ℕ):ℝ) ≤ n by linarith only [hQuarter])
  have hCast : (Fintype.card W:ℝ)+((k+1:ℕ):ℝ) = n := by exact_mod_cast hCarrier
  have hHalf : (n:ℝ)/2 ≤ Fintype.card W := by linarith only [hCast,hQuarter]
  have hScale := mul_le_mul_of_nonneg_left hHalf hν.le
  have hRobust := robust_loopless_contracted D (outgoingRepresentative a b ha next)
    (incomingRepresentative a b hb) ν τ hν hτ hRD
    (by linarith only [hScale,hLarge]) hOrder
    (by rwa [hDeficit]) (by rwa [hDeficit])
  have hνα : ν ≤ α := by linarith only [hν,hντ,hτα]
  have hBudget := mul_le_mul_of_nonneg_right hνα (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  obtain ⟨hdIn,hdOut⟩ := semidegrees_loopless_contracted D (outgoingRepresentative a b ha next)
    (incomingRepresentative a b hb) α (hν.le.trans hνα) hIn hOut
    (by rw [hDeficit]; linarith only [hLoss,hBudget,hLarge])
  have hN' : N₀ ≤ Fintype.card W := by omega
  let start : W := Sum.inr 0
  let marks : List W := List.ofFn (fun i : Fin k => Sum.inr i.succ)
  have hEq : (start :: marks) = List.ofFn (Sum.inr : Fin (k+1) → W) := List.ofFn_succ.symm
  have hND : (start :: marks).Nodup := by
    rw [hEq]
    exact List.nodup_ofFn.mpr Sum.inr_injective
  have hMarks : (marks.length:ℝ) ≤ (ν/2)^3*(Fintype.card W:ℝ) := by
    have hh : (marks.length:ℝ) ≤ ((k+1:ℕ):ℝ) := by simp [marks]
    have hScaled := mul_le_mul_of_nonneg_left hHalf (pow_nonneg (show 0 ≤ ν by positivity) 3)
    have hNν : 0 ≤ ν^3*(n:ℝ) := by positivity
    exact hh.trans (by nlinarith only [hpBound,hScaled,hNν])
  obtain ⟨T,hSimple,hAll,hHead,hCycle,hSub⟩ :=
    hOrdered H hN' hRobust hdIn hdOut start marks hND hMarks
  rw [hEq] at hSub
  have hMarkerEq := marker_order hSimple hSub
  cases T with
  | nil => simp at hHead
  | cons y init =>
    have hy : y = start := Option.some.inj hHead
    subst y
    have hRot : (init ++ [start]).Perm (start :: init) := by
      simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := init) (l₂ := [start]))
    refine ⟨init,hRot.nodup_iff.mpr hSimple,fun w => hRot.mem_iff.mpr (hAll w),?_,hCycle⟩
    · have hStep := DirectedRungCycle.rotate_order (R := fun i j : Fin (k+1) => next i = j)
        (fun _ => rfl)
      have hList : 0 :: markers (init ++ [Sum.inr 0]) = markers (start :: init) ++ [0] := by
        simp only [markers, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          List.cons_append, start]
      rw [hList, hMarkerEq]
      exact hStep

set_option maxHeartbeats 800000 in
private theorem linkage_of_digraph (ν τ α : ℝ) (hν : 0 < ν)
    (hSmall : ν ≤ 1/64) (hντ : ν ≤ τ) (hτα : 256*τ ≤ α) (hα : α ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (G : SimpleGraph V),
      (∀ {u v}, D.Adj u v → G.Adj u v) →
      N ≤ Fintype.card V → DirectedRobustExpansion.IsRealRobust D ν τ →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (DirectedRobustExpansion.inDegree D v:ℝ)) →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (DirectedRobustExpansion.outDegree D v:ℝ)) →
      ∀ {p : ℕ}, 0 < p → (p:ℝ) ≤ ν^4*(Fintype.card V:ℝ) →
      ∀ (a b : Fin p → V), Function.Injective a → Function.Injective b →
        (∀ i j, a i ≠ b j) →
        ∃ P : ∀ i, G.Walk (a i) (b i),
          (∀ i,(P i).IsPath) ∧
          (∀ i j,i ≠ j → ∀ v,v ∈ (P i).support → v ∉ (P j).support) ∧
          ∀ v, ∃ i,v ∈ (P i).support := by
  obtain ⟨N,hN⟩ := exists_paired_ordered_cycle_threshold.{u} ν τ α hν hSmall hντ hτα hα
  refine ⟨N, ?_⟩
  intro V _ D G hDG hn hR hIn hOut p hp hpBound a b ha hb hab
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hScale := mul_le_mul_of_nonneg_right hSmall
    (mul_nonneg (pow_nonneg hν.le 3) (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _))
  have hCount : ((k+1:ℕ):ℝ) ≤ (ν/4)^3*(Fintype.card V:ℝ) := by
    change ((k+1:ℕ):ℝ) ≤ ν^4*(Fintype.card V:ℝ) at hpBound
    nlinarith only [hScale,hpBound]
  obtain ⟨init,hSimple,hCover,hOrder,hCycle⟩ :=
    hN D hn hR hIn hOut k hCount a b ha hb hab
  exact PairedHamiltonDecode.paths_of_hamilton_cycle a b ha hb (finRotate (k+1))
    D G hDG hab init 0 hSimple hCover hOrder hCycle

set_option maxHeartbeats 800000 in
theorem exists_spanning_linkage_threshold (ν τ α : ℝ) (hν : 0 < ν)
    (hSmall : ν ≤ 1/64) (hντ : ν ≤ τ) (hτα : 256*τ ≤ α) (hα : α ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → RobustExpansion.IsRealRobust G ν τ →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (G.degree v:ℝ)) →
      ∀ {p : ℕ}, 0 < p → (p:ℝ) ≤ ν^4*(Fintype.card V:ℝ) →
      ∀ (a b : Fin p → V), Function.Injective a → Function.Injective b →
        (∀ i j, a i ≠ b j) →
        ∃ P : ∀ i, G.Walk (a i) (b i),
          (∀ i,(P i).IsPath) ∧
          (∀ i j,i ≠ j → ∀ v,v ∈ (P i).support → v ∉ (P j).support) ∧
          ∀ v, ∃ i,v ∈ (P i).support := by
  obtain ⟨N, hN⟩ := linkage_of_digraph.{u} ν τ α hν hSmall hντ hτα hα
  refine ⟨N, ?_⟩
  intro V _ _ G _ hSize hRobust hDegree
  exact hN (symmetric G) G (fun h => h) hSize (symmetric_robust G ν τ hRobust)
    (fun v => by rw [symmetric_inDegree]; exact hDegree v)
    (fun v => by rw [symmetric_outDegree]; exact hDegree v)

end OverfullWork.RobustSpanningLinkage

end

-- From OverfullWork.RealDirectedSpanningLinkage
section

namespace OverfullWork.RobustSpanningLinkage

open DirectedRobustExpansion DirectedListRoutes PairedHamiltonDecode
universe u

theorem exists_directed_spanning_linkage_threshold (ν τ α : ℝ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτα : 256*τ ≤ α) (hα : α ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N ≤ Fintype.card V → IsRealRobust D ν τ →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (inDegree D v:ℝ)) →
      (∀ v, α*(Fintype.card V:ℝ) ≤ (outDegree D v:ℝ)) →
      ∀ (k : ℕ), ((k+1:ℕ):ℝ) ≤ (ν/4)^3*(Fintype.card V:ℝ) →
      ∀ (a b : Fin (k+1) → V), Function.Injective a → Function.Injective b →
        (∀ i j, a i ≠ b j) →
        ∃ tail : Fin (k+1) → List V,
          (∀ i, Route D (a i) (b i) (tail i) ∧ (a i :: tail i).Nodup) ∧
          (∀ i j, i ≠ j → List.Disjoint (a i :: tail i) (a j :: tail j)) ∧
          ∀ v, ∃ i, v ∈ a i :: tail i := by
  obtain ⟨N,hN⟩ := exists_paired_ordered_cycle_threshold.{u} ν τ α hν
    (by linarith only [hντ,hτα,hα]) hντ hτα hα
  refine ⟨N,?_⟩
  intro V _ D hn hRobust hIn hOut k hp a b ha hb hab
  obtain ⟨init,hSimple,hCover,hOrder,hCycle⟩ :=
    hN D hn hRobust hIn hOut k hp a b ha hb hab
  obtain ⟨body,hChain,hND,hDisjoint,hAll⟩ := lists_of_hamilton_cycle a b ha hb
    (finRotate (k+1)) D D.Adj (fun h => h) hab init 0 hSimple hCover hOrder hCycle
  let tail := fun i => (body i).map Subtype.val ++ [b i]
  refine ⟨tail,fun i => ⟨⟨hChain i, ?_⟩, hND i⟩,hDisjoint,hAll⟩
  change ((a i :: (body i).map Subtype.val) ++ [b i]).getLast? = some (b i)
  exact (List.getLast?_append_of_ne_nil _ (by simp)).trans rfl

end OverfullWork.RobustSpanningLinkage

end

-- From DenseLovaszEngine
section

namespace DenseLovaszEngine
open Finset
open scoped Classical
open DenseLovasz.MatchingContraction
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem degree_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    DenseLovasz.Islands.vertexDegree G x = G.degree x := by
  classical
  unfold DenseLovasz.Islands.vertexDegree
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  apply Finset.ext
  intro y

  simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]

theorem robust_adapter (G : SimpleGraph V) [DecidableRel G.Adj] (nu tau : ℝ)
    (h : DenseLovasz.RobustTransfer.Robust G nu tau) :
    OverfullWork.RobustExpansion.IsRealRobust G nu tau := by
  classical
  have he (S : Finset V) : DenseLovasz.RobustTransfer.robustN G nu S =
      OverfullWork.RobustExpansion.realNeighbourhood G nu S := by
    have hCount (x : V) : DenseLovasz.Incidence.localCount G S x =
        (OverfullWork.PrunedCore.neighboursIn G S x : ℝ) := by
      rw [OverfullWork.RobustExpansion.neighboursIn_eq_filter_card]
      unfold DenseLovasz.Incidence.localCount
      apply congrArg (fun n : ℕ => (n : ℝ))
      apply congrArg Finset.card
      apply Finset.ext
      intro y
      simp only [@Finset.mem_filter]
    unfold DenseLovasz.RobustTransfer.robustN OverfullWork.RobustExpansion.realNeighbourhood
    apply Finset.ext
    intro x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hCount]
  intro S hlo hhi
  rw [← he]
  exact h S hlo hhi

theorem directed_adapter (D : Digraph V) (nu tau : ℝ)
    (h : DirRobust D nu tau) :
    OverfullWork.DirectedRobustExpansion.IsRealRobust D nu tau := by
  exact h

theorem undirected_linkage (nu tau alpha : ℝ) (hNu : 0 < nu)
    (hNuTau : nu ≤ tau) (hHierarchy : 256*tau ≤ alpha) (hAlpha : alpha ≤ 1) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      N ≤ Fintype.card W → DenseLovasz.RobustTransfer.Robust G nu tau →
      (∀ v, alpha*(Fintype.card W : ℝ) ≤ (DenseLovasz.Islands.vertexDegree G v : ℝ)) →
      ∀ p : ℕ, 0 < p → (p : ℝ) ≤ nu^4*(Fintype.card W : ℝ) →
      ∀ (a b : Fin p → W), Function.Injective a → Function.Injective b →
        (∀ i j, a i ≠ b j) →
        ∃ P : ∀ i, G.Walk (a i) (b i),
          (∀ i, (P i).IsPath) ∧
          (∀ i j, i ≠ j → ∀ v, v ∈ (P i).support → v ∉ (P j).support) ∧
          ∀ v, ∃ i, v ∈ (P i).support := by
  obtain ⟨N,hN⟩ := OverfullWork.RobustSpanningLinkage.exists_spanning_linkage_threshold.{u}
    nu tau alpha hNu (by linarith only [hNuTau,hHierarchy,hAlpha]) hNuTau hHierarchy hAlpha
  refine ⟨N,?_⟩
  intro W _ _ G _ hn hRob hDeg p hp hpBound a b ha hb hab
  apply hN G hn (robust_adapter G nu tau hRob) ?_ hp hpBound a b ha hb hab
  intro x
  rw [← degree_eq G x]
  exact hDeg x

theorem opposite_side_contracted_linkage
    (nu tau alpha : ℝ) (hNu : 0 < nu) (hNuTau : nu/2 ≤ tau)
    (hHierarchy : 256*tau ≤ alpha/2) (hAlpha : alpha/2 ≤ 1) :
    ∃ N : ℕ, ∀ {A : Type u} {B : Type v}
      [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
      (r : A → B → Prop) (X : Finset A) (Y : Finset B),
      N ≤ Fintype.card A →
      Fintype.card A = Fintype.card B →
      RelRobust r nu tau →
      (∀ a, alpha*(Fintype.card A : ℝ) ≤ (countFrom r univ a : ℝ)) →
      (∀ b, alpha*(Fintype.card A : ℝ) ≤ (countTo r univ b : ℝ)) →
      (X.card : ℝ) ≤ nu*(Fintype.card A : ℝ)/2 →
      (X.card : ℝ) ≤ alpha*(Fintype.card A : ℝ)/2 →
      (Y.card : ℝ) ≤ alpha*(Fintype.card A : ℝ)/2 →
      1 ≤ nu*(Fintype.card A : ℝ)/2 →
      1 ≤ alpha*(Fintype.card A : ℝ)/2 →
      ∀ k : ℕ, ((k+1 : ℕ) : ℝ) ≤ ((nu/2)/4)^3*(Fintype.card A : ℝ) →
      ∀ (a : Fin (k+1) → A) (b : Fin (k+1) → B),
        Function.Injective a → Function.Injective b →
        (∀ i, a i ∈ X) → (∀ i, b i ∈ Y) →
        ∃ (M : A ≃ B) (tail : Fin (k+1) → List A),
          (∀ x, r x (M x)) ∧
          (∀ i, OverfullWork.DirectedListRoutes.Route (contract r M) (M.symm (b i)) (a i) (tail i) ∧
            (M.symm (b i) :: tail i).Nodup) ∧
          (∀ i j, i ≠ j → List.Disjoint (M.symm (b i) :: tail i) (M.symm (b j) :: tail j)) ∧
          ∀ x, ∃ i, x ∈ M.symm (b i) :: tail i := by
  classical
  obtain ⟨N,hN⟩ := OverfullWork.RobustSpanningLinkage.exists_directed_spanning_linkage_threshold.{u}
    (nu/2) tau (alpha/2) (by positivity) hNuTau hHierarchy hAlpha
  refine ⟨N,?_⟩
  intro A B _ _ _ _ _ r X Y hn hEq hR hA hB hX hXA hYA hOneN hOneA k hp a b ha hb haX hbY
  have hTau : tau ≤ alpha/2 := by
    have hPos : 0 < nu/2 := by positivity
    linarith only [hHierarchy,hNuTau,hPos]
  obtain ⟨M,hM,hAvoid,hRob,hIn,hOut⟩ :=
    exists_contraction r X Y nu tau alpha hEq hNu hTau hR hA hB hX hXA hYA hOneN hOneA
  have hStart : Function.Injective (fun i => M.symm (b i)) := M.symm.injective.comp hb
  have hDistinct : ∀ i j, M.symm (b i) ≠ a j := by
    intro i j hij
    have hEq' : b i = M (a j) := by
      simpa using congrArg M hij
    exact hAvoid (a j) (haX j) (hEq' ▸ hbY i)
  obtain ⟨tail,hPaths,hDis,hCover⟩ :=
    hN (contract r M) hn (directed_adapter _ _ _ hRob)
      hIn hOut k hp (fun i => M.symm (b i)) a hStart ha hDistinct
  exact ⟨M,tail,hM,hPaths,hDis,hCover⟩

open DenseLovasz.RelationBridge DenseLovasz.PathDecode

theorem physical_bipartite_linkage
    (nu tau alpha : ℝ) (hNu : 0 < nu) (hNuTau : nu/2 ≤ tau)
    (hHierarchy : 256*tau ≤ alpha/2) (hAlpha : alpha/2 ≤ 1) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G H : SimpleGraph W) (A B : Finset W) [Nonempty A],
      (∀ x y, H.Adj x y → G.Adj x y) →
      N ≤ A.card → A.card = B.card → Disjoint A B → A ∪ B = univ →
      DenseLovasz.BipartiteExpansion.BipRobust H A B nu tau →
      (∀ a ∈ A, ∀ v, H.Adj a v → v ∈ B) →
      (∀ b ∈ B, ∀ v, H.Adj b v → v ∈ A) →
      (∀ v, alpha*(A.card : ℝ) ≤ (DenseLovasz.Islands.vertexDegree H v : ℝ)) →
      1 ≤ nu*(A.card : ℝ)/2 →
      1 ≤ alpha*(A.card : ℝ)/2 →
      ∀ k : ℕ,
        ((k+1 : ℕ) : ℝ) ≤ ((nu/2)/4)^3*(A.card : ℝ) →
        ((k+1 : ℕ) : ℝ) ≤ nu*(A.card : ℝ)/2 →
        ((k+1 : ℕ) : ℝ) ≤ alpha*(A.card : ℝ)/2 →
        ∀ (a : Fin (k+1) → A) (b : Fin (k+1) → B),
          Function.Injective a → Function.Injective b →
          ∃ P : Fin (k+1) → List W,
            (∀ i, (P i).head? = some (b i).val ∧
              (P i).getLast? = some (a i).val ∧
              (P i).Nodup ∧ (P i).IsChain G.Adj) ∧
            (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
            ∀ v, ∃ i, v ∈ P i := by
  classical
  obtain ⟨N,hN⟩ := opposite_side_contracted_linkage.{u,u} nu tau alpha
    hNu hNuTau hHierarchy hAlpha
  refine ⟨N,?_⟩
  intro W _ _ G H A B _ hGH hn hEq hDis hCover hR hAB hBA hD
    hOneN hOneA k hp hpN hpA a b ha hb
  let X : Finset A := univ.image a
  let Y : Finset B := univ.image b
  have hX : (X.card : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by
    have hCard : X.card ≤ k+1 := by
      simpa [X] using (card_image_le (s := (univ : Finset (Fin (k+1)))) (f := a))
    exact_mod_cast hCard
  have hY : (Y.card : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by
    have hCard : Y.card ≤ k+1 := by
      simpa [Y] using (card_image_le (s := (univ : Finset (Fin (k+1)))) (f := b))
    exact_mod_cast hCard
  have hDA (v : A) : alpha*(Fintype.card A : ℝ) ≤
      (countFrom (rel H A B) univ v : ℝ) := by
    rw [degree_from H A B hAB v,Fintype.card_coe]
    exact hD v.val
  have hDB (v : B) : alpha*(Fintype.card A : ℝ) ≤
      (countTo (rel H A B) univ v : ℝ) := by
    rw [degree_to H A B hBA v,Fintype.card_coe]
    exact hD v.val
  obtain ⟨M,tail,hM,hPaths,hSep,hAll⟩ := hN (rel H A B) X Y
    (by simpa only [Fintype.card_coe] using hn)
    (by simpa only [Fintype.card_coe] using hEq)
    (relation_robust H A B hEq nu tau hR) hDA hDB
    (by simpa only [Fintype.card_coe] using hX.trans hpN)
    (by simpa only [Fintype.card_coe] using hX.trans hpA)
    (by simpa only [Fintype.card_coe] using hY.trans hpA)
    (by simpa only [Fintype.card_coe] using hOneN)
    (by simpa only [Fintype.card_coe] using hOneA) k
    (by simpa only [Fintype.card_coe] using hp)
    a b ha hb (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have hDisj : ∀ (x : A) (y : B), x.val ≠ y.val := by
    intro x y he
    exact Finset.disjoint_left.mp hDis x.property (he.symm ▸ y.property)
  have hC : ∀ v : W, (∃ x : A, x.val = v) ∨ (∃ y : B, y.val = v) := by
    intro v
    have hv : v ∈ A ∪ B := by rw [hCover]; exact mem_univ _
    rcases mem_union.mp hv with hv|hv
    · exact Or.inl ⟨⟨v,hv⟩,rfl⟩
    · exact Or.inr ⟨⟨v,hv⟩,rfl⟩
  exact decode_family G (rel H A B) M Subtype.val Subtype.val
    Subtype.val_injective Subtype.val_injective hDisj hC
    (fun x y h => hGH x.val y.val h) hM a b tail
    (fun i => (hPaths i).1.1) (fun i => (hPaths i).1.2)
    (fun i => (hPaths i).2) hSep hAll

open DenseLovasz.Islands DenseLovasz.IronCut DenseLovasz.GlobalIslands
open DenseLovasz.BipartiteExpansion

theorem local_bipartite_threshold (kappa : ℝ) (hk : 0 < kappa)
    (hkSmall : kappa ≤ 1/4) (C : ℕ) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G H : SimpleGraph W) (c : W → Bool),
      (∀ x y, H.Adj x y → G.Adj x y) →
      Bipartite H c → Transitive H →
      (side c false).Nonempty →
      (side c false).card = (side c true).card →
      N ≤ (side c false).card →
      (∀ v, kappa*((side c false).card : ℝ) ≤ (vertexDegree H v : ℝ)) →
      IsIron H (kappa*((side c false).card : ℝ)) →
      ∀ k : ℕ, k+1 ≤ C →
        ∀ (a : Fin (k+1) → (side c false)) (b : Fin (k+1) → (side c true)),
          Function.Injective a → Function.Injective b →
          ∃ P : Fin (k+1) → List W,
            (∀ i, (P i).head? = some (b i).val ∧
              (P i).getLast? = some (a i).val ∧
              (P i).Nodup ∧ (P i).IsChain G.Adj) ∧
            (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
            ∀ v, ∃ i, v ∈ P i := by
  classical
  let nu := kappa^2/32768
  let tau := kappa/2048
  have hNu : 0 < nu := by dsimp [nu]; positivity
  have hTau : 0 < tau := by dsimp [tau]; positivity
  have hSq : kappa^2 ≤ kappa := by
    have h := mul_le_mul_of_nonneg_left (show kappa ≤ 1 by linarith) hk.le
    nlinarith only [h]
  have hNuTau : nu/2 ≤ tau := by
    dsimp [nu,tau]
    linarith only [hSq,hk]
  have hHierarchy : 256*tau ≤ kappa/2 := by dsimp [tau]; linarith
  have hAlpha : kappa/2 ≤ 1 := by linarith
  have hPay : 6*nu < kappa*tau/2 := by
    dsimp [nu,tau]
    have h := sq_pos_of_pos hk
    nlinarith only [h]
  obtain ⟨N0,hN0⟩ := physical_bipartite_linkage.{u} nu tau kappa
    hNu hNuTau hHierarchy hAlpha
  let scale : ℝ := min (((nu/2)/4)^3) (min (nu/2) (kappa/2))
  have hs : 0 < scale := by
    dsimp [scale]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨N1,hN1⟩ := exists_nat_ge (((C+1 : ℕ) : ℝ)/scale)
  refine ⟨max N0 N1,?_⟩
  intro W _ _ G H c hGH hB hTr hNon hEq hn hDeg hIron k hp a b ha hb
  let A := side c false
  let B := side c true
  have hN0' : N0 ≤ A.card := (le_max_left _ _).trans hn
  have hN1' : (N1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast (show N1 ≤ A.card from (le_max_right _ _).trans hn)
  have hBudget : ((C+1 : ℕ) : ℝ) ≤ scale*(A.card : ℝ) := by
    have h := (div_le_iff₀ hs).mp (hN1.trans hN1')
    simpa only [mul_comm] using h
  have hS1 : scale ≤ ((nu/2)/4)^3 := min_le_left _ _
  have hS2 : scale ≤ nu/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hS3 : scale ≤ kappa/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hm : 0 ≤ (A.card : ℝ) := by positivity
  have hpC : ((k+1 : ℕ) : ℝ) ≤ ((C+1 : ℕ) : ℝ) := by
    exact_mod_cast (show k+1 ≤ C+1 by omega)
  have hOne : (1:ℝ) ≤ ((C+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ C+1 by omega)
  have hP1 := hpC.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS1 hm))
  have hP2 := hpC.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS2 hm))
  have hP3 := hpC.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS3 hm))
  have hO1 : 1 ≤ nu*(A.card : ℝ)/2 := by
    have h := hOne.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS2 hm))
    linarith only [h]
  have hO2 : 1 ≤ kappa*(A.card : ℝ)/2 := by
    have h := hOne.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS3 hm))
    linarith only [h]
  obtain ⟨x,hx⟩ := hNon
  letI : Nonempty A := ⟨⟨x,hx⟩⟩
  let d := vertexDegree H x
  have hReg : ∀ v, vertexDegree H v = d := by
    intro v
    obtain ⟨e,he,hev⟩ := hTr v x
    simpa [d,hev] using degree_aut H e he v
  have hRob : BipRobust H A B nu tau := by
    exact bip_robust_of_iron H c hB false hEq ⟨x,hx⟩ d hReg kappa nu tau
      hk hNu hTau (by dsimp [tau]; linarith) hPay hIron
  have hDis : Disjoint A B := side_disjoint c false
  have hCover : A ∪ B = univ := sides_cover c false
  have hAB : ∀ x ∈ A, ∀ y, H.Adj x y → y ∈ B := by
    intro x hx y hy
    exact neighbors_opposite H c hB false hx hy
  have hBA : ∀ x ∈ B, ∀ y, H.Adj x y → y ∈ A := by
    intro x hx y hy
    exact neighbors_opposite H c hB true hx hy
  exact hN0 G H A B hGH hN0' hEq hDis hCover hRob hAB hBA hDeg hO1 hO2 k
    hP1 (by linarith only [hP2]) (by linarith only [hP3]) a b ha hb

open DenseLovasz.ReferenceRouting DenseLovasz.RobustTransfer
open DenseLovasz.BipartiteCore

theorem robust_router_threshold (kappa : ℝ) (hk : 0 < kappa)
    (hkSmall : kappa ≤ 1/4) (C : ℕ) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      N ≤ Fintype.card W →
      Robust G (kappa^3/32768) (kappa/1024) →
      (∀ v, kappa*(Fintype.card W : ℝ) ≤ (vertexDegree G v : ℝ)) →
      Router G C (fun _ _ => True) := by
  classical
  let nu := kappa^3/32768
  let tau := kappa/1024
  have hNu : 0 < nu := by dsimp [nu]; positivity
  have hSq : kappa^2 ≤ kappa := by
    have hh := mul_le_mul_of_nonneg_left (show kappa ≤ 1 by linarith) hk.le
    nlinarith only [hh]
  have hCube : kappa^3 ≤ kappa^2 := by
    have hh := mul_le_mul_of_nonneg_left (show kappa ≤ 1 by linarith) (sq_nonneg kappa)
    nlinarith only [hh]
  have hNuTau : nu ≤ tau := by dsimp [nu,tau]; linarith only [hCube,hSq,hk]
  have hHierarchy : 256*tau ≤ kappa := by dsimp [tau]; linarith
  obtain ⟨N0,hN0⟩ := undirected_linkage.{u} nu tau kappa hNu hNuTau hHierarchy (by linarith)
  have hNu4 : 0 < nu^4 := by positivity
  obtain ⟨N1,hN1⟩ := exists_nat_ge ((C : ℝ)/(nu^4))
  refine ⟨max N0 N1,?_⟩
  intro W _ _ G _ hN hRob hDeg
  intro J _ _ hPos hCap a b ha hb hab _
  let E := Fintype.equivFin J
  have hN1' : (N1 : ℝ) ≤ Fintype.card W := by
    exact_mod_cast (show N1 ≤ Fintype.card W from (le_max_right _ _).trans hN)
  have hPay : (C : ℝ) ≤ nu^4*(Fintype.card W : ℝ) := by
    have hh := (div_le_iff₀ hNu4).mp (hN1.trans hN1')
    simpa only [mul_comm] using hh
  have hBound : (Fintype.card J : ℝ) ≤ nu^4*(Fintype.card W : ℝ) :=
    (by exact_mod_cast hCap : (Fintype.card J : ℝ) ≤ C).trans hPay
  obtain ⟨R,hPath,hDis,hAll⟩ := hN0 G ((le_max_left _ _).trans hN) hRob hDeg
    (Fintype.card J) hPos hBound (a ∘ E.symm) (b ∘ E.symm)
    (ha.comp E.symm.injective) (hb.comp E.symm.injective)
    (fun i j => hab (E.symm i) (E.symm j))
  apply reindex_routes G E a b
  exact ⟨R,hPath,hDis,hAll⟩

theorem bipartite_router_threshold (kappa : ℝ) (hk : 0 < kappa)
    (hkSmall : kappa ≤ 1/4) (C : ℕ) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G H : SimpleGraph W) (c : W → Bool),
      (∀ x y, H.Adj x y → G.Adj x y) →
      Bipartite H c → Transitive H →
      (side c false).Nonempty →
      (side c false).card = (side c true).card →
      N ≤ (side c false).card →
      (∀ v, kappa*((side c false).card : ℝ) ≤ (vertexDegree H v : ℝ)) →
      IsIron H (kappa*((side c false).card : ℝ)) →
      Router G C (fun a b => c a = false ∧ c b = true) := by
  classical
  obtain ⟨N,hN⟩ := local_bipartite_threshold.{u} kappa hk hkSmall C
  refine ⟨N,?_⟩
  intro W _ _ G H c hGH hB hTr hNon hEq hn hDeg hIron
  intro J _ _ hPos hCap a b ha hb hab hColor
  let k := Fintype.card J - 1
  have hK : k+1 = Fintype.card J := by dsimp [k]; omega
  let E : J ≃ Fin (k+1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hK])
  let a' : Fin (k+1) → (side c false) := fun i =>
    ⟨a (E.symm i),mem_filter.mpr ⟨mem_univ _,(hColor (E.symm i)).1⟩⟩
  let b' : Fin (k+1) → (side c true) := fun i =>
    ⟨b (E.symm i),mem_filter.mpr ⟨mem_univ _,(hColor (E.symm i)).2⟩⟩
  have ha' : Function.Injective a' := by
    intro i j h
    exact E.symm.injective (ha (congrArg Subtype.val h))
  have hb' : Function.Injective b' := by
    intro i j h
    exact E.symm.injective (hb (congrArg Subtype.val h))
  obtain ⟨L,hL,hDis,hAll⟩ := hN G H c hGH hB hTr hNon hEq hn hDeg hIron
    k (by rw [hK]; exact hCap) a' b' ha' hb'
  apply reindex_routes G E a b
  exact routes_of_reverse_lists G (a ∘ E.symm) (b ∘ E.symm) L hL hDis hAll

theorem iron_router_threshold (kappa : ℝ) (hk : 0 < kappa)
    (hkSmall : kappa ≤ 1/4) (C : ℕ) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      N ≤ Fintype.card W → Transitive G →
      (∀ v, kappa*(Fintype.card W : ℝ) ≤ (vertexDegree G v : ℝ)) →
      IsIron G (kappa*(Fintype.card W : ℝ)) →
      Router G C (fun _ _ => True) ∨
      ∃ c : W → Bool, CutInvariant G c ∧
        (side c false).Nonempty ∧ (side c true).Nonempty ∧
        (side c false).card = (side c true).card ∧
        (∀ v, (kappa/2)*(Fintype.card W : ℝ) ≤
          (vertexDegree (crossing G c) v : ℝ)) ∧
        Router G C (fun a b => c a = false ∧ c b = true) := by
  classical
  obtain ⟨Nr,hNr⟩ := robust_router_threshold.{u} kappa hk hkSmall C
  obtain ⟨Nb,hNb⟩ := bipartite_router_threshold.{u} kappa hk hkSmall C
  refine ⟨max Nr (2*Nb),?_⟩
  intro W _ _ _ G _ hn hTr hDeg hIron
  rcases dichotomy G hTr kappa hk hkSmall hDeg hIron with hR|⟨c,hInv,h0,h1,hBal,hTrH,hDegH,hIronH⟩
  · exact Or.inl (hNr G ((le_max_left _ _).trans hn) hR hDeg)
  · right
    refine ⟨c,hInv,h0,h1,hBal,hDegH,?_⟩
    have hCard : (side c false).card+(side c true).card = Fintype.card W := by
      have h := card_add_card_compl (side c false)
      rw [side_compl c false] at h
      exact h
    have hTwice : Fintype.card W = 2*(side c false).card := by omega
    have hNb' : Nb ≤ (side c false).card := by
      have h := (le_max_right Nr (2*Nb)).trans hn
      omega
    have hReal : (kappa/2)*(Fintype.card W : ℝ) =
        kappa*((side c false).card : ℝ) := by
      rw [hTwice,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [hReal] at hDegH hIronH
    exact hNb G (crossing G c) c (fun _ _ h => h.1)
      (crossing_is_bipartite G c) hTrH h0 hBal hNb' hDegH hIronH

open DenseLovasz.FinalAssembly DenseLovasz.CoarseLabels
open DenseLovasz.CoherentRefinement DenseLovasz.Refinement
open DenseLovasz.Parameters

theorem exists_adj_of_positive_degree {W : Type u} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (x : W) (h : 0 < vertexDegree G x) :
    ∃ y, G.Adj x y := by
  classical
  unfold vertexDegree at h
  obtain ⟨y,hy⟩ := Finset.card_pos.mp h
  exact ⟨y,(mem_filter.mp hy).2⟩

theorem dense_integer (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (G : SimpleGraph W) [DecidableRel G.Adj],
        N ≤ Fintype.card W → G.Connected → Transitive G →
        (∀ v, Fintype.card W ≤ k*vertexDegree G v) →
        G.IsHamiltonian := by
  classical
  let R := 16*k^2
  let C := 2*(2*R)^2
  let D := 3*k
  let L := 384*k^3*ironScale k
  have hDpos : 0 < D := by dsimp [D]; omega
  have hLpos : 0 < L := by dsimp [L,ironScale]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hCpos : 1 ≤ C := by
    have hh : 0 < C := by dsimp [C]; positivity
    omega
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hLreal : 0 < (L : ℝ) := by exact_mod_cast hLpos
  let kappa : ℝ := min (1/4) (min (1/(D:ℝ)) (1/(L:ℝ)))
  have hK : 0 < kappa := by
    dsimp [kappa]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hKsmall : kappa ≤ 1/4 := min_le_left _ _
  have hKD : kappa ≤ 1/(D:ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hKL : kappa ≤ 1/(L:ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N0,hRouter⟩ := iron_router_threshold.{u} kappa hK hKsmall C
  let Nloc := max N0 3
  let N := max 3 (max (threshold k) (max (D*Nloc) (4*(2*R)^4+1)))
  refine ⟨N,le_max_left _ _,?_⟩
  intro W _ _ G _ hn hConn hTr hDense
  let n := Fintype.card W
  letI : Nonempty W := hConn.nonempty
  have hLarge : max (threshold k) (max (D*Nloc) (4*(2*R)^4+1)) ≤ n :=
    (le_max_right _ _).trans hn
  have hStructure : threshold k ≤ n := (le_max_left _ _).trans hLarge
  have hOther : max (D*Nloc) (4*(2*R)^4+1) ≤ n :=
    (le_max_right _ _).trans hLarge
  have hLocalScale : D*Nloc ≤ n := (le_max_left _ _).trans hOther
  have hEdgesScale : 4*(2*R)^4 < n := by
    have h := (le_max_right (D*Nloc) (4*(2*R)^4+1)).trans hOther
    omega
  obtain ⟨P,b,hInv,hCount,hb,hIronScale,hBlocks⟩ :=
    eventual_iron_partition G k hk hTr hStructure hDense
  let x0 : W := Classical.choice ‹Nonempty W›
  let b0 := blockLabel P x0
  let U := ↥b0.val
  let H := blockHost G P b0
  let x : U := ⟨x0,blockLabel_mem P x0⟩
  letI : Nonempty U := ⟨x⟩
  letI : DecidableRel H.Adj := Classical.decRel _
  obtain ⟨hTrH,hDH,hIronH⟩ := hBlocks x0
  have hTr' : Transitive H := hTrH
  have hD' : ∀ v : U, n ≤ D*vertexDegree H v := hDH
  have hIron' : IsIron H (b:ℝ) := hIronH
  have hOrderLe : Fintype.card U ≤ n := by
    exact Fintype.card_le_of_injective (fun v : U => v.val) Subtype.val_injective
  have hDegLe : vertexDegree H x ≤ Fintype.card U := by
    unfold vertexDegree
    exact card_le_univ _
  have hM : Nloc ≤ Fintype.card U := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left h hDpos
    exact (not_lt_of_ge (hLocalScale.trans ((hD' x).trans
      (Nat.mul_le_mul_left D hDegLe)))) hlt
  have hN0 : N0 ≤ Fintype.card U := (le_max_left _ _).trans hM
  have hThree : 3 ≤ Fintype.card U := (le_max_right _ _).trans hM
  have hOrderPos : 0 < (Fintype.card U : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card U)
  have hDegree : ∀ v : U, kappa*(Fintype.card U : ℝ) ≤ (vertexDegree H v : ℝ) := by
    intro v
    have h : (Fintype.card U : ℝ) ≤ (D:ℝ)*(vertexDegree H v : ℝ) := by
      exact_mod_cast hOrderLe.trans (hD' v)
    calc
      _ ≤ (1/(D:ℝ))*(Fintype.card U : ℝ) :=
        mul_le_mul_of_nonneg_right hKD hOrderPos.le
      _ = (Fintype.card U : ℝ)/(D:ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hDreal).mpr (by simpa only [mul_comm] using h)
  have hIronBudget : kappa*(Fintype.card U : ℝ) ≤ (b:ℝ) := by
    have h : (Fintype.card U : ℝ) ≤ (L:ℝ)*(b:ℝ) := by
      exact_mod_cast hOrderLe.trans hIronScale
    calc
      _ ≤ (1/(L:ℝ))*(Fintype.card U : ℝ) :=
        mul_le_mul_of_nonneg_right hKL hOrderPos.le
      _ = (Fintype.card U : ℝ)/(L:ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hLreal).mpr (by simpa only [mul_comm] using h)
  have hIronNorm : IsIron H (kappa*(Fintype.card U : ℝ)) :=
    iron_mono H _ _ hIronBudget hIron'
  have hR : Fintype.card (Block P) ≤ R := by
    rw [Fintype.card_coe]
    exact hCount
  have hFine : Fintype.card (Block P × Bool) ≤ 2*R := by
    rw [Fintype.card_prod,Fintype.card_bool]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 hR
  have hCoarse : Fintype.card (Block P) ≤ 2*R := by omega
  have hSizeR : 4*(Fintype.card (Block P))^4 < n := by
    have h : 4*(Fintype.card (Block P))^4 ≤ 4*(2*R)^4 := by gcongr
    exact h.trans_lt hEdgesScale
  have hSizeB : 4*(Fintype.card (Block P × Bool))^4 < n := by
    have h : 4*(Fintype.card (Block P × Bool))^4 ≤ 4*(2*R)^4 := by gcongr
    exact h.trans_lt hEdgesScale
  have hCapR : 2*(Fintype.card (Block P))^2 ≤ C := by dsimp [C]; gcongr
  have hCapB : 2*(Fintype.card (Block P × Bool))^2 ≤ C := by dsimp [C]; gcongr
  rcases hRouter H hN0 hTr' hDegree hIronNorm with hRob|⟨c,hCut,h0,h1,hBal,hCrossDeg,hBip⟩
  · by_cases hSingle : Subsingleton (Block P)
    · letI : Subsingleton (Block P) := hSingle
      have hxPos : 0 < vertexDegree H x := by
        have hh := (mul_pos hK hOrderPos).trans_le (hDegree x)
        exact_mod_cast hh
      obtain ⟨y,hxy⟩ := exists_adj_of_positive_degree H x hxPos
      exact single_block_lift G P b0
        (router_cycle H C (fun _ _ => True) hRob hCpos hThree x y hxy trivial)
    · letI : Nontrivial (Block P) := not_subsingleton_iff_nontrivial.mp hSingle
      exact robust_blocks G P hInv hTr hConn.preconnected b0 C hSizeR hCapR hRob
  · by_cases hSingle : Subsingleton (Block P)
    · letI : Subsingleton (Block P) := hSingle
      obtain ⟨a,ha⟩ := h0
      have hca : c a = false := (mem_filter.mp ha).2
      have haPos : 0 < vertexDegree (crossing H c) a := by
        have hh := (mul_pos (show 0 < kappa/2 by positivity) hOrderPos).trans_le (hCrossDeg a)
        exact_mod_cast hh
      obtain ⟨z,haz⟩ := exists_adj_of_positive_degree (crossing H c) a haPos
      have hcz : c z = true := by
        have hne := haz.2
        cases hz : c z <;> simp_all
      exact single_block_lift G P b0
        (router_cycle H C (fun v w => c v = false ∧ c w = true) hBip hCpos hThree
          a z haz.1 ⟨hca,hcz⟩)
    · letI : Nontrivial (Block P) := not_subsingleton_iff_nontrivial.mp hSingle
      have hCut' : LocalCutInvariant G P b0 c := by
        intro e he
        obtain ⟨i,hi⟩ := hCut e he
        refine ⟨i,?_⟩
        intro v
        have h := hi v
        change c v = flipBit i (c (e v)) at h
        calc
          c (e v) = flipBit i (flipBit i (c (e v))) :=
            (flipBit_invol i (c (e v))).symm
          _ = flipBit i (c v) := congrArg (flipBit i) h.symm
      have hSides : ∀ i : Bool, ∃ v : U, c v = i := by
        intro i
        cases i
        · obtain ⟨v,hv⟩ := h0
          exact ⟨v,(mem_filter.mp hv).2⟩
        · obtain ⟨v,hv⟩ := h1
          exact ⟨v,(mem_filter.mp hv).2⟩
      exact bipartite_blocks G P hInv hTr hConn.preconnected b0 C c hCut'
        hSides hSizeB hCapB hBip

theorem chm_dense_mathlib (alpha : ℝ) (hAlpha : 0 < alpha) :
    ∃ N : ℕ, 3 ≤ N ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (G : SimpleGraph W) [DecidableRel G.Adj],
        N ≤ Fintype.card W → G.Connected → Transitive G →
        (∀ v, alpha*(Fintype.card W : ℝ) ≤ (G.degree v : ℝ)) →
        G.IsHamiltonian := by
  classical
  obtain ⟨k0,hk0⟩ := exists_nat_ge (1/alpha)
  let k := max 2 k0
  have hk : 2 ≤ k := le_max_left _ _
  have hkReal : (k0:ℝ) ≤ (k:ℝ) := by exact_mod_cast le_max_right 2 k0
  have hKA : (1:ℝ) ≤ (k:ℝ)*alpha := (div_le_iff₀ hAlpha).mp (hk0.trans hkReal)
  obtain ⟨N,hN,hTheorem⟩ := dense_integer.{u} k hk
  refine ⟨N,hN,?_⟩
  intro W _ _ G _ hn hConn hTr hDeg
  apply hTheorem G hn hConn hTr
  intro v
  have hh := hDeg v
  rw [← degree_eq G v] at hh
  have h1 := mul_le_mul_of_nonneg_right hKA (Nat.cast_nonneg (Fintype.card W) : (0:ℝ) ≤ _)
  have h2 := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k : (0:ℝ) ≤ _)
  exact_mod_cast (show (Fintype.card W : ℝ) ≤ (k:ℝ)*(vertexDegree G v:ℝ) by
    nlinarith only [h1,h2])

end DenseLovaszEngine

end

/-! Adapters from Mathlib's graph Hamiltonicity predicate to an explicit spanning cycle. -/

namespace DenseLovaszAdapter

open SimpleGraph

theorem exists_cycle {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hG : G.IsHamiltonian) :
    ∃ (v : V) (c : G.Walk v v), c.IsHamiltonianCycle := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨c, hc⟩ := hG.exists_isHamiltonianCycle v
  exact ⟨v, c, hc⟩

theorem degree_lower_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℝ} (h : r ≤ G.minDegree) (v : V) : r ≤ G.degree v :=
  h.trans (by exact_mod_cast G.minDegree_le_degree v)

end DenseLovaszAdapter

-- Credit: @apullin
theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1.H1 := by
  intro ε hε
  obtain ⟨N, hN, hamiltonian⟩ := DenseLovaszEngine.chm_dense_mathlib.{0} ε hε
  refine ⟨N, ?_⟩
  intro V _ _ G _ hcard hconn htrans hdeg
  have htr : DenseLovasz.GlobalIslands.Transitive G := by
    intro a b
    obtain ⟨e, he⟩ := htrans a b
    refine ⟨e.toEquiv, ?_, he⟩
    intro x y
    exact e.map_rel_iff
  exact DenseLovaszAdapter.exists_cycle (hN.trans hcard)
    (hamiltonian G hcard hconn htr (DenseLovaszAdapter.degree_lower_bound G hdeg))
