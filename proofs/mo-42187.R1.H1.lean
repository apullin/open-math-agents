import OMAReductions.R_mo_42187_R1

open SimpleGraph OMA.S_mo_42187
open scoped Function

namespace OMA.PrismFree

/-! ### Branch sets and their components -/

abbrev Conn {V : Type} (G : SimpleGraph V) (S : Set V) := (G.induce S).Connected

def Touch {V : Type} (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, G.Adj a b

lemma Touch.symm {V : Type} {G : SimpleGraph V} {S T : Set V} (h : Touch G S T) :
    Touch G T S := by
  obtain ⟨a, ha, b, hb, hadj⟩ := h
  exact ⟨b, hb, a, ha, hadj.symm⟩

lemma Touch.mono {V : Type} {G : SimpleGraph V} {S T S' T' : Set V} (h : Touch G S T)
    (hs : S ⊆ S') (ht : T ⊆ T') : Touch G S' T' := by
  obtain ⟨a, ha, b, hb, hadj⟩ := h
  exact ⟨a, hs ha, b, ht hb, hadj⟩

lemma touch_singleton {V : Type} {G : SimpleGraph V} {x y : V} :
    Touch G {x} {y} ↔ G.Adj x y := by simp [Touch]

lemma conn_singleton {V : Type} (G : SimpleGraph V) (v : V) : Conn G {v} :=
  Connected.of_subsingleton

lemma reach_in {V : Type} {G : SimpleGraph V} {S T : Set V} (hc : Conn G S)
    (hST : S ⊆ T) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ :=
  (hc ⟨u, hu⟩ ⟨v, hv⟩).map (G.induceHomOfLE hST).toHom

lemma touch_reach_in {V : Type} {G : SimpleGraph V} {S T U : Set V} (hs : Conn G S)
    (ht : Conn G T) (h : Touch G S T) (hsu : S ⊆ U) (htu : T ⊆ U)
    {u v : V} (hu : u ∈ S) (hv : v ∈ T) :
    (G.induce U).Reachable ⟨u, hsu hu⟩ ⟨v, htu hv⟩ := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact (reach_in hs hsu hu ha).trans
    ((show (G.induce U).Adj ⟨a, hsu ha⟩ ⟨b, htu hb⟩ from hab).reachable.trans
      (reach_in ht htu hb hv))

lemma conn_union {V : Type} {G : SimpleGraph V} {S T : Set V} (hs : Conn G S)
    (ht : Conn G T) (h : Touch G S T) : Conn G (S ∪ T) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact G.connected_induce_union hs.preconnected ht.preconnected ha hb hab

lemma conn_iUnion_of_touch {V ι : Type} {G : SimpleGraph V} (B : ι → Set V)
    (H : SimpleGraph ι) (hH : H.Connected)
    (hB : ∀ i, Conn G (B i)) (hE : ∀ i j, H.Adj i j → Touch G (B i) (B j)) :
    Conn G (⋃ i, B i) := by
  classical
  let U := ⋃ i, B i
  have sub (i : ι) : B i ⊆ U := Set.subset_iUnion B i
  let pt (i : ι) : U := ⟨(hB i).nonempty.some, sub i (hB i).nonempty.some.property⟩
  have step (i j : ι) (hij : H.Adj i j) :
      (G.induce U).Reachable (pt i) (pt j) :=
    touch_reach_in (hB i) (hB j) (hE i j hij) (sub i) (sub j)
      (hB i).nonempty.some.property (hB j).nonempty.some.property
  have main (i j : ι) : (G.induce U).Reachable (pt i) (pt j) := by
    have h := (reachable_iff_reflTransGen i j).mp (hH i j)
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (step _ _ h)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨pt hH.nonempty.some, ?_⟩
  intro ⟨v, hv⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  exact (main _ j).trans (reach_in (hB j) (sub j) (hB j).nonempty.some.property hj)

lemma minor_trans {U V W : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    {K : SimpleGraph W} (h : HasMinor G H) (h' : HasMinor H K) : HasMinor G K := by
  obtain ⟨A, hA, hAd, hAe⟩ := h
  obtain ⟨B, hB, hBd, hBe⟩ := h'
  let F (w : W) := ⋃ v : B w, A v
  have conn (w : W) : Conn G (F w) :=
    conn_iUnion_of_touch _ _ (hB w).2 (fun i => (hA i).2) (fun i j hij => hAe i j hij)
  refine ⟨F, fun w => ⟨Set.nonempty_coe_sort.mp (conn w).nonempty, conn w⟩, ?_, ?_⟩
  · intro w w' hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
    apply Set.disjoint_left.mp (hAd i j ?_) hi hj
    intro heq
    exact Set.disjoint_left.mp (hBd w w' hne) i.property (heq ▸ j.property)
  · intro w w' he
    obtain ⟨i, hi, j, hj, hij⟩ := hBe w w' he
    exact Touch.mono (hAe i j hij)
      (Set.subset_iUnion (fun v : B w => A v) ⟨i, hi⟩)
      (Set.subset_iUnion (fun v : B w' => A v) ⟨j, hj⟩)

lemma minor_of_embedding {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W ↪ V) (he : ∀ i j, H.Adj i j → G.Adj (f i) (f j)) : HasMinor G H := by
  refine ⟨fun w => {f w}, fun w => ⟨Set.singleton_nonempty _, conn_singleton _ _⟩, ?_, ?_⟩
  · intro i j hij
    simpa using fun heq => hij (f.injective heq)
  · intro i j hij
    exact touch_singleton.mpr (he i j hij)

lemma minor_of_bags {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (B : W → Set V)
    (hc : ∀ i, Conn G (B i)) (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (he : ∀ i j, H.Adj i j → Touch G (B i) (B j)) : HasMinor G H :=
  ⟨B, fun i => ⟨Set.nonempty_coe_sort.mp (hc i).nonempty, hc i⟩, fun _ _ h => hd h, he⟩

lemma reach_stays {V : Type} {G : SimpleGraph V} {u v : V} {S : Set V}
    (h : G.Reachable u v) (hu : u ∈ S)
    (hcl : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S) : v ∈ S := by
  have hw := (reachable_iff_reflTransGen u v).mp h
  clear h
  induction hw with
  | refl => exact hu
  | tail _ h ih => exact hcl _ ih _ h

/-- Enlarge a connected seed inside a prescribed set to its whole component there. -/
lemma extend_component {V : Type} {G : SimpleGraph V} {S U : Set V} (hc : Conn G S)
    (hSU : S ⊆ U) : ∃ C, Conn G C ∧ S ⊆ C ∧ C ⊆ U ∧
      ∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C := by
  obtain ⟨u, hu⟩ := hc.nonempty
  let c := (G.induce U).connectedComponentMk ⟨u, hSU hu⟩
  let C := Subtype.val '' c.supp
  have sub : C ⊆ U := by rintro _ ⟨v, _, rfl⟩; exact v.property
  refine ⟨C, ?_, ?_, sub, ?_⟩
  · exact c.connected_toSimpleGraph.map
      (show c.toSimpleGraph →g G.induce C from
        ⟨fun v => ⟨v.val, ⟨v.val, v.property, rfl⟩⟩, id⟩)
      (by rintro ⟨v, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩)
  · intro v hv
    exact ⟨⟨v, hSU hv⟩, ConnectedComponent.sound (reach_in hc hSU hv hu), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ y hy hxy
    exact ⟨⟨y, hy⟩, c.mem_supp_of_adj_mem_supp hx
      (show (G.induce U).Adj x ⟨y, hy⟩ from hxy), rfl⟩

lemma exists_exit {V : Type} {G : SimpleGraph V} {C U : Set V} (hc : Conn G C)
    (hU : Conn G U) (hCU : C ⊆ U) (hproper : ∃ y ∈ U, y ∉ C) :
    Touch G C (U \ C) := by
  classical
  by_contra h
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨y, hy, hy'⟩ := hproper
  exact hy' (reach_stays (S := {v : U | v.val ∈ C}) (hU ⟨x, hCU hx⟩ ⟨y, hy⟩) hx
    (by
      intro a ha b hab
      by_contra hb
      exact h ⟨a, ha, b, ⟨b.property, hb⟩, hab⟩))

lemma conn_delete {n : ℕ} {G : SimpleGraph (Fin n)} (hg : IsThreeConnected G)
    (S : Finset (Fin n)) (hs : S.card ≤ 2) : Conn G ((S : Set (Fin n))ᶜ) :=
  hg.2 S hs

/-! ### Routing three or four contacts through a branch set -/

/-- An arm from a centre to a terminal, omitting the centre. -/
structure Arm {V : Type} (G : SimpleGraph V) (r t : V) (A : Set V) : Prop where
  out : r ∉ A
  cases' : (t = r ∧ A = ∅) ∨ (t ∈ A ∧ Conn G A ∧ Touch G {r} A)

lemma Arm.mem {V : Type} {G : SimpleGraph V} {r t : V} {A : Set V}
    (h : Arm G r t A) : t ∈ insert r A := by
  rcases h.cases' with ⟨rfl, _⟩ | ⟨h, _, _⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ h

lemma arm_path {V : Type} {G : SimpleGraph V} {r t : V} {p : G.Walk r t} (hp : p.IsPath) :
    Arm G r t {v | v ∈ p.support.tail} := by
  cases p with
  | nil => exact ⟨by simp, .inl ⟨rfl, by ext v; simp⟩⟩
  | @cons _ a _ e p =>
    refine ⟨(List.nodup_cons.mp hp.support_nodup).1, Or.inr ?_⟩
    exact ⟨p.end_mem_support, p.connected_induce_support,
      r, rfl, a, p.start_mem_support, e⟩

lemma attach_to_set {V : Type} {G : SimpleGraph V} {S T : Set V} (hS : Conn G S)
    (hTS : T ⊆ S) (hT : T.Nonempty) {t : V} (ht : t ∈ S) :
    ∃ r ∈ T, ∃ A ⊆ S \ T, Arm G r t A := by
  by_cases htT : t ∈ T
  · exact ⟨t, htT, ∅, Set.empty_subset _, ⟨by simp, .inl ⟨rfl, rfl⟩⟩⟩
  obtain ⟨C, hC, htC, hCsub, hCl⟩ := extend_component (U := S \ T) (conn_singleton G t)
    (Set.singleton_subset_iff.mpr ⟨ht, htT⟩)
  obtain ⟨q, hq⟩ := hT
  have ex := exists_exit hC hS (fun _ h => (hCsub h).1)
    ⟨q, hTS hq, fun h => (hCsub h).2 hq⟩
  obtain ⟨x, hx, r, hr, he⟩ := ex
  have hrT : r ∈ T := by
    by_contra h
    exact hr.2 (hCl x hx r ⟨hr.1, h⟩ he)
  exact ⟨r, hrT, C, hCsub, ⟨fun h => (hCsub h).2 hrT,
    .inr ⟨htC rfl, hC, ⟨r, rfl, x, hx, he.symm⟩⟩⟩⟩

lemma exists_path_in {V : Type} {G : SimpleGraph V} {S : Set V} (hS : Conn G S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ v ∈ p.support, v ∈ S := by
  obtain ⟨p, hp⟩ := hS.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
  let f := (SimpleGraph.Embedding.induce S (G := G)).toHom
  refine ⟨p.map f, (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hp, ?_⟩
  intro v hv
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp (Walk.support_map f p ▸ hv)
  exact w.property

def Fan {V I : Type} (G : SimpleGraph V) (S : Set V) (t : I → V) : Prop :=
  ∃ r ∈ S, ∃ A : I → Set V, (∀ i, A i ⊆ S ∧ Arm G r (t i) (A i)) ∧
    Pairwise (fun i j => Disjoint (A i) (A j))

lemma fan3 {V : Type} {G : SimpleGraph V} {S : Set V} (hS : Conn G S)
    (t : Fin 3 → V) (ht : ∀ i, t i ∈ S) : Fan G S t := by
  classical
  obtain ⟨p, hp, hpS⟩ := exists_path_in hS (ht 0) (ht 1)
  obtain ⟨r, hr, C, hC, arC⟩ := attach_to_set (T := {v | v ∈ p.support}) hS
    (fun v hv => hpS v hv) ⟨t 0, p.start_mem_support⟩ (ht 2)
  let pl := p.takeUntil r hr
  let pr := p.dropUntil r hr
  let A : Set V := {v | v ∈ pl.reverse.support.tail}
  let B : Set V := {v | v ∈ pr.support.tail}
  have hAP : A ⊆ {v | v ∈ p.support} := by
    intro v hv
    apply p.support_takeUntil_subset_support hr
    have hh : v ∈ pl.reverse.support := List.mem_of_mem_tail hv
    simpa only [Walk.support_reverse, List.mem_reverse] using hh
  have hBP : B ⊆ {v | v ∈ p.support} := fun _ hv =>
    p.support_dropUntil_subset_support hr (List.mem_of_mem_tail hv)
  have hAB : Disjoint A B := by
    have hn := hp.support_nodup
    rw [← p.take_spec hr, Walk.support_append] at hn
    refine Set.disjoint_left.mpr fun v ha hb => hn.disjoint ?_ hb
    have hh : v ∈ pl.reverse.support := List.mem_of_mem_tail ha
    simpa only [Walk.support_reverse, List.mem_reverse] using hh
  have hAC : Disjoint A C := Set.disjoint_left.mpr fun _ a c => (hC c).2 (hAP a)
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun _ b c => (hC c).2 (hBP b)
  refine ⟨r, hpS r hr, ![A, B, C], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨fun v hv => hpS v (hAP hv), arm_path (hp.takeUntil hr).reverse⟩
    · exact ⟨fun v hv => hpS v (hBP hv), arm_path (hp.dropUntil hr)⟩
    · exact ⟨fun _ hv => (hC hv).1, arC⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hAB | exact hAB.symm | exact hAC |
        exact hAC.symm | exact hBC | exact hBC.symm

lemma conn_with_arms {V I : Type} {G : SimpleGraph V} {r : V}
    (A : I → Set V) (t : I → V) (ha : ∀ i, Arm G r (t i) (A i)) :
    Conn G (insert r (⋃ i, A i)) := by
  apply G.induce_connected_of_patches r (Set.mem_insert _ _)
  intro v hv
  rcases Set.mem_insert_iff.mp hv with he | hv
  · subst v
    exact ⟨{r}, Set.singleton_subset_iff.mpr (Set.mem_insert _ _), rfl, rfl, Reachable.rfl⟩
  obtain ⟨i, hv⟩ := Set.mem_iUnion.mp hv
  rcases (ha i).cases' with ⟨_, he⟩ | ⟨_, hc, he⟩
  · simpa [he] using hv
  · refine ⟨{r} ∪ A i, Set.union_subset
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (fun x hx => Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hx⟩)),
      Or.inl rfl, Or.inr hv, (conn_union (conn_singleton _ _) hc he) _ _⟩

def FanSplit {V : Type} (G : SimpleGraph V) (S : Set V) (t : Fin 4 → V) : Prop :=
  ∃ (i : Fin 3) (A B : Set V), A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ Conn G A ∧ Conn G B ∧
    Touch G A B ∧ t i.castSucc ∈ A ∧ t (Fin.last 3) ∈ A ∧
      ∀ j : Fin 3, j ≠ i → t j.castSucc ∈ B

lemma fan4 {V : Type} {G : SimpleGraph V} {S : Set V} (hS : Conn G S)
    (t : Fin 4 → V) (ht : ∀ i, t i ∈ S) : Fan G S t ∨ FanSplit G S t := by
  obtain ⟨r, hr, A, hA, hAd⟩ := fan3 hS (t ∘ Fin.castSucc) (fun i => ht i.castSucc)
  let U := insert r (⋃ i, A i)
  have hUS : U ⊆ S := by
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact hr
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact (hA i).1 hi
  obtain ⟨q, hq, C, hC, armC⟩ :=
    attach_to_set hS hUS ⟨r, Set.mem_insert _ _⟩ (ht (Fin.last 3))
  have hCA (i : Fin 3) : Disjoint C (A i) :=
    Set.disjoint_left.mpr fun _ hc ha => (hC hc).2 (Set.mem_insert_of_mem _
      (Set.mem_iUnion.mpr ⟨i, ha⟩))
  rcases Set.mem_insert_iff.mp hq with he | hq
  · subst q
    left
    refine ⟨r, hr, Fin.snoc A C, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; exact ⟨fun _ hc => (hC hc).1, armC⟩
      · rw [Fin.snoc_castSucc]; exact hA j
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun j _ => ?_) j
        simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hCA j
      · refine Fin.lastCases (fun _ => ?_) (fun j h => ?_) j
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hCA i).symm
        · simpa only [Fin.snoc_castSucc] using hAd (fun hij : i = j => h (congrArg Fin.castSucc hij))
  · right
    obtain ⟨i, hqi⟩ := Set.mem_iUnion.mp hq
    let B := insert r (⋃ j : {j : Fin 3 // j ≠ i}, A j)
    have hi : (t ∘ Fin.castSucc) i ∈ A i ∧ Conn G (A i) ∧ Touch G {r} (A i) := by
      rcases (hA i).2.cases' with ⟨_, he⟩ | h
      · simpa [he] using hqi
      · exact h
    have hAB : Disjoint (A i ∪ C) B := by
      apply Set.disjoint_left.mpr
      intro v hv hv'
      rcases Set.mem_insert_iff.mp hv' with rfl | hv'
      · exact hv.elim (hA i).2.out (fun h => (hC h).2 (Set.mem_insert _ _))
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv'
        exact hv.elim (fun h => Set.disjoint_left.mp (hAd (Ne.symm j.property)) h hj)
          (fun h => Set.disjoint_left.mp (hCA j) h hj)
    refine ⟨i, A i ∪ C, B, Set.union_subset (hA i).1 (fun _ h => (hC h).1),
      ?_, hAB, ?_, conn_with_arms _ _ (fun j => (hA j).2), ?_, Or.inl hi.1, ?_, ?_⟩
    · intro v hv
      apply hUS
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact Set.mem_insert _ _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j.val, hj⟩)
    · rcases armC.cases' with ⟨_, he⟩ | ⟨_, hc, he⟩
      · simpa [he] using hi.2.1
      · exact conn_union hi.2.1 hc (he.mono (Set.singleton_subset_iff.mpr hqi) (fun _ h => h))
    · exact hi.2.2.symm.mono Set.subset_union_left
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    · rcases armC.cases' with ⟨h, _⟩ | ⟨h, _, _⟩
      · exact Or.inl (h ▸ hqi)
      · exact Or.inr h
    · intro j hj
      rcases Set.mem_insert_iff.mp (hA j).2.mem with he | he
      · exact Set.mem_insert_iff.mpr (Or.inl he)
      · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, he⟩)

abbrev Arc {r : ℕ} (H : SimpleGraph (Fin r)) :=
  {p : Fin r × Fin r // p.1 < p.2 ∧ H.Adj p.1 p.2}

def Arc.left {r : ℕ} {H : SimpleGraph (Fin r)} (e : Arc H) := e.val.1
def Arc.right {r : ℕ} {H : SimpleGraph (Fin r)} (e : Arc H) := e.val.2

structure Contacts {V : Type} {r : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin r)) where
  bag : Fin r → Set V
  conn : ∀ i, Conn G (bag i)
  disj : Pairwise fun i j => Disjoint (bag i) (bag j)
  t : ∀ i, H.neighborSet i → V
  mem : ∀ i j, t i j ∈ bag i
  adj : ∀ i j (h : H.Adj i j), G.Adj (t i ⟨j, h⟩) (t j ⟨i, h.symm⟩)

lemma contacts_of_bags {V : Type} {r : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin r)}
    (B : Fin r → Set V) (hB : ∀ i, Conn G (B i))
    (hD : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hE : ∀ i j, H.Adj i j → Touch G (B i) (B j)) :
    ∃ C : Contacts G H, C.bag = B := by
  classical
  have ex (e : Arc H) :
      ∃ x ∈ B e.left, ∃ y ∈ B e.right, G.Adj x y := hE _ _ e.property.2
  choose x hx y hy hxy using ex
  let t (i : Fin r) (j : H.neighborSet i) :=
    if h : i < j.val then x ⟨(i, j.val), h, j.property⟩
    else y ⟨(j.val, i), lt_of_le_of_ne (le_of_not_gt h) j.property.ne.symm, j.property.symm⟩
  refine ⟨⟨B, hB, fun {_ _} h => hD _ _ h, t, ?_, ?_⟩, rfl⟩
  · intro i j
    unfold t
    split
    · rename_i h
      exact hx ⟨(i, j.val), h, j.property⟩
    · rename_i h
      exact hy ⟨(j.val, i), lt_of_le_of_ne (le_of_not_gt h) j.property.ne.symm, j.property.symm⟩
  · intro i j h
    rcases lt_or_gt_of_ne h.ne with h' | h'
    · simpa only [t, dif_pos h', dif_neg (not_lt_of_gt h')] using hxy ⟨(i, j), h', h⟩
    · simpa only [t, dif_neg (not_lt_of_gt h'), dif_pos h'] using
        (hxy ⟨(j, i), h', h.symm⟩).symm

lemma contacts_of_minor {V : Type} {r : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin r)}
    (hm : HasMinor G H) : Nonempty (Contacts G H) := by
  obtain ⟨B, hB, hD, hE⟩ := hm
  obtain ⟨C, _⟩ := contacts_of_bags (H := H) B (fun i => (hB i).2) hD hE
  exact ⟨C⟩

structure Layout {V : Type} {r : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin r)) where
  f : Fin r ↪ V
  inner : Arc H → Set V
  disj : Pairwise fun e a => Disjoint (inner e) (inner a)
  out : ∀ e i, f i ∉ inner e
  link : ∀ e, (inner e = ∅ ∧ G.Adj (f e.left) (f e.right)) ∨
    (Conn G (inner e) ∧ Touch G {f e.left} (inner e) ∧ Touch G {f e.right} (inner e))

lemma layout_of_fans {V : Type} {r : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin r)}
    (C : Contacts G H) (h : ∀ i, Fan G (C.bag i) (C.t i)) :
    ∃ M : Layout G H, ∀ i, M.f i ∈ C.bag i := by
  classical
  choose f hf A hA hd using h
  let L (e : Arc H) : H.neighborSet e.right := ⟨e.left, e.property.2.symm⟩
  let R (e : Arc H) : H.neighborSet e.left := ⟨e.right, e.property.2⟩
  let S (e : Arc H) := A e.left (R e) ∪ A e.right (L e)
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (C.disj hne) (hf i) (hij.symm ▸ hf j)
  have d (i k : Fin r) (j : H.neighborSet i) (l : H.neighborSet k)
      (hh : i ≠ k ∨ j.val ≠ l.val) : Disjoint (A i j) (A k l) := by
    by_cases he : i = k
    · subst k
      exact hd i (fun h => hh.resolve_left (not_not_intro rfl) (congrArg Subtype.val h))
    · exact (C.disj he).mono (hA i j).1 (hA k l).1
  have out (i k : Fin r) (j : H.neighborSet k) : f i ∉ A k j := by
    by_cases he : i = k
    · subst k; exact (hA i j).2.out
    · exact fun h => Set.disjoint_left.mp (C.disj he) (hf i) ((hA k j).1 h)
  refine ⟨⟨⟨f, inj⟩, S, ?_, fun e i h => h.elim (out i _ _) (out i _ _), ?_⟩, hf⟩
  · intro a b hab
    have hsame : a.left ≠ b.left ∨ a.right ≠ b.right := by
      by_contra! h
      exact hab (Subtype.ext (Prod.ext h.1 h.2))
    have hcross : a.left ≠ b.right ∨ a.right ≠ b.left := by
      by_contra! h
      have ha : a.left < a.right := a.property.1
      have hb : b.left < b.right := b.property.1
      rw [← h.1, ← h.2] at hb
      exact (lt_asymm ha hb)
    exact (Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨d _ _ _ _ hsame, d _ _ _ _ hcross⟩,
        Set.disjoint_union_right.mpr ⟨d _ _ _ _ hcross.symm, d _ _ _ _ hsame.symm⟩⟩)
  · intro e
    have E : G.Adj (C.t e.left (R e)) (C.t e.right (L e)) := C.adj _ _ e.property.2
    rcases (hA e.left (R e)).2.cases' with ⟨el, sl⟩ | ⟨tl, cl, al⟩ <;>
      rcases (hA e.right (L e)).2.cases' with ⟨er, sr⟩ | ⟨tr, cr, ar⟩
    · exact .inl ⟨by simp [S, sl, sr], by
        change G.Adj (f e.left) (f e.right)
        simpa only [el, er] using E⟩
    · exact .inr ⟨by simpa only [S, sl, Set.empty_union] using cr,
        ⟨f e.left, rfl, _, Or.inr tr, el ▸ E⟩,
        ar.mono (fun _ h => h) Set.subset_union_right⟩
    · exact .inr ⟨by simpa only [S, sr, Set.union_empty] using cl,
        al.mono (fun _ h => h) Set.subset_union_left,
        ⟨f e.right, rfl, _, Or.inl tl, er ▸ E.symm⟩⟩
    · exact .inr ⟨conn_union cl cr ⟨_, tl, _, tr, E⟩,
        al.mono (fun _ h => h) Set.subset_union_left,
        ar.mono (fun _ h => h) Set.subset_union_right⟩

def Layout.enlarge {V : Type} {r : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin r)}
    (M : Layout G H) (e : Arc H) (B : Set V) (hc : Conn G B) (hle : M.inner e ⊆ B)
    (hn : (M.inner e).Nonempty) (ho : ∀ i, M.f i ∉ B)
    (hd : ∀ a, a ≠ e → Disjoint B (M.inner a)) : Layout G H := by
  classical
  refine ⟨M.f, Function.update M.inner e B, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = e
    · subst a
      simpa [Function.update, hab.symm] using hd b hab.symm
    by_cases hb : b = e
    · subst b
      simpa [Function.update, ha] using (hd a ha).symm
    simpa [Function.update, ha, hb] using M.disj hab
  · intro a i
    by_cases h : a = e
    · subst a; simpa using ho i
    · simpa [Function.update, h] using M.out a i
  · intro a
    by_cases h : a = e
    · subst a
      rcases M.link e with ⟨he, _⟩ | ⟨_, h₁, h₂⟩
      · exact (by simpa [he] using hn : False).elim
      · simpa only [Function.update_self] using Or.inr
          ⟨hc, h₁.mono (fun _ h => h) hle, h₂.mono (fun _ h => h) hle⟩
    · simpa [Function.update, h] using M.link a

def subRel {r d : ℕ} (H : SimpleGraph (Fin r)) (p : Fin d → Fin r × Fin r) :
    (Fin r ⊕ Fin d) → (Fin r ⊕ Fin d) → Prop
  | .inl i, .inl j => H.Adj i j ∧ ∀ a, p a ≠ (i, j) ∧ p a ≠ (j, i)
  | .inl i, .inr a => i = (p a).1 ∨ i = (p a).2
  | .inr _, _ => False

instance subRelDec {r d : ℕ} (H : SimpleGraph (Fin r)) [DecidableRel H.Adj]
    (p : Fin d → Fin r × Fin r) : DecidableRel (subRel H p) := by
  intro a b
  cases a <;> cases b <;> unfold subRel <;> infer_instance

lemma layout_to_minor {V : Type} {r d : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin r)}
    (M : Layout G H) (p : Fin d ↪ Arc H) (hne : ∀ a, (M.inner (p a)).Nonempty)
    (Q : (Fin r ⊕ Fin d) → (Fin r ⊕ Fin d) → Prop)
    (hQ : ∀ a b, Q a b → Touch G (a.elim (fun i => {M.f i}) (fun j => M.inner (p j)))
                                  (b.elim (fun i => {M.f i}) (fun j => M.inner (p j)))) :
    HasMinor G (fromRel (subRel H (fun a => (p a).val)) ⊔ fromRel Q) := by
  classical
  let I (i : Fin r) := {a : Arc H // a.left = i ∧ a ∉ Set.range p}
  let C (i : Fin r) := insert (M.f i) (⋃ a : I i, M.inner a.val)
  let B : Fin r ⊕ Fin d → Set V := Sum.elim C (fun a => M.inner (p a))
  have pr (a : Fin d) := (M.link (p a)).resolve_left (fun h => by simpa [h.1] using hne a)
  have Cmem (i : Fin r) : M.f i ∈ C i := Set.mem_insert _ _
  have Cin (a : Arc H) (hn : a ∉ Set.range p) : M.inner a ⊆ C a.left :=
    fun _ h => Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨a, rfl, hn⟩, h⟩)
  have hc (i : Fin r) : Conn G (C i) := by
    apply G.induce_connected_of_patches (M.f i) (Cmem i)
    intro v hv
    rcases Set.mem_insert_iff.mp hv with he | hv
    · subst v
      exact ⟨{M.f i}, Set.singleton_subset_iff.mpr (Cmem i), rfl, rfl, Reachable.rfl⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hv
    rcases M.link a with ⟨he, _⟩ | ⟨hc, ht, _⟩
    · have : v ∈ (∅ : Set V) := he ▸ ha
      exact this.elim
    · have ht' : Touch G {M.f i} (M.inner a) := by
        have heq : a.val.left = i := a.property.1
        rwa [heq] at ht
      exact ⟨{M.f i} ∪ M.inner a,
        Set.union_subset (Set.singleton_subset_iff.mpr (Cmem i))
          (fun _ h => Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨a, h⟩)),
        Or.inl rfl, Or.inr ha, (conn_union (conn_singleton _ _) hc ht') _ _⟩
  have hd (i j : Fin r) (h : i ≠ j) : Disjoint (C i) (C j) := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    rcases Set.mem_insert_iff.mp hv with hi | hi <;> rcases Set.mem_insert_iff.mp hw with hj | hj
    · exact h (M.f.injective (hi.symm.trans hj))
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hj
      exact M.out _ _ (hi ▸ ha)
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hi
      exact M.out _ _ (hj ▸ ha)
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hi
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hj
      exact Set.disjoint_left.mp (M.disj (fun e : a.val = b.val =>
        h (a.property.1.symm.trans (e ▸ b.property.1)))) ha hb
  have hp (i : Fin r) (a : Fin d) : Disjoint (C i) (M.inner (p a)) := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    rcases Set.mem_insert_iff.mp hv with he | he
    · exact M.out _ _ (he ▸ hw)
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp he
    exact Set.disjoint_left.mp (M.disj (fun ee : b.val = p a => b.property.2 ⟨a, ee.symm⟩)) hb hw
  have hB (a : Fin r ⊕ Fin d) :
      (a.elim (fun i => {M.f i}) (fun j => M.inner (p j)) : Set V) ⊆ B a := by
    cases a with
    | inl i => exact Set.singleton_subset_iff.mpr (Cmem i)
    | inr i => exact fun _ h => h
  refine minor_of_bags B (Sum.rec hc (fun a => (pr a).1)) ?_ ?_
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact hd i j (fun h => hab (congrArg Sum.inl h))
      | inr j => exact hp i j
    | inr i =>
      cases b with
      | inl j => exact (hp j i).symm
      | inr j => exact M.disj (fun h => hab (congrArg Sum.inr (p.injective h)))
  · have orig (i j : Fin r) (h : H.Adj i j)
        (hij : ∀ a, (p a).val ≠ (i, j) ∧ (p a).val ≠ (j, i)) :
        Touch G (C i) (C j) := by
      have forward (u v : Fin r) (huv : u < v) (ha : H.Adj u v)
          (havoid : ∀ a, (p a).val ≠ (u, v)) : Touch G (C u) (C v) := by
        let e : Arc H := ⟨(u, v), huv, ha⟩
        have he : e ∉ Set.range p := by
          rintro ⟨a, heq⟩
          exact havoid a (congrArg Subtype.val heq)
        rcases M.link e with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact (touch_singleton.mpr h).mono (Set.singleton_subset_iff.mpr (Cmem u))
            (Set.singleton_subset_iff.mpr (Cmem v))
        · exact h.symm.mono (Cin e he) (Set.singleton_subset_iff.mpr (Cmem v))
      rcases lt_or_gt_of_ne h.ne with hl | hl
      · exact forward i j hl h (fun a => (hij a).1)
      · exact (forward j i hl h.symm (fun a => (hij a).2)).symm
    have sub (a b : Fin r ⊕ Fin d) (h : subRel H (fun a => (p a).val) a b) :
        Touch G (B a) (B b) := by
      cases a with
      | inr i => exact h.elim
      | inl i =>
        cases b with
        | inl j => exact orig i j h.1 h.2
        | inr j =>
          have hh : Touch G {M.f i} (M.inner (p j)) := by
            rcases h with h | h
            · exact h.symm ▸ (pr j).2.1
            · exact h.symm ▸ (pr j).2.2
          exact hh.mono (Set.singleton_subset_iff.mpr (Cmem i)) (fun _ h => h)
    intro a b hab
    rcases (show (fromRel _).Adj a b ∨ (fromRel _).Adj a b from hab) with h | h
    · rcases ((fromRel_adj ..).mp h).2 with hh | hh
      · exact sub a b hh
      · exact (sub b a hh).symm
    · rcases ((fromRel_adj ..).mp h).2 with hh | hh
      · exact (hQ a b hh).mono (hB a) (hB b)
      · exact ((hQ b a hh).mono (hB b) (hB a)).symm

/-! ### Finite prism minor certificates -/

abbrev Prism := SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))

instance : DecidableRel Prism.Adj := by
  intro p q
  change Decidable ((⊤ : SimpleGraph (Fin 3)).Adj p.1 q.1 ∧ p.2 = q.2 ∨
    (⊤ : SimpleGraph (Fin 2)).Adj p.2 q.2 ∧ p.1 = q.1)
  infer_instance

def Prism6 : SimpleGraph (Fin 6) :=
  fromRel fun i j => i < j ∧ (i.val / 3 = j.val / 3 ∨ j.val = i.val + 3)

instance : DecidableRel Prism6.Adj := inferInstanceAs (DecidableRel (fromRel _).Adj)

instance : DecidableRel K33.Adj := by
  unfold K33
  infer_instance

def prismNumber (p : Fin 3 × Fin 2) : Fin 6 :=
  ⟨p.1.val + 3 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩

lemma prismNumber_inj : Function.Injective prismNumber := by
  have h : ∀ p q, prismNumber p = prismNumber q → p = q := by decide
  exact fun _ _ => h _ _

lemma prism6_minor : HasMinor Prism6 Prism := by
  apply minor_of_embedding ⟨prismNumber, prismNumber_inj⟩
  have h : ∀ p q, Prism.Adj p q → Prism6.Adj (prismNumber p) (prismNumber q) := by decide
  exact h

-- A 3-bit colour per vertex; 6 and 7 are unused. Each colour class has a centre.
def certificateColour {V : Type} (number : V → ℕ) (code : ℕ) (x : V) : ℕ :=
  (code >>> (3 * number x)) &&& 7

abbrev Certificate {V : Type} (H : SimpleGraph V) (number : V → ℕ) (code : ℕ) :=
  (∀ i : Fin 6, ∃ a, certificateColour number code a = i.val ∧
    ∀ b, certificateColour number code b = i.val → b = a ∨ H.Adj a b) ∧
  (∀ i j : Fin 6, Prism6.Adj i j →
    ∃ a, certificateColour number code a = i.val ∧
      ∃ b, certificateColour number code b = j.val ∧ H.Adj a b)

instance certificateDec {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (number : V → ℕ) (code : ℕ) :
    Decidable (Certificate H number code) := by
  unfold Certificate
  infer_instance

lemma certificate_sound {V : Type} {H : SimpleGraph V} {number : V → ℕ} {code : ℕ}
    (h : Certificate H number code) : HasMinor H Prism := by
  refine minor_trans (minor_of_bags (fun i : Fin 6 => {x | certificateColour number code x = i.val})
    ?_ ?_ ?_ : HasMinor H Prism6) prism6_minor
  · intro i
    obtain ⟨a, ha, hs⟩ := h.1 i
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨a, ha⟩, ?_⟩
    intro ⟨b, hb⟩
    rcases hs b hb with h' | hadj
    · subst b; exact Reachable.rfl
    · exact (show (H.induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hadj).reachable
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ ha hb => hij (Fin.ext (ha.symm.trans hb))
  · exact h.2

def numberSum {r d : ℕ} (x : Fin r ⊕ Fin d) : ℕ :=
  x.elim Fin.val (fun i => r + i.val)

def augCoreQ {r : ℕ} (j : Fin r) (a b : Fin r ⊕ Fin 1) : Prop :=
  a = .inr 0 ∧ b = .inl j

instance augCoreQDec {r : ℕ} (j : Fin r) : DecidableRel (augCoreQ j) := by
  unfold augCoreQ
  infer_instance

def augEdgeQ {r : ℕ} (a b : Fin r ⊕ Fin 2) : Prop := a = .inr 0 ∧ b = .inr 1

instance augEdgeQDec {r : ℕ} : DecidableRel (augEdgeQ (r := r)) := by
  unfold augEdgeQ
  infer_instance

abbrev augCore {r : ℕ} (H : SimpleGraph (Fin r)) (x y j : Fin r) :=
  fromRel (subRel H (fun _ : Fin 1 => (x,y))) ⊔ fromRel (augCoreQ j)

abbrev augEdge {r : ℕ} (H : SimpleGraph (Fin r)) (x y u v : Fin r) :=
  fromRel (subRel H (![ (x,y), (u,v) ] : Fin 2 → _)) ⊔ fromRel augEdgeQ

instance augCoreDec {r : ℕ} (H : SimpleGraph (Fin r)) [DecidableRel H.Adj] (x y j : Fin r) :
    DecidableRel (augCore H x y j).Adj := by
  intro a b
  change Decidable ((fromRel (subRel H (fun _ : Fin 1 => (x,y)))).Adj a b ∨
    (fromRel (augCoreQ j)).Adj a b)
  infer_instance

instance augEdgeDec {r : ℕ} (H : SimpleGraph (Fin r)) [DecidableRel H.Adj] (x y u v : Fin r) :
    DecidableRel (augEdge H x y u v).Adj := by
  intro a b
  change Decidable ((fromRel (subRel H (![ (x,y), (u,v) ] : Fin 2 → _))).Adj a b ∨
    (fromRel augEdgeQ).Adj a b)
  infer_instance

def extensionRel {r : ℕ} (H : SimpleGraph (Fin r)) (P : Fin r → Prop) :
    (Fin r ⊕ Fin 1) → (Fin r ⊕ Fin 1) → Prop
  | .inl i, .inl j => H.Adj i j
  | .inl i, .inr _ => P i
  | .inr _, _ => False

instance extensionRelDec {r : ℕ} (H : SimpleGraph (Fin r)) (P : Fin r → Prop)
    [DecidableRel H.Adj] [DecidablePred P] : DecidableRel (extensionRel H P) := by
  intro a b
  cases a <;> cases b <;> unfold extensionRel <;> infer_instance

def K34 : SimpleGraph (Fin 7) := fromRel fun a b => a.val < 3 ∧ 3 ≤ b.val
instance : DecidableRel K34.Adj := inferInstanceAs (DecidableRel (fromRel _).Adj)

def splitK5Rel (v : Fin 5) (i : Fin 3) : (Fin 5 ⊕ Fin 1) → (Fin 5 ⊕ Fin 1) → Prop
  | .inl a, .inl b =>
    a ≠ b ∧ (a = v → b ≠ v.succAbove i.castSucc ∧ b ≠ v.succAbove (Fin.last 3)) ∧
    (b = v → a ≠ v.succAbove i.castSucc ∧ a ≠ v.succAbove (Fin.last 3))
  | .inl a, .inr _ => a = v ∨ a = v.succAbove i.castSucc ∨ a = v.succAbove (Fin.last 3)
  | .inr _, _ => False

instance splitK5Dec (v : Fin 5) (i : Fin 3) : DecidableRel (splitK5Rel v i) := by
  intro a b
  cases a <;> cases b <;> unfold splitK5Rel <;> infer_instance

-- These arrays give the six branch classes for each legal attachment.
-- Every entry used below is checked against its small graph by Lean.
def bipArms : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 854120, 854344, 0, 629544, 572200, 0, 868456, 868680, 643880, 0, 579352, 0, 925800,
  926024, 701208, 694040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 643880, 0, 1115976, 0, 868456, 925800, 629544, 0, 1126728, 854120,
  0, 1450072, 572200, 0, 1155400, 1378392, 1392728, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 639840, 1115752, 0, 0, 868680, 926024,
  629088, 1126504, 0, 854344, 0, 1450184, 571744, 1155176, 0, 1378504, 1392840, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]

def bipLinks : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  4479200, 4622560, 0, 0, 0, 9210504, 4622568, 11339872, 0, 0, 0, 9243240, 4557152, 11340040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 4475624, 0, 4636896, 0, 0, 0, 4636904, 9228424, 11354208, 0, 0, 0, 4571488,
  9261160, 11354376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 4590312, 4608232, 0, 0, 0, 0, 4608232, 11411552, 9343112,
  0, 0, 0, 4600152, 11411720, 11407496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 7375496, 4608224, 4636896, 0, 0, 0, 0, 11411552, 11354208,
  0, 0, 0, 4571488, 9261160, 9347176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4590304, 7393416, 7741536, 0, 0,
  0, 7741536, 0, 11604056, 0, 0, 0, 7426376, 11579528, 9805912, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7669856,
  7684192, 7508104, 0, 0, 0, 7684192, 9769048, 0, 0, 0, 0, 7512392, 9777240, 11636872, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7408232,
  4575528, 4632856, 0, 0, 0, 4575528, 9261384, 9347400, 0, 0, 0, 0, 9245000, 11342088, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 4557608, 7426152, 7741704, 0, 0, 0, 7426152, 9744520, 11612248, 0, 0, 0, 7409992,
  0, 11604168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 7670024, 7684360, 7737480, 0, 0, 0, 7512168, 11640920, 9801864,
  0, 0, 0, 7672072, 9769160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma bip_aug_core (x y j : Fin 6) (ho : x < y) (h : K33.Adj x y)
    (hjx : j ≠ x) (hjy : j ≠ y) : HasMinor (augCore K33 x y j) Prism := by
  have hc : ∀ x y j : Fin 6, x < y → K33.Adj x y → j ≠ x → j ≠ y →
      Certificate (augCore K33 x y j) numberSum
        (bipArms[(x.val * 6 + y.val) * 6 + j.val]?.getD 0) := by decide +kernel
  exact certificate_sound (hc x y j ho h hjx hjy)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma bip_aug_edge (x y u v : Fin 6) (ho : x < y) (hp : u < v)
    (h : K33.Adj x y) (h' : K33.Adj u v) (hne : (x,y) ≠ (u,v)) :
    HasMinor (augEdge K33 x y u v) Prism := by
  have hc : ∀ x y u v : Fin 6, x < y → u < v → K33.Adj x y → K33.Adj u v →
      (x,y) ≠ (u,v) → Certificate (augEdge K33 x y u v) numberSum
        (bipLinks[((x.val * 6 + y.val) * 6 + u.val) * 6 + v.val]?.getD 0) := by decide +kernel
  exact certificate_sound (hc x y u v ho hp h h' hne)

def cliqueArms : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 83560, 109152, 119904, 0, 83784, 0, 109320, 120072, 0,
  84680, 109320, 0, 120968, 0, 88264, 120072, 120968, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 83784, 0, 0, 142024, 152776, 84680, 0, 142024, 0, 153224, 88264, 0, 152776,
  153224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 84568, 141912, 0, 0, 181896, 88152, 152664, 0, 181896, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86808,
  181336, 181448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def cliqueLinks : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 569696, 571936, 579104, 0, 0,
  1155176, 1155624, 1417760, 0, 0, 0, 571936, 579104, 0, 0, 0, 0, 577760, 0, 0, 0,
  0, 0, 0, 569640, 0, 572160, 579328, 0, 0, 1155400, 572160, 579328, 0, 0, 0, 1155904,
  1417984, 0, 0, 0, 0, 577816, 0, 0, 0, 0, 0, 0, 571432, 571712, 0, 579776,
  0, 0, 571712, 1157640, 579776, 0, 0, 0, 1157696, 579608, 0, 0, 0, 0, 1419328, 0,
  0, 0, 0, 0, 0, 575016, 575296, 576192, 0, 0, 0, 575296, 576192, 1168392, 0, 0,
  0, 576024, 1168448, 0, 0, 0, 0, 1426496, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  925800, 926024, 572160, 579328, 0, 0, 0, 572160, 579328, 0, 0, 0, 1155904, 1417984, 0, 0,
  0, 0, 1451608, 0, 0, 0, 0, 0, 0, 926248, 571712, 928264, 579776, 0, 0, 571712,
  0, 579776, 0, 0, 0, 1157696, 1450712, 0, 0, 0, 0, 1419328, 0, 0, 0, 0,
  0, 0, 959008, 575296, 576192, 939016, 0, 0, 575296, 576192, 0, 0, 0, 0, 1221336, 1168448,
  0, 0, 0, 0, 1426496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 571432, 926528, 928320, 579608, 0, 0, 926528, 928320, 1450712, 0,
  0, 0, 0, 1450688, 0, 0, 0, 0, 1451584, 0, 0, 0, 0, 0, 0, 575016,
  959232, 576024, 939072, 0, 0, 959232, 1221336, 939072, 0, 0, 0, 1221312, 0, 0, 0, 0,
  0, 1455168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 573672, 573784, 960576, 967744,
  0, 0, 1222232, 960576, 967744, 0, 0, 0, 1222208, 1225792, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma clique_aug_core (x y j : Fin 5) (ho : x < y) (h : (⊤ : SimpleGraph (Fin 5)).Adj x y)
    (hjx : j ≠ x) (hjy : j ≠ y) : HasMinor (augCore (⊤ : SimpleGraph (Fin 5)) x y j) Prism := by
  have hc : ∀ x y j : Fin 5, x < y → (⊤ : SimpleGraph (Fin 5)).Adj x y → j ≠ x → j ≠ y →
      Certificate (augCore (⊤ : SimpleGraph (Fin 5)) x y j) numberSum
        (cliqueArms[(x.val * 5 + y.val) * 5 + j.val]?.getD 0) := by decide +kernel
  exact certificate_sound (hc x y j ho h hjx hjy)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma clique_aug_edge (x y u v : Fin 5) (ho : x < y) (hp : u < v)
    (h : (⊤ : SimpleGraph (Fin 5)).Adj x y) (h' : (⊤ : SimpleGraph (Fin 5)).Adj u v) (hne : (x,y) ≠ (u,v)) :
    HasMinor (augEdge (⊤ : SimpleGraph (Fin 5)) x y u v) Prism := by
  have hc : ∀ x y u v : Fin 5, x < y → u < v → (⊤ : SimpleGraph (Fin 5)).Adj x y → (⊤ : SimpleGraph (Fin 5)).Adj u v →
      (x,y) ≠ (u,v) → Certificate (augEdge (⊤ : SimpleGraph (Fin 5)) x y u v) numberSum
        (cliqueLinks[((x.val * 5 + y.val) * 5 + u.val) * 5 + v.val]?.getD 0) := by decide +kernel
  exact certificate_sound (hc x y u v ho hp h h' hne)

def splitK5Cert : Array Nat := #[
  119904, 120072, 120968, 71912, 152776, 153224, 72024, 152664, 181896, 72472, 181336, 181448, 86808, 174168, 174280]

lemma splitK5_minor (v : Fin 5) (i : Fin 3) :
    HasMinor (fromRel (splitK5Rel v i)) Prism := by
  have h : ∀ v : Fin 5, ∀ i : Fin 3, Certificate (fromRel (splitK5Rel v i)) numberSum
      (splitK5Cert[v.val * 3 + i.val]?.getD 0) := by decide +kernel
  exact certificate_sound (h v i)

def extendK5Cert : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 83784, 0, 0, 0, 84680, 0, 109320, 142024, 0,
  0, 0, 0, 88264, 0, 120072, 152776, 0, 0, 120968, 153224, 0, 181896, 0, 0, 0]

lemma extendK5_minor (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasMinor (fromRel (extensionRel (⊤ : SimpleGraph (Fin 5))
      (fun i => i = a ∨ i = b ∨ i = c))) Prism := by
  have h : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      Certificate (fromRel (extensionRel (⊤ : SimpleGraph (Fin 5))
        (fun i => i = a ∨ i = b ∨ i = c))) numberSum
          (extendK5Cert[(1 <<< a.val) + (1 <<< b.val) + (1 <<< c.val)]?.getD 0) := by decide +kernel
  exact certificate_sound (h a b c hab hac hbc)

def mixedContactCodes : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 854120, 0, 854344, 1115976, 0,
  0, 0, 0, 868456, 0, 868680, 1126728, 0, 0, 629544, 868456, 0, 868680, 0, 0, 0,
  0, 0, 0, 925800, 0, 926024, 1155400, 0, 0, 572200, 925800, 0, 926024, 0, 0, 0,
  0, 694040, 1450072, 0, 1450184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma mixed_contacts_minor (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hl : a.val < 3 ∨ b.val < 3 ∨ c.val < 3)
    (hr : 3 ≤ a.val ∨ 3 ≤ b.val ∨ 3 ≤ c.val) :
    HasMinor (fromRel (extensionRel K33 (fun i => i = a ∨ i = b ∨ i = c))) Prism := by
  have valid : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      (a.val < 3 ∨ b.val < 3 ∨ c.val < 3) → (3 ≤ a.val ∨ 3 ≤ b.val ∨ 3 ≤ c.val) →
      Certificate (fromRel (extensionRel K33 (fun i => i = a ∨ i = b ∨ i = c))) numberSum
        (mixedContactCodes[(1 <<< a.val) + (1 <<< b.val) + (1 <<< c.val)]?.getD 0) := by decide +kernel
  exact certificate_sound (valid a b c hab hac hbc hl hr)

def oppositeContactCodes : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 6967400, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 7426152, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 5550360, 0, 0, 0, 0, 0, 0, 0,
  11612248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma opposite_contacts_minor (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 3 ≤ a.val) (hb : 3 ≤ b.val) (hc : 3 ≤ c.val) :
    HasMinor (fromRel (extensionRel K34 (fun i => i = a ∨ i = b ∨ i = c))) Prism := by
  have valid : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      3 ≤ a.val → 3 ≤ b.val → 3 ≤ c.val →
      Certificate (fromRel (extensionRel K34 (fun i => i = a ∨ i = b ∨ i = c))) numberSum
        (oppositeContactCodes[(1 <<< a.val) + (1 <<< b.val) + (1 <<< c.val)]?.getD 0) := by decide +kernel
  exact certificate_sound (valid a b c hab hac hbc ha hb hc)

/-! ### Extracting the Kuratowski subgraphs and growing a spanning biclique -/

lemma pair_card_le {V : Type} [DecidableEq V] (x y : V) : ({x,y} : Finset V).card ≤ 2 := by
  by_cases h : x = y <;> simp [h]

lemma layout_embedded {n r : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin r)}
    (hG : IsThreeConnected G) (hNP : ¬ HasMinor G Prism) (hr : 3 ≤ r)
    (hc : ∀ x y j, x < y → H.Adj x y → j ≠ x → j ≠ y →
      HasMinor (augCore H x y j) Prism)
    (he : ∀ x y u v, x < y → u < v → H.Adj x y → H.Adj u v → (x,y) ≠ (u,v) →
      HasMinor (augEdge H x y u v) Prism)
    (M : Layout G H) : ∀ x y, H.Adj x y → G.Adj (M.f x) (M.f y) := by
  classical
  have noInner (e : Arc H) : ¬ (M.inner e).Nonempty := by
    intro hn
    have hconn := (M.link e).resolve_left (fun h => by simp [h.1] at hn)
    let U : Set (Fin n) := {v | v ∉ Set.range M.f ∧ ∀ a, a ≠ e → v ∉ M.inner a}
    have sub : M.inner e ⊆ U := by
      intro v hv
      refine ⟨?_, fun a ha hh => Set.disjoint_left.mp (M.disj ha.symm) hv hh⟩
      rintro ⟨i, rfl⟩
      exact M.out _ _ hv
    obtain ⟨C, hC, hEC, hCU, closed⟩ := extend_component hconn.1 sub
    let D : Finset (Fin n) := {M.f e.left, M.f e.right}
    have cD : C ⊆ (D : Set (Fin n))ᶜ := by
      intro v hv
      simp only [Set.mem_compl_iff, Finset.mem_coe, D, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact (hCU hv).1 ⟨_, h.symm⟩
    have hj : ({e.left, e.right} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact (pair_card_le ..).trans_lt (by omega)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hj
    have hjD : M.f j ∈ (D : Set (Fin n))ᶜ := by
      simpa [D, M.f.injective.eq_iff] using hj
    obtain ⟨u, hu, v, hv, huv⟩ := exists_exit hC (conn_delete hG D (pair_card_le ..)) cD
      ⟨M.f j, hjD, fun h => (hCU h).1 ⟨j, rfl⟩⟩
    have hvU : v ∉ U := fun h => hv.2 (closed u hu v h huv)
    let M' := M.enlarge e C hC hEC hn (fun i hi => (hCU hi).1 ⟨i, rfl⟩)
      (fun a ha => Set.disjoint_left.mpr fun _ h h' => (hCU h).2 a ha h')
    have upd : M'.inner e = C := by simp [M', Layout.enlarge]
    have keep {a : Arc H} (ha : a ≠ e) : M'.inner a = M.inner a := by
      simp [M', Layout.enlarge, Function.update, ha]
    by_cases hvr : v ∈ Set.range M.f
    · obtain ⟨j, rfl⟩ := hvr
      have hs : j ≠ e.left ∧ j ≠ e.right := by
        simpa [D, M.f.injective.eq_iff] using hv.1
      let p : Fin 1 ↪ Arc H := ⟨fun _ => e, fun _ _ _ => Subsingleton.elim ..⟩
      have hne (a : Fin 1) : (M'.inner (p a)).Nonempty := by
        change (M'.inner e).Nonempty
        rw [upd]
        exact ⟨u, hu⟩
      have hM : HasMinor G (augCore H e.left e.right j) := by
        refine layout_to_minor M' p hne (augCoreQ j) ?_
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩
        change Touch G (M'.inner e) {M.f j}
        exact ⟨u, upd.symm ▸ hu, M.f j, rfl, huv⟩
      exact hNP (minor_trans hM (hc _ _ _ e.property.1 e.property.2 hs.1 hs.2))
    · have hx : ∃ a : Arc H, a ≠ e ∧ v ∈ M.inner a := by
        by_contra! h
        exact hvU ⟨hvr, h⟩
      obtain ⟨a, ha, hva⟩ := hx
      let p : Fin 2 ↪ Arc H := ⟨fun j =>
        ⟨(![e.val, a.val] : Fin 2 → _) j, by
          fin_cases j
          · exact e.property
          · exact a.property⟩, by
            intro i j heq
            fin_cases i <;> fin_cases j
            · rfl
            · exact (ha (heq.symm : a = e)).elim
            · exact (ha (heq : a = e)).elim
            · rfl⟩
      have hne (i : Fin 2) : (M'.inner (p i)).Nonempty := by
        fin_cases i
        · change (M'.inner e).Nonempty
          rw [upd]; exact ⟨u, hu⟩
        · change (M'.inner a).Nonempty
          rw [keep ha]; exact ⟨v, hva⟩
      have hM : HasMinor G (augEdge H e.left e.right a.left a.right) := by
        refine layout_to_minor M' p hne augEdgeQ ?_
        intro i j hij
        rcases hij with ⟨rfl, rfl⟩
        change Touch G (M'.inner e) (M'.inner a)
        exact ⟨u, upd.symm ▸ hu, v, (keep ha).symm ▸ hva, huv⟩
      exact hNP (minor_trans hM (he _ _ _ _ e.property.1 a.property.1
        e.property.2 a.property.2 (fun h => ha (Subtype.ext h.symm))))
  have direct (x y : Fin r) (hlt : x < y) (hxy : H.Adj x y) : G.Adj (M.f x) (M.f y) := by
    let e : Arc H := ⟨(x,y), hlt, hxy⟩
    rcases M.link e with ⟨_, h⟩ | ⟨h, _, _⟩
    · exact h
    · exact (noInner e (Set.nonempty_coe_sort.mp h.nonempty)).elim
  intro x y hxy
  rcases lt_or_gt_of_ne hxy.ne with h | h
  · exact direct x y h hxy
  · exact (direct y x h hxy.symm).symm

lemma fan_reindex {V I J : Type} {G : SimpleGraph V} {S : Set V} {t : J → V}
    (e : I ≃ J) (h : Fan G S (t ∘ e)) : Fan G S t := by
  obtain ⟨r, hr, A, hA, hD⟩ := h
  refine ⟨r, hr, A ∘ e.symm, ?_, fun {_ _} h => hD (fun hh => h (e.symm.injective hh))⟩
  intro i
  simpa using hA (e.symm i)

lemma k33_neighbour_card (i : Fin 6) : Fintype.card (K33.neighborSet i) = 3 := by
  have h : ∀ i : Fin 6, (Finset.univ.filter fun j => K33.Adj i j).card = 3 := by decide
  simpa [Fintype.card_subtype] using h i

lemma k33_tighten {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsThreeConnected G)
    (hNP : ¬ HasMinor G Prism) (C : Contacts G K33) :
    ∃ f : Fin 6 ↪ Fin n, (∀ i, f i ∈ C.bag i) ∧
      ∀ x y, K33.Adj x y → G.Adj (f x) (f y) := by
  classical
  have fans (i : Fin 6) : Fan G (C.bag i) (C.t i) := by
    let e : Fin 3 ≃ K33.neighborSet i :=
      Fintype.equivOfCardEq ((Fintype.card_fin _).trans (k33_neighbour_card i).symm)
    exact fan_reindex e (fan3 (C.conn i) _ fun j => C.mem i (e j))
  obtain ⟨M,hM⟩ := layout_of_fans C fans
  exact ⟨M.f, hM, layout_embedded hG hNP (by decide) bip_aug_core bip_aug_edge M⟩

lemma k33_embedded {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsThreeConnected G)
    (hNP : ¬ HasMinor G Prism) (h : HasMinor G K33) :
    ∃ f : Fin 6 ↪ Fin n, ∀ x y, K33.Adj x y → G.Adj (f x) (f y) := by
  obtain ⟨C⟩ := contacts_of_minor h
  obtain ⟨f, _, hf⟩ := k33_tighten hG hNP C
  exact ⟨f,hf⟩

def cliqueNeighbours (v : Fin 5) : Fin 4 ≃ (⊤ : SimpleGraph (Fin 5)).neighborSet v :=
  (finSuccAboveEquiv v).trans (Equiv.subtypeEquivRight (fun _ => ne_comm))

lemma cliqueNeighbours_val (v : Fin 5) (j : Fin 4) : (cliqueNeighbours v j).val = v.succAbove j :=
  rfl

lemma k5_split_glue {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : Contacts G (⊤ : SimpleGraph (Fin 5))) (v : Fin 5)
    (h : FanSplit G (C.bag v) (C.t v ∘ cliqueNeighbours v)) : HasMinor G Prism := by
  classical
  obtain ⟨i, A, B, hA, hB, hab, ac, bc, htouch, ta, tl, tb⟩ := h
  let E (j : Fin 5) : Set (Fin n) := if j = v then B else C.bag j
  let F : Fin 5 ⊕ Fin 1 → Set (Fin n) := Sum.elim E (fun _ => A)
  have hE (j : Fin 5) : E j ⊆ C.bag j := by
    by_cases h : j = v <;> simp [E, h, hB]
  have fon {x y : Fin 5} (h : x ≠ y) :
      G.Adj (C.t x ⟨y,h⟩) (C.t y ⟨x,h.symm⟩) := C.adj x y h
  have rest (j : (⊤ : SimpleGraph (Fin 5)).neighborSet v)
      (h1 : j.val ≠ v.succAbove i.castSucc) (h2 : j.val ≠ v.succAbove (Fin.last 3)) :
      C.t v j ∈ B := by
    let k := (cliqueNeighbours v).symm j
    have hk : cliqueNeighbours v k = j := (cliqueNeighbours v).apply_symm_apply j
    rw [← hk]
    have hspec : k ≠ i.castSucc ∧ k ≠ Fin.last 3 := by
      constructor
      · intro h
        exact h1 (by simp only [← hk, h, cliqueNeighbours_val])
      · intro h
        exact h2 (by simp only [← hk, h, cliqueNeighbours_val])
    obtain ⟨k', hk'⟩ := Fin.exists_castSucc_eq.mpr hspec.2
    exact hk' ▸ tb k' (fun h => hspec.1 (hk'.symm.trans (congrArg Fin.castSucc h)))
  have se : ∀ a b, splitK5Rel v i a b → Touch G (F a) (F b) := by
    intro a b h
    cases a with
    | inr a => exact h.elim
    | inl x =>
      cases b with
      | inl y =>
        obtain ⟨hxy, hx, hy⟩ := h
        have hhx : C.t x ⟨y,hxy⟩ ∈ E x := by
          by_cases he : x = v
          · subst x
            simpa [E] using rest ⟨y,hxy⟩ (hx rfl).1 (hx rfl).2
          · simpa [E, he] using C.mem x ⟨y,hxy⟩
        have hhy : C.t y ⟨x,hxy.symm⟩ ∈ E y := by
          by_cases he : y = v
          · subst y
            simpa [E] using rest ⟨x,hxy.symm⟩ (hy rfl).1 (hy rfl).2
          · simpa [E, he] using C.mem y ⟨x,hxy.symm⟩
        exact ⟨_, hhx, _, hhy, fon hxy⟩
      | inr j =>
        have lastPair (k : Fin 4) (hh : C.t v (cliqueNeighbours v k) ∈ A) :
            Touch G (E (v.succAbove k)) A := by
          have hne : v.succAbove k ≠ v := v.succAbove_ne k
          refine ⟨C.t _ ⟨v, hne⟩, ?_, C.t v (cliqueNeighbours v k), hh, fon hne⟩
          simpa [E, hne] using (C.mem (v.succAbove k) ⟨v,hne⟩)
        rcases h with h | h | h
        · subst x
          simpa [F, E] using htouch.symm
        · exact h.symm ▸ lastPair i.castSucc ta
        · exact h.symm ▸ lastPair (Fin.last 3) tl
  have hM : HasMinor G (fromRel (splitK5Rel v i)) := by
    refine minor_of_bags F ?_ ?_ (fun a b h => (fromRel_adj .. |>.mp h).2.elim
      (se a b) (fun h' => (se b a h').symm))
    · intro a
      cases a with
      | inr a => exact ac
      | inl x =>
        change Conn G (E x)
        by_cases h : x = v
        · simpa [E,h] using bc
        · simpa [E,h] using C.conn x
    · have sep (x : Fin 5) : Disjoint (E x) A := by
        by_cases h : x = v
        · simpa [E,h] using hab.symm
        · exact (C.disj h).mono (hE x) hA
      intro a b h
      cases a with
      | inl x =>
        cases b with
        | inl y => exact (C.disj (fun e => h (congrArg Sum.inl e))).mono (hE x) (hE y)
        | inr j => exact sep x
      | inr j =>
        cases b with
        | inl x => exact (sep x).symm
        | inr k => exact (h (congrArg Sum.inr (Subsingleton.elim j k))).elim
  exact minor_trans hM (splitK5_minor v i)

lemma k5_embedded {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsThreeConnected G)
    (hNP : ¬ HasMinor G Prism) (h : HasMinor G (⊤ : SimpleGraph (Fin 5))) :
    ∃ f : Fin 5 ↪ Fin n, ∀ x y, x ≠ y → G.Adj (f x) (f y) := by
  obtain ⟨C⟩ := contacts_of_minor h
  have fans (i : Fin 5) : Fan G (C.bag i) (C.t i) := by
    rcases fan4 (C.conn i) (C.t i ∘ cliqueNeighbours i) (fun j => C.mem i _) with ha | hb
    · exact fan_reindex (cliqueNeighbours i) ha
    · exact (hNP (k5_split_glue C i hb)).elim
  obtain ⟨M,_⟩ := layout_of_fans C fans
  exact ⟨M.f, layout_embedded hG hNP (by decide) clique_aug_core clique_aug_edge M⟩

/-- A component outside a proper vertex set of size at least three has
three distinct neighbors in that set in a 3-connected graph. -/
lemma external_contacts {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsThreeConnected G)
    (S : Finset (Fin n)) (hs : 3 ≤ S.card) (hS : S ≠ Finset.univ) :
    ∃ (C : Set (Fin n)) (T : Finset (Fin n)), Conn G C ∧
      C ⊆ (S : Set (Fin n))ᶜ ∧ T ⊆ S ∧ T.card = 3 ∧
      ∀ a ∈ T, Touch G {a} C := by
  classical
  have hex : ∃ v : Fin n, v ∉ S := by
    by_contra! h
    exact hS (Finset.eq_univ_of_forall h)
  obtain ⟨v, hv⟩ := hex
  obtain ⟨C, hc, _, hC, hclosed⟩ := extend_component (conn_singleton G v)
    (show {v} ⊆ (S : Set (Fin n))ᶜ by simpa using hv)
  let N := S.filter (fun a => Touch G {a} C)
  have hn : N ⊆ S := Finset.filter_subset ..
  have hd : 3 ≤ N.card := by
    by_contra! h
    obtain ⟨a, ha, haN⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show N.card < S.card by omega)
    have hCN : C ⊆ (N : Set (Fin n))ᶜ := fun _ h => fun hn' => hC h (hn hn')
    obtain ⟨x,hx,y,hy,hxy⟩ := exists_exit hc (conn_delete hG N (by omega)) hCN
      ⟨a, haN, fun hh => hC hh ha⟩
    have hyS : y ∈ S := by
      by_contra hh
      exact hy.2 (hclosed x hx y hh hxy)
    exact hy.1 (Finset.mem_filter.mpr ⟨hyS, y, rfl, x, hx, hxy.symm⟩)
  obtain ⟨T,hTN,hT⟩ := Finset.exists_subset_card_eq hd
  exact ⟨C,T,hc,hC,hTN.trans hn,hT,
    fun a ha => (Finset.mem_filter.mp (hTN ha)).2⟩

lemma extension_of_contacts {n r : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin r)}
    (f : Fin r ↪ Fin n) (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y))
    {C : Set (Fin n)} (hC : Conn G C) (hout : ∀ x, f x ∉ C)
    (P : Fin r → Prop) (ht : ∀ x, P x → Touch G {f x} C) :
    HasMinor G (fromRel (extensionRel H P)) := by
  let B : Fin r ⊕ Fin 1 → Set (Fin n) := Sum.elim (fun x => {f x}) (fun _ => C)
  refine minor_of_bags B ?_ ?_ ?_
  · rintro (x | x)
    · exact conn_singleton _ _
    · exact hC
  · have mixed (x : Fin r) : Disjoint ({f x} : Set (Fin n)) C := by simpa using hout x
    intro a b h
    rcases a with x | x <;> rcases b with y | y
    · exact Set.disjoint_singleton.mpr (fun he => h (congrArg Sum.inl (f.injective he)))
    · exact mixed x
    · exact (mixed y).symm
    · exact (h (congrArg Sum.inr (Subsingleton.elim x y))).elim
  · have forward (a b : Fin r ⊕ Fin 1) (h : extensionRel H P a b) :
        Touch G (B a) (B b) := by
      rcases a with x | x
      · rcases b with y | y
        · exact touch_singleton.mpr (hf x y h)
        · exact ht x h
      · exact h.elim
    intro a b hab
    exact ((fromRel_adj ..).mp hab).2.elim (forward a b) (fun h => (forward b a h).symm)

lemma clique_spans {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsThreeConnected G)
    (hp : ¬ HasMinor G Prism) (f : Fin 5 ↪ Fin n)
    (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : Function.Surjective f := by
  classical
  let S := Finset.univ.map f
  have hS (x : Fin n) : x ∈ S ↔ ∃ i, f i = x := by simp [S]
  unfold Function.Surjective
  by_contra! hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨C,T,hC,hout,hTS,hT,hcontact⟩ := external_contacts hG S
    (by simp [S]) (fun h => by
      obtain ⟨i, hi⟩ := (hS x).mp (h.symm ▸ Finset.mem_univ x)
      exact hx i hi)
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hT
  obtain ⟨i, rfl⟩ := (hS a).mp (hTS (by simp))
  obtain ⟨j, rfl⟩ := (hS b).mp (hTS (by simp))
  obtain ⟨k, rfl⟩ := (hS c).mp (hTS (by simp))
  have hm := extension_of_contacts (H := (⊤ : SimpleGraph (Fin 5))) f hf hC
    (fun x h => hout h ((hS _).mpr ⟨x,rfl⟩)) (fun l => l = i ∨ l = j ∨ l = k)
    (fun x h => hcontact (f x) (by rcases h with rfl | rfl | rfl <;> simp))
  exact hp (minor_trans hm (extendK5_minor i j k
    (fun h => hab (congrArg f h)) (fun h => hac (congrArg f h)) (fun h => hbc (congrArg f h))))

/-- Relabel both sides of a biclique by consecutive blocks of indices. -/
def flatBip (k : ℕ) : SimpleGraph (Fin (3+k)) :=
  fromRel fun a b => a.val < 3 ∧ 3 ≤ b.val

lemma flatBip_adj {k : ℕ} {i j : Fin (3+k)} :
    (flatBip k).Adj i j ↔ i.val < 3 ∧ 3 ≤ j.val ∨ j.val < 3 ∧ 3 ≤ i.val := by
  rw [flatBip, fromRel_adj]
  exact ⟨And.right, fun h => ⟨fun hij => by subst j; omega, h⟩⟩

structure Biclique {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : Prop where
  left_card : A.card = 3
  right_card : 3 ≤ B.card
  adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

structure PackedBip {n : ℕ} (k : ℕ) (A B : Finset (Fin n)) where
  f : Fin (3+k) ↪ Fin n
  in_left : ∀ i, f i ∈ A ↔ i.val < 3
  in_right : ∀ i, f i ∈ B ↔ 3 ≤ i.val
  covers : ∀ x ∈ A ∪ B, ∃ i, f i = x

lemma PackedBip.in_union {n k : ℕ} {A B : Finset (Fin n)} (P : PackedBip k A B)
    (i : Fin (3+k)) : P.f i ∈ A ∪ B :=
  Finset.mem_union.mpr ((lt_or_ge i.val 3).imp ((P.in_left i).mpr) ((P.in_right i).mpr))

lemma PackedBip.adj {n k : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (P : PackedBip k A B) (h : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (i j : Fin (3+k)) (hij : (flatBip k).Adj i j) : G.Adj (P.f i) (P.f j) := by
  rcases flatBip_adj.mp hij with he | he
  · exact h _ ((P.in_left i).2 he.1) _ ((P.in_right j).2 he.2)
  · exact (h _ ((P.in_left j).2 he.1) _ ((P.in_right i).2 he.2)).symm

noncomputable def packBip {n k : ℕ} (A B : Finset (Fin n)) (ha : A.card = 3)
    (hb : B.card = k) (hd : Disjoint A B) : PackedBip k A B := by
  let a : Fin 3 ≃ ↥A := Fintype.equivOfCardEq (by simpa using ha.symm)
  let b : Fin k ≃ ↥B := Fintype.equivOfCardEq (by simpa using hb.symm)
  let g : Fin 3 ⊕ Fin k → Fin n := Sum.elim (fun i => (a i).val) (fun i => (b i).val)
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (a.injective (Subtype.ext he))
    · change (a i).val = (b j).val at he
      exact (Finset.disjoint_left.mp hd (a i).property (he.symm ▸ (b j).property)).elim
    · change (b i).val = (a j).val at he
      exact (Finset.disjoint_left.mp hd (a j).property (he ▸ (b i).property)).elim
    · exact congrArg Sum.inr (b.injective (Subtype.ext he))
  let f : Fin (3+k) ↪ Fin n := ⟨g ∘ finSumFinEquiv.symm, hg.comp finSumFinEquiv.symm.injective⟩
  have fl (i : Fin 3) : f (Fin.castAdd k i) = (a i).val := by simp [f,g]
  have fr (i : Fin k) : f (Fin.natAdd 3 i) = (b i).val := by simp [f,g]
  refine ⟨f, ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [fl]
      exact iff_of_true (a i).property i.isLt
    · rw [fr]
      exact iff_of_false (fun h => Finset.disjoint_left.mp hd h (b i).property)
        (by simp [Fin.val_natAdd])
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [fl]
      exact iff_of_false (fun h => Finset.disjoint_left.mp hd (a i).property h)
        (fun h => (not_le_of_gt i.isLt) h)
    · rw [fr]
      exact iff_of_true (b i).property (by simp [Fin.val_natAdd])
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i,hi⟩ := a.surjective ⟨x,h⟩
      exact ⟨Fin.castAdd k i, (fl i).trans (congrArg Subtype.val hi)⟩
    · obtain ⟨i,hi⟩ := b.surjective ⟨x,h⟩
      exact ⟨Fin.natAdd 3 i, (fr i).trans (congrArg Subtype.val hi)⟩

lemma Biclique.disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (h : Biclique G A B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun x hA hB => (h.adj x hA x hB).ne rfl

lemma biclique_of_k33 {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : Fin 6 ↪ Fin n) (hf : ∀ x y, K33.Adj x y → G.Adj (f x) (f y)) :
    ∃ A B, Biclique G A B := by
  let A := Finset.univ.map ((Fin.castAddEmb 3 : Fin 3 ↪ Fin 6).trans f)
  let B := Finset.univ.map ((Fin.natAddEmb 3 : Fin 3 ↪ Fin 6).trans f)
  refine ⟨A,B,by simp [A],by simp [B],?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  exact hf _ _ (flatBip_adj.mpr (Or.inl ⟨i.isLt, show 3 ≤ 3 + j.val by omega⟩))

lemma lift_triple {n r : ℕ} (f : Fin r ↪ Fin n) {T : Finset (Fin n)}
    (hT : T.card = 3) (h : ∀ x ∈ T, ∃ i, f i = x) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T = {f i, f j, f k} := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hT
  obtain ⟨i, rfl⟩ := h a (by simp)
  obtain ⟨j, rfl⟩ := h b (by simp)
  obtain ⟨k, rfl⟩ := h c (by simp)
  exact ⟨i,j,k,fun he => hab (congrArg f he),fun he => hac (congrArg f he),
    fun he => hbc (congrArg f he),rfl⟩

/-- If a connected outside set touches all three vertices on the small side,
the K3,3 tightening lemma makes all three contacts at one vertex of the set. -/
lemma common_neighbor {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (hG : IsThreeConnected G) (hp : ¬ HasMinor G Prism) (h : Biclique G A B)
    {C : Set (Fin n)} (hc : Conn G C) (hC : C ⊆ (↑(A ∪ B) : Set (Fin n))ᶜ)
    (ht : ∀ a ∈ A, Touch G {a} C) :
    ∃ v ∈ C, ∀ a ∈ A, G.Adj a v := by
  classical
  obtain ⟨B₀, hB₀, hcard⟩ := Finset.exists_subset_card_eq h.right_card
  let P := packBip A B₀ h.left_card hcard (h.disjoint.mono_right hB₀)
  have hout (i : Fin 6) : P.f i ∉ C := by
    intro hi
    apply hC hi
    exact Finset.mem_union.mpr ((Finset.mem_union.mp (P.in_union i)).imp id (fun h => hB₀ h))
  let D (i : Fin 6) : Set (Fin n) := if i = 5 then C else {P.f i}
  have conn (i : Fin 6) : Conn G (D i) := by
    by_cases he : i = 5
    · simpa [D,he] using hc
    · simpa [D,he] using conn_singleton G (P.f i)
  have disj (i j : Fin 6) (he : i ≠ j) : Disjoint (D i) (D j) := by
    by_cases hi : i = 5 <;> by_cases hj : j = 5
    · exact (he (hi.trans hj.symm)).elim
    · simpa [D,hi,hj, disjoint_comm] using hout j
    · simpa [D,hi,hj] using hout i
    · simpa [D,hi,hj] using fun hd => he (P.f.injective hd)
  have via5 (i : Fin 6) (hi : K33.Adj i 5) : Touch G (D i) C := by
    have hl := (show ∀ j : Fin 6, K33.Adj j 5 → j.val < 3 by decide) i hi
    simpa [D, hi.ne] using ht _ ((P.in_left i).mpr hl)
  have adj (i j : Fin 6) (hij : K33.Adj i j) : Touch G (D i) (D j) := by
    by_cases hi : i = 5
    · subst i
      simpa [D] using (via5 j hij.symm).symm
    by_cases hj : j = 5
    · subst j
      simpa [D] using via5 i hij
    have hh := P.adj (fun a ha b hb => h.adj a ha b (hB₀ hb)) i j hij
    simpa [D,hi,hj] using touch_singleton.mpr hh
  obtain ⟨M, hM⟩ := contacts_of_bags D conn disj adj
  obtain ⟨f, hmem, hf⟩ := k33_tighten hG hp M
  refine ⟨f 5, by simpa [hM,D] using hmem 5, ?_⟩
  intro a ha
  obtain ⟨i, hi⟩ := P.covers a (Finset.mem_union.mpr (Or.inl ha))
  have hl := (P.in_left i).mp (hi.symm ▸ ha)
  have hi5 : i ≠ 5 := by rintro rfl; exact (by decide : ¬ (5 : Fin 6).val < 3) hl
  have heq : f i = P.f i := by simpa [hM,D,hi5] using hmem i
  rw [← hi, ← heq]
  exact hf i 5 (flatBip_adj.mpr (Or.inl ⟨hl,by decide⟩))

lemma packed_extension {n k : ℕ} {G : SimpleGraph (Fin n)}
    {A B B' T : Finset (Fin n)} (P : PackedBip k A B') (h : Biclique G A B)
    (hb : B' ⊆ B) {C : Set (Fin n)} (hc : Conn G C)
    (hout : C ⊆ (↑(A ∪ B) : Set (Fin n))ᶜ)
    (ht : ∀ a ∈ T, Touch G {a} C) {i j l : Fin (3+k)}
    (he : T = {P.f i, P.f j, P.f l}) :
    HasMinor G (fromRel (extensionRel (flatBip k) (fun x => x = i ∨ x = j ∨ x = l))) := by
  apply extension_of_contacts P.f (P.adj (fun a ha b hb' => h.adj a ha b (hb hb'))) hc
  · intro x hx
    apply hout hx
    exact Finset.mem_union.mpr ((Finset.mem_union.mp (P.in_union x)).imp id (fun h => hb h))
  · intro x hx
    apply ht
    rw [he]
    rcases hx with rfl | rfl | rfl <;> simp

lemma no_mixed_contacts {n : ℕ} {G : SimpleGraph (Fin n)} (hp : ¬ HasMinor G Prism)
    {A B T : Finset (Fin n)} (h : Biclique G A B)
    {C : Set (Fin n)} (hc : Conn G C) (hout : C ⊆ (↑(A ∪ B) : Set (Fin n))ᶜ)
    (hs : T ⊆ A ∪ B) (hT : T.card = 3) (ht : ∀ a ∈ T, Touch G {a} C)
    (hla : ¬ T ⊆ A) (hlb : ¬ T ⊆ B) : False := by
  classical
  obtain ⟨B', h₀, hb, hB'⟩ := Finset.exists_subsuperset_card_eq
    (Finset.inter_subset_right : T ∩ B ⊆ B)
    ((Finset.card_le_card Finset.inter_subset_left).trans_eq hT) h.right_card
  let P := packBip A B' h.left_card hB' (h.disjoint.mono_right hb)
  have ht' : T ⊆ A ∪ B' := by
    intro x hx
    exact Finset.mem_union.mpr ((Finset.mem_union.mp (hs hx)).imp id (fun hx' =>
      h₀ (Finset.mem_inter.mpr ⟨hx,hx'⟩)))
  obtain ⟨i,j,l,hij,hil,hjl,he⟩ := lift_triple P.f hT (fun x hx => P.covers x (ht' hx))
  have hnb : ¬ T ⊆ B' := fun hh => hlb (hh.trans hb)
  simp only [he, Finset.insert_subset_iff, Finset.singleton_subset_iff, P.in_left] at hla
  simp only [he, Finset.insert_subset_iff, Finset.singleton_subset_iff, P.in_right] at hnb
  exact hp (minor_trans (packed_extension P h hb hc hout ht he)
    (mixed_contacts_minor i j l hij hil hjl (by omega) (by omega)))

lemma right_contacts_small {n : ℕ} {G : SimpleGraph (Fin n)} (hp : ¬ HasMinor G Prism)
    {A B T : Finset (Fin n)} (h : Biclique G A B)
    {C : Set (Fin n)} (hc : Conn G C) (hout : C ⊆ (↑(A ∪ B) : Set (Fin n))ᶜ)
    (hs : T ⊆ B) (hT : T.card = 3) (ht : ∀ a ∈ T, Touch G {a} C) : B.card = 3 := by
  classical
  by_contra hn
  have hlarge : 4 ≤ B.card := by have := h.right_card; omega
  obtain ⟨B', htB, hb, hB'⟩ := Finset.exists_subsuperset_card_eq hs (by omega) hlarge
  let P := packBip A B' h.left_card hB' (h.disjoint.mono_right hb)
  obtain ⟨i,j,l,hij,hil,hjl,he⟩ := lift_triple P.f hT
    (fun x hx => P.covers x (Finset.mem_union.mpr (Or.inr (htB hx))))
  have side : 3 ≤ i.val ∧ 3 ≤ j.val ∧ 3 ≤ l.val := by
    simpa only [he, Finset.insert_subset_iff, Finset.singleton_subset_iff, P.in_right] using htB
  exact hp (minor_trans (packed_extension P h hb hc hout ht he)
    (opposite_contacts_minor i j l hij hil hjl side.1 side.2.1 side.2.2))

lemma grow_on_left {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsThreeConnected G) (hp : ¬ HasMinor G Prism)
    {A B T : Finset (Fin n)} (h : Biclique G A B)
    {C : Set (Fin n)} (hc : Conn G C) (hout : C ⊆ (↑(A ∪ B) : Set (Fin n))ᶜ)
    (hs : T ⊆ A) (hT : T.card = 3) (ht : ∀ a ∈ T, Touch G {a} C) :
    ∃ B', Biclique G A B' ∧ (A ∪ B).card < (A ∪ B').card := by
  classical
  have hTA := Finset.eq_of_subset_of_card_le hs (by rw [hT,h.left_card])
  obtain ⟨v,hv,ha⟩ := common_neighbor hG hp h hc hout (hTA ▸ ht)
  have hv' : v ∉ A ∪ B := hout hv
  refine ⟨insert v B, ⟨h.left_card, h.right_card.trans (Finset.card_le_card (Finset.subset_insert ..)), ?_⟩, ?_⟩
  · intro a hA b hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact ha a hA
    · exact h.adj a hA b hB
  · have heq : A ∪ insert v B = insert v (A ∪ B) := by ext x; simp
    simp [heq, hv']

lemma grow_biclique {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsThreeConnected G)
    (hp : ¬ HasMinor G Prism) {A B : Finset (Fin n)} (h : Biclique G A B)
    (hn : A ∪ B ≠ Finset.univ) :
    ∃ A' B', Biclique G A' B' ∧ (A ∪ B).card < (A' ∪ B').card := by
  classical
  have hsize : 3 ≤ (A ∪ B).card :=
    h.left_card.ge.trans (Finset.card_le_card Finset.subset_union_left)
  obtain ⟨C,T,hc,hout,hs,hT,ht⟩ := external_contacts hG (A ∪ B) hsize hn
  by_cases hla : T ⊆ A
  · obtain ⟨B',hB',hgt⟩ := grow_on_left hG hp h hc hout hla hT ht
    exact ⟨A,B',hB',hgt⟩
  by_cases hlb : T ⊆ B
  · have hB := right_contacts_small hp h hc hout hlb hT ht
    have hBA : Biclique G B A := ⟨hB,h.left_card.ge,fun _ hb _ ha => (h.adj _ ha _ hb).symm⟩
    have hout' : C ⊆ (↑(B ∪ A) : Set (Fin n))ᶜ := by rwa [Finset.union_comm]
    obtain ⟨A',hA',hgt⟩ := grow_on_left hG hp hBA hc hout' hlb hT ht
    exact ⟨B,A',hA',by simpa only [Finset.union_comm B A] using hgt⟩
  exact (no_mixed_contacts hp h hc hout hs hT ht hla hlb).elim

lemma spanning_biclique {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsThreeConnected G)
    (hp : ¬ HasMinor G Prism) (h : HasMinor G K33) :
    ∃ A B : Finset (Fin n), Biclique G A B ∧ A ∪ B = Finset.univ := by
  classical
  obtain ⟨f,hf⟩ := k33_embedded hG hp h
  obtain ⟨A,B,hAB⟩ := biclique_of_k33 f hf
  let P (m : ℕ) := ∃ A B : Finset (Fin n), Biclique G A B ∧ n - (A ∪ B).card = m
  have hP : ∃ m, P m := ⟨_,A,B,hAB,rfl⟩
  obtain ⟨U,W,hUW,hh⟩ := Nat.find_spec hP
  refine ⟨U,W,hUW,?_⟩
  by_contra hn
  obtain ⟨U',W',hUW',hgt⟩ := grow_biclique hG hp hUW hn
  have hmin := Nat.find_min' hP (show P (n - (U' ∪ W').card) from ⟨U',W',hUW',rfl⟩)
  have hle : (U' ∪ W').card ≤ n := by simpa using Finset.card_le_univ (U' ∪ W')
  omega

/-! ### Counting spanning trees with rooted parent maps -/

abbrev Trees {V : Type} (G : SimpleGraph V) := {T : SimpleGraph V // T ≤ G ∧ T.IsTree}
noncomputable def treeCount {V : Type} (G : SimpleGraph V) := Nat.card (Trees G)

lemma treeCount_mono {V : Type} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    treeCount G ≤ treeCount H := by
  letI : Finite (SimpleGraph V) := Finite.of_injective edgeSet edgeSet_injective
  exact Set.ncard_le_ncard (fun T hT => ⟨hT.1.trans h, hT.2⟩)

lemma treeCount_congr {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    treeCount G = treeCount H := by
  let E := e.toEquiv
  let f : SimpleGraph V ≃o SimpleGraph W :=
    { toFun := SimpleGraph.comap E.symm
      invFun := SimpleGraph.comap E
      left_inv := fun T => by
        ext a b
        change T.Adj (E.symm (E a)) (E.symm (E b)) ↔ T.Adj a b
        simp
      right_inv := fun T => by
        ext a b
        change T.Adj (E (E.symm a)) (E (E.symm b)) ↔ T.Adj a b
        simp
      map_rel_iff' := by
        intro T S
        refine ⟨fun h a b hab => ?_, fun h a b hab => h hab⟩
        have h' : S.Adj (E.symm (E a)) (E.symm (E b)) :=
          @h (E a) (E b) (by simpa using hab)
        simpa using h' }
  have hFH : f G = H := by
    ext a b
    exact e.symm.map_adj_iff
  have hT (T : SimpleGraph V) : (f T).IsTree ↔ T.IsTree :=
    (SimpleGraph.Iso.comap E.symm T).isTree_iff
  exact Nat.card_congr (f.toEquiv.subtypeEquiv fun T => by
    change (T ≤ G ∧ T.IsTree) ↔ (f T ≤ H ∧ (f T).IsTree)
    rw [hT, ← hFH, f.le_iff_le])

def parentsGraph {V : Type} (f : V → V) : SimpleGraph V :=
  fromRel (fun a b => f a = b)

abbrev Rooted {V : Type} (r : V) (f : V → V) : Prop :=
  f r = r ∧ ∀ x, ∃ k : ℕ, (f^[k]) x = r

lemma rooted_at {V : Type} {r : V} {f : V → V} (h : Rooted r f) (k : ℕ) :
    (f^[k]) r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h.1]

lemma rooted_no_return {V : Type} {r : V} {f : V → V} (hf : Rooted r f)
    {x : V} (hx : x ≠ r) : f (f x) ≠ x := by
  intro hh
  have h (k : ℕ) : (f^[k]) x = x ∨ (f^[k]) x = f x := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> simp [h, hh]
  obtain ⟨k, hk⟩ := hf.2 x
  rcases h k with h | h
  · exact hx (h.symm.trans hk)
  · exact hx (hh.symm.trans (by rw [← h, hk, hf.1]))

lemma parents_adj {V : Type} {f : V → V} {x y : V} :
    (parentsGraph f).Adj x y ↔ (f x = y ∨ f y = x) ∧ x ≠ y := by
  rw [parentsGraph, fromRel_adj]
  tauto

lemma parents_connected {V : Type} {r : V} {f : V → V} (hf : Rooted r f) :
    (parentsGraph f).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨r, fun x => Reachable.symm ?_⟩
  obtain ⟨k, hk⟩ := hf.2 x
  induction k generalizing x with
  | zero =>
    change x = r at hk
    subst x
    exact Reachable.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have h := ih (f x) hk
    by_cases he : x = f x
    · simpa only [← he] using h
    · exact (parents_adj.mpr ⟨Or.inl rfl, he⟩).reachable.trans h

lemma parents_isTree {V : Type} [Fintype V] {r : V} {f : V → V} (hf : Rooted r f) :
    (parentsGraph f).IsTree := by
  classical
  let G := parentsGraph f
  have hc : G.Connected := parents_connected hf
  have hle : G.edgeFinset ⊆ (Finset.univ.erase r).image (fun x => s(x, f x)) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hxy : G.Adj x y := by simpa using he
      obtain ⟨h, hne⟩ := parents_adj.mp hxy
      rcases h with h | h
      · exact Finset.mem_image.mpr ⟨x, by simp [show x ≠ r by
                  rintro rfl; exact hne (hf.1.symm.trans h)], by simp [h]⟩
      · exact Finset.mem_image.mpr ⟨y, by simp [show y ≠ r by
                  rintro rfl; exact hne (h.symm.trans hf.1)], by rw [h, Sym2.eq_swap]⟩
  have h := (Finset.card_le_card hle).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h
  have hh := hc.card_vert_le_card_edgeSet_add_one
  rw [isTree_iff_connected_and_card]
  refine ⟨hc, ?_⟩
  have hcard : G.edgeFinset.card = Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, edgeFinset_card]
  change Nat.card V ≤ Nat.card G.edgeSet + 1 at hh
  change Nat.card G.edgeSet + 1 = Nat.card V
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  rw [hV] at hh ⊢
  rw [hcard] at h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

lemma parents_unique {V : Type} {r : V} {f g : V → V} (hf : Rooted r f) (hgr : g r = r)
    (he : parentsGraph f = parentsGraph g) : f = g := by
  funext x
  obtain ⟨k, hk⟩ := hf.2 x
  induction k generalizing x with
  | zero =>
    change x = r at hk
    subst x
    rw [hf.1, hgr]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    by_cases hx : x = r
    · rw [hx, hf.1, hgr]
    have hn := rooted_no_return hf hx
    have h₁ : (parentsGraph f).Adj x (f x) := parents_adj.mpr
      ⟨Or.inl rfl, fun h => hn (by rw [← h, ← h])⟩
    rw [he] at h₁
    rcases (parents_adj.mp h₁).1 with h | h
    · exact h.symm
    · exact (hn ((ih (f x) hk).trans h)).elim

lemma dist_bound {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.Connected) (x r : V) :
    T.dist x r < Fintype.card V := by
  classical
  obtain ⟨p, hp, hl⟩ := hT.exists_path_of_dist x r
  have hh : p.support.toFinset.card ≤ Fintype.card V :=
    Finset.card_le_univ _
  classical
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hl] at hh
  omega

lemma exists_parent {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ f : V → V, Rooted r f ∧ (∀ x, (f^[Fintype.card V - 1]) x = r) ∧ parentsGraph f = T := by
  classical
  have h (x : V) : ∃ y, if x = r then y = r else T.Adj x y ∧ T.dist y r < T.dist x r := by
    by_cases hr : x = r
    · exact ⟨r, by simp [hr]⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x r
    cases p with
    | nil => exact (hr rfl).elim
    | @cons _ y _ e q =>
      exact ⟨y, if_neg hr ▸ ⟨e, by
        have := T.dist_le q
        rw [← hp, Walk.length_cons]
        omega⟩⟩
  choose f hf using h
  have hfr : f r = r := by simpa using hf r
  have aux (k : ℕ) (x : V) (hk : T.dist x r ≤ k) : (f^[k]) x = r := by
    induction k generalizing x with
    | zero =>
      exact (hT.connected x r).dist_eq_zero_iff.mp (by omega)
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      by_cases hx : x = r
      · apply ih
        simpa [hx, hfr]
      · apply ih
        have he := (if_neg hx ▸ hf x).2
        omega
  have hr : Rooted r f := ⟨hfr, fun x => ⟨_, aux _ _ le_rfl⟩⟩
  have hle : parentsGraph f ≤ T := by
    intro x y hadj
    obtain ⟨hxy, hne⟩ := parents_adj.mp hadj
    have edge (u v : V) (huv : u ≠ v) (he : f u = v) : T.Adj u v := by
      subst v
      have hu : u ≠ r := fun hh => huv (by rw [hh, hfr])
      exact (if_neg hu ▸ hf u).1
    exact hxy.elim (edge x y hne) (fun hh => (edge y x hne.symm hh).symm)
  have hmax := (hT.connected.maximal_le_isAcyclic_iff_isTree hle).mpr (parents_isTree hr)
  refine ⟨f, hr, fun x => aux _ _ (by have := dist_bound hT.connected x r; omega), ?_⟩
  exact le_antisymm hle (hmax.2 ⟨le_rfl, hT.isAcyclic⟩ hle)

def bipGraph (k : ℕ) : SimpleGraph (Fin 3 ⊕ Fin k) :=
  fromRel fun a b => a.isLeft ∧ b.isRight

lemma bipGraph_cross {k : ℕ} (a : Fin 3) (b : Fin k) :
    (bipGraph k).Adj (.inl a) (.inr b) :=
  ⟨Sum.inl_ne_inr, Or.inl ⟨rfl, rfl⟩⟩

def turn {k : ℕ} (a b : Fin (k+1)) (s : Fin k → Fin 3) : Prop :=
  ∃ h : b ≠ a, s ((finSuccAboveEquiv a).symm ⟨b,h⟩) = 2

noncomputable def rightParent {k : ℕ} (a b : Fin (k+1)) (s : Fin k → Fin 3)
    (x : Fin (k+1)) : Fin 3 := by
  classical
  exact if h : x = a then if turn a b s then 2 else 0
    else if x = b ∧ turn a b s then 0 else s ((finSuccAboveEquiv a).symm ⟨x,h⟩)

noncomputable def bipParents {k : ℕ} (a b : Fin (k+1)) (s : Fin k → Fin 3) :
    (Fin 3 ⊕ Fin (k+1)) → (Fin 3 ⊕ Fin (k+1))
  | .inl i => if i = 0 then .inl 0 else if i = 1 then .inr a else .inr b
  | .inr x => .inl (rightParent a b s x)

lemma bip_parents_rooted {k : ℕ} (a b : Fin (k+1)) (s : Fin k → Fin 3) :
    Rooted (.inl 0) (bipParents a b s) := by
  classical
  let f := bipParents a b s
  let R : Fin 3 ⊕ Fin (k+1) := .inl 0
  let ok (x : Fin 3 ⊕ Fin (k+1)) := ∃ j : ℕ, (f^[j]) x = R
  have root : ok R := ⟨0, rfl⟩
  have step {x y} (he : f x = y) (hy : ok y) : ok x := by
    obtain ⟨j, hj⟩ := hy
    exact ⟨j+1, by rwa [Function.iterate_succ_apply, he]⟩
  have h1 : f (.inl 1) = .inr a := rfl
  have h2 : f (.inl 2) = .inr b := rfl
  have good : ok (.inl 1) ∧ ok (.inl 2) := by
    by_cases hf : turn a b s
    · have hba : b ≠ a := by obtain ⟨h, _⟩ := hf; exact h
      have rb : ok (.inr b) := step (show f (.inr b) = R by
        simp [f, R, bipParents, rightParent, hba, hf]) root
      have l2 := step h2 rb
      have ra : ok (.inr a) := step (show f (.inr a) = .inl 2 by
        simp [f, bipParents, rightParent, hf]) l2
      exact ⟨step h1 ra, l2⟩
    · have ra : ok (.inr a) := step (show f (.inr a) = R by
        simp [f, R, bipParents, rightParent, hf]) root
      have l1 := step h1 ra
      refine ⟨l1, step h2 ?_⟩
      by_cases hba : b = a
      · simpa only [hba] using ra
      have hb := (show ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1 by decide)
        (s ((finSuccAboveEquiv a).symm ⟨b,hba⟩)) (fun h => hf ⟨hba,h⟩)
      rcases hb with hb | hb
      · exact step (show f (.inr b) = R by simp [f, R, bipParents, rightParent, hba, hf, hb]) root
      · exact step (show f (.inr b) = .inl 1 by simp [f, bipParents, rightParent, hba, hf, hb]) l1
  have left_ok (i : Fin 3) : ok (.inl i) := by
    fin_cases i
    · exact root
    · exact good.1
    · exact good.2
  refine ⟨rfl, ?_⟩
  rintro (i | x)
  · exact left_ok i
  · exact step rfl (left_ok (rightParent a b s x))

lemma bip_parents_le {k : ℕ} (a b : Fin (k+1)) (s : Fin k → Fin 3) :
    parentsGraph (bipParents a b s) ≤ bipGraph (k+1) := by
  have direct (x : Fin 3 ⊕ Fin (k+1)) (h : x ≠ bipParents a b s x) :
      (bipGraph (k+1)).Adj x (bipParents a b s x) := by
    cases x with
    | inr x => exact (bipGraph_cross _ _).symm
    | inl i =>
      fin_cases i
      · exact (h rfl).elim
      · exact bipGraph_cross _ _
      · exact bipGraph_cross _ _
  intro x y he
  obtain ⟨hh, hn⟩ := parents_adj.mp he
  rcases hh with h | h
  · rw [← h]
    exact direct _ (h.symm ▸ hn)
  · rw [← h]
    exact (direct _ (h.symm ▸ hn.symm)).symm

lemma bip_choice_injective {k : ℕ} :
    Function.Injective (fun p : Fin (k+1) × Fin (k+1) × (Fin k → Fin 3) =>
      parentsGraph (bipParents p.1 p.2.1 p.2.2)) := by
  classical
  rintro ⟨a,b,s⟩ ⟨a',b',s'⟩ he
  have h := parents_unique (bip_parents_rooted a b s)
    (bip_parents_rooted a' b' s').1 he
  have ha : a = a' := Sum.inr.inj (congrFun h (.inl 1))
  have hb : b = b' := Sum.inr.inj (congrFun h (.inl 2))
  subst a'; subst b'
  have hh (x : Fin (k+1)) : rightParent a b s x = rightParent a b s' x :=
    Sum.inl.inj (congrFun h (.inr x))
  have hturn : turn a b s ↔ turn a b s' := by
    have hq := hh a
    by_cases hs : turn a b s <;> by_cases ht : turn a b s' <;> simp [rightParent, hs, ht] at hq ⊢
  suffices s = s' by subst s'; rfl
  funext i
  let x := finSuccAboveEquiv a i
  have hx : ((finSuccAboveEquiv a).symm x) = i := (finSuccAboveEquiv a).symm_apply_apply i
  have heq : s ((finSuccAboveEquiv a).symm x) = s' ((finSuccAboveEquiv a).symm x) := by
    by_cases ht : x.val = b ∧ turn a b s
    · obtain ⟨hx', ht⟩ := ht
      have h1 : s ((finSuccAboveEquiv a).symm x) = 2 := by
        obtain ⟨hba, heq⟩ := ht
        have heq' : x = (⟨b,hba⟩ : {x // x ≠ a}) := Subtype.ext hx'
        rwa [heq']
      have h2 : s' ((finSuccAboveEquiv a).symm x) = 2 := by
        obtain ⟨hba, heq⟩ := hturn.mp ht
        have heq' : x = (⟨b,hba⟩ : {x // x ≠ a}) := Subtype.ext hx'
        rwa [heq']
      exact h1.trans h2.symm
    · have hnt : ¬ (x.val = b ∧ turn a b s') := fun h => ht ⟨h.1, hturn.mpr h.2⟩
      simpa only [rightParent, dif_neg x.property, if_neg ht, if_neg hnt] using hh x.val
  simpa only [hx] using heq

lemma bip_tree_lower (k : ℕ) : (k+1)^2 * 3^k ≤ treeCount (bipGraph (k+1)) := by
  classical
  let P := Fin (k+1) × Fin (k+1) × (Fin k → Fin 3)
  have f : P ↪ Trees (bipGraph (k+1)) :=
    ⟨fun p => ⟨parentsGraph (bipParents p.1 p.2.1 p.2.2),
       bip_parents_le .., parents_isTree (bip_parents_rooted ..)⟩,
      fun _ _ h => bip_choice_injective (congrArg Subtype.val h)⟩
  have h := Nat.card_le_card_of_injective f f.injective
  simpa [P, treeCount, Nat.card_eq_fintype_card, Fintype.card_fun, pow_two, Nat.mul_assoc] using h

def Three {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → Conn G ((S : Set V)ᶜ)

lemma three_fin {n : ℕ} {G : SimpleGraph (Fin n)} : Three G ↔ IsThreeConnected G := by
  simp [Three, IsThreeConnected]

lemma three_comap {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph W}
    (e : V ≃ W) (h : Three G) : Three (G.comap e) := by
  refine ⟨(Fintype.card_congr e).symm ▸ h.1, ?_⟩
  intro S hs
  let T := S.map e.toEmbedding
  have he (x : V) : x ∈ ((S : Set V)ᶜ) ↔ e x ∈ ((T : Set W)ᶜ) := by
    simp [T]
  let q := e.subtypeEquiv he
  exact (show (G.comap e).induce ((S : Set V)ᶜ) ≃g G.induce ((T : Set W)ᶜ) from
    ⟨q, Iff.rfl⟩).connected_iff.mpr (h.2 T (by simpa [T] using hs))

lemma treeCount_le_codes {V C : Type} [Fintype V] [Finite C] (G : SimpleGraph V) (r : V)
    (decode : C → V → V)
    (hcover : ∀ f, Rooted r f → (∀ x, (f^[Fintype.card V - 1]) x = r) →
      parentsGraph f ≤ G → ∃ c, decode c = f) : treeCount G ≤ Nat.card C := by
  classical
  have h (T : Trees G) : ∃ c, parentsGraph (decode c) = T.val := by
    obtain ⟨f, hf, hb, hfg⟩ := exists_parent T.property.2 r
    obtain ⟨c, hc⟩ := hcover f hf hb (hfg.symm ▸ T.property.1)
    exact ⟨c, hc ▸ hfg⟩
  choose f hf using h
  exact Nat.card_le_card_of_injective f (fun a b hab =>
    Subtype.ext ((hf a).symm.trans (hab ▸ hf b)))

def wheelRel (m : ℕ) : Option (Fin (m+6)) → Option (Fin (m+6)) → Prop
  | none, some _ => True
  | some i, some j => j = i + 1
  | _, _ => False

def wheel (m : ℕ) : SimpleGraph (Option (Fin (m+6))) := fromRel (wheelRel m)

lemma wheel_spoke (m : ℕ) (i : Fin (m+6)) : (wheel m).Adj none (some i) :=
  ⟨by simp, Or.inl trivial⟩

lemma one_ne_zero_rim (m : ℕ) : (1 : Fin (m+6)) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

lemma wheel_step (m : ℕ) (i : Fin (m+6)) : (wheel m).Adj (some i) (some (i+1)) := by
  refine ⟨fun h => one_ne_zero_rim m ?_, Or.inl rfl⟩
  have he := Option.some.inj h
  exact add_left_cancel (show i + 1 = i + 0 by simpa using he.symm)

lemma succ_add_one {d : ℕ} {i j : Fin d} (h : j.val = i.val + 1) :
    (i.succ : Fin (d+1)) + 1 = j.succ := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_succ]
  have hj := j.isLt
  have hd : 1 < d+1 := by omega
  have hh : (1 : Fin (d+1)).val = 1 := by simp [Nat.mod_eq_of_lt hd]
  rw [hh, Nat.mod_eq_of_lt (by omega)]
  omega

lemma wheel_three (m : ℕ) : Three (wheel m) := by
  classical
  refine ⟨by simp, ?_⟩
  intro S hs
  let U := (S : Set (Option (Fin (m+6))))ᶜ
  by_cases hroot : none ∈ S
  · have hmiss : ∃ c : Fin (m+6), ∀ i, i ≠ c → some i ∉ S := by
      by_cases h : ∃ c : Fin (m+6), some c ∈ S
      · obtain ⟨c, hc⟩ := h
        refine ⟨c, ?_⟩
        intro i hi hm
        have sub : ({none, some c, some i} : Finset _) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hroot
          · exact hc
          · exact hm
        have hp := Finset.card_le_card sub
        simp [hi.symm] at hp
        omega
      · exact ⟨0, fun i _ hi => h ⟨i,hi⟩⟩
    obtain ⟨c,hc⟩ := hmiss
    have rot_ne (i : Fin (m+5)) : c + i.succ ≠ c := by
      intro h
      have h' : i.succ = (0 : Fin (m+6)) :=
        add_left_cancel (h.trans (add_zero c).symm)
      exact Fin.succ_ne_zero i h'
    let f (i : Fin (m+5)) : U := ⟨some (c+i.succ), hc _ (rot_ne i)⟩
    have fst : ((0 : Fin (m+5)).succ : Fin (m+6)) = 1 := by
      apply Fin.ext
      simp
    have step (i j : Fin (m+5)) (h : j.val = i.val+1) :
        (wheel m).Adj (some (c + i.succ)) (some (c + j.succ)) := by
      rw [← succ_add_one h, ← add_assoc]
      exact wheel_step m _
    let path : pathGraph (m+5) →g (wheel m).induce U :=
      ⟨f, by
        intro i j h
        rcases pathGraph_adj.mp h with h | h
        · exact step i j (by omega)
        · exact (step j i (by omega)).symm⟩
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨f 0, ?_⟩
    rintro ⟨(x | x), hx⟩
    · exact (hx hroot).elim
    by_cases he : x = c
    · subst x
      exact (show ((wheel m).induce U).Adj ⟨some c,hx⟩ (f 0) by
        change (wheel m).Adj (some c) (some (c + (0 : Fin (m+5)).succ))
        rw [fst]; exact wheel_step m _).reachable.symm
    · have hne : x-c ≠ 0 := sub_ne_zero.mpr he
      obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr hne
      have heq : c+i.succ = x := calc
        c + i.succ = c + (x - c) := congrArg (c + ·) hi
        _ = x := by simpa only [add_comm] using sub_add_cancel x c
      have hf : f i = ⟨some x,hx⟩ := Subtype.ext (congrArg some heq)
      rw [← hf]
      exact ((pathGraph_preconnected (m+5)) 0 i).map path
  · apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨none,hroot⟩, ?_⟩
    rintro ⟨(x | x), hx⟩
    · exact Reachable.rfl
    · exact (show ((wheel m).induce U).Adj ⟨none,hroot⟩ ⟨some x,hx⟩ from
        wheel_spoke m x).reachable

abbrev WheelOK (s : Fin 6 → Fin 3) : Prop :=
  ∀ i : Fin 5, ¬(s i.castSucc = 1 ∧ s i.succ = 2)

instance wheelOKDec (s : Fin 6 → Fin 3) : Decidable (WheelOK s) :=
  inferInstanceAs (Decidable (∀ i : Fin 5, ¬(s i.castSucc = 1 ∧ s i.succ = 2)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma wheelOK_card : Fintype.card {s : Fin 6 → Fin 3 // WheelOK s} = 377 := by decide +kernel

def wheelDecode {m : ℕ} (c : Fin (m+6) → Fin 3) :
    Option (Fin (m+6)) → Option (Fin (m+6))
  | none => none
  | some i => if c i = 0 then none else if c i = 1 then some (i+1) else some (i-1)

lemma wheel_tree_upper (m : ℕ) : treeCount (wheel m) ≤ 377 * 3^m := by
  classical
  let P := {s : Fin 6 → Fin 3 // WheelOK s} × (Fin m → Fin 3)
  let make (p : P) : Fin (m+6) → Fin 3 := Sum.elim p.2 p.1.val ∘ finSumFinEquiv.symm
  have bound : treeCount (wheel m) ≤ Nat.card P := by
    apply treeCount_le_codes (wheel m) none (fun p => wheelDecode (make p))
    intro f hf _ hG
    have adj (i : Fin (m+6)) : (wheel m).Adj (some i) (f (some i)) := by
      apply hG
      refine parents_adj.mpr ⟨.inl rfl, ?_⟩
      have hn := rooted_no_return hf (x := some i) (by simp)
      intro h
      exact hn (by rw [← h, ← h])
    let encode (i : Fin (m+6)) : Fin 3 :=
      if f (some i) = none then 0 else if f (some i) = some (i+1) then 1 else 2
    have decode (i : Fin (m+6)) : wheelDecode encode (some i) = f (some i) := by
      have he := adj i
      rcases h : f (some i) with _ | j
      · simp [wheelDecode, encode, h]
      have he' : (wheel m).Adj (some i) (some j) := h ▸ he
      rcases (fromRel_adj .. |>.mp he').2 with h' | h'
      · have hj : j = i+1 := h'
        simp [wheelDecode, encode, h, hj]
      · have hj : i = j+1 := h'
        have eq : j = i-1 := eq_sub_of_add_eq hj.symm
        by_cases hx : j = i+1
        · simp [wheelDecode, encode, h, hx]
        · simpa [wheelDecode, encode, h, hx] using eq.symm
    have first (i : Fin 5) :
        (Fin.natAdd m i.castSucc : Fin (m+6)) + 1 = Fin.natAdd m i.succ := by
      apply Fin.ext
      have hh : (1 : Fin (m+6)).val = 1 := by simp
      simp only [Fin.val_add, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ, hh]
      rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    have good : WheelOK (fun i => encode (Fin.natAdd m i)) := by
      intro i h
      have hd := decode (Fin.natAdd m i.castSucc)
      have hd' := decode (Fin.natAdd m i.succ)
      have e1 : f (some (Fin.natAdd m i.castSucc)) = some (Fin.natAdd m i.succ) := by
        simpa only [wheelDecode, h.1, (by decide : (1 : Fin 3) ≠ 0), if_false,
          if_true, first, ↓reduceIte] using hd.symm
      have e2 : f (some (Fin.natAdd m i.succ)) = some (Fin.natAdd m i.castSucc) := by
        have he : (Fin.natAdd m i.succ : Fin (m+6)) - 1 = Fin.natAdd m i.castSucc := by
          rw [← first i, add_sub_cancel_right]
        simpa only [wheelDecode, h.2, (by decide : (2 : Fin 3) ≠ 0),
          (by decide : (2 : Fin 3) ≠ 1), if_false, he] using hd'.symm
      exact rooted_no_return hf (by simp) (e1 ▸ e2)
    let p : P := ⟨⟨fun i => encode (Fin.natAdd m i), good⟩, fun i => encode (Fin.castAdd 6 i)⟩
    have hmake : make p = encode := by
      funext i
      obtain ⟨(x | x),rfl⟩ := finSumFinEquiv.surjective i <;> simp [make, p]
    refine ⟨p, ?_⟩
    rw [hmake]
    funext v
    cases v with
    | none => exact hf.1.symm
    | some i => exact decode i
  simpa [P, Nat.card_eq_fintype_card, Fintype.card_fun, wheelOK_card] using bound

/-- A finite certificate of 3-connectivity: after a deletion, paths of length
at most three suffice to join all surviving vertices. -/
abbrev ShortPaths {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.card ≤ 2 →
    ∀ a b : V, a ∉ S → b ∉ S → a = b ∨ G.Adj a b ∨
      (∃ c : V, c ∉ S ∧ G.Adj a c ∧ G.Adj c b) ∨
      (∃ c d : V, c ∉ S ∧ d ∉ S ∧ G.Adj a c ∧ G.Adj c d ∧ G.Adj d b)

lemma three_of_short_paths {V : Type} [Fintype V] {G : SimpleGraph V}
    (hv : 4 ≤ Fintype.card V) (h : ShortPaths G) : Three G := by
  classical
  refine ⟨hv, fun S hS => ?_⟩
  let U := (S : Set V)ᶜ
  have hlt : S.card < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have adj {a b : V} (ha : a ∉ S) (hb : b ∉ S) (h : G.Adj a b) :
      (G.induce U).Reachable ⟨a,ha⟩ ⟨b,hb⟩ :=
    (show (G.induce U).Adj ⟨a,ha⟩ ⟨b,hb⟩ from h).reachable
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v,hv⟩,?_⟩
  rintro ⟨b,hb⟩
  rcases h S hS v b hv hb with rfl | hadj | ⟨c,hc,hvc,hcb⟩ | ⟨c,d,hc,hd,hvc,hcd,hdb⟩
  · exact Reachable.rfl
  · exact adj hv hb hadj
  · exact (adj hv hc hvc).trans (adj hc hb hcb)
  · exact (adj hv hc hvc).trans ((adj hc hd hcd).trans (adj hd hb hdb))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma prism6_three : Three Prism6 := by
  apply three_of_short_paths (by decide)
  unfold ShortPaths
  decide +kernel

def almostClique : SimpleGraph (Fin 5) :=
  fromRel fun a b => a < b ∧ ¬ (a = 0 ∧ b = 1)

instance : DecidableRel almostClique.Adj :=
  inferInstanceAs (DecidableRel (fromRel _).Adj)

set_option maxRecDepth 4096 in
lemma almostClique_three : Three almostClique := by
  apply three_of_short_paths (by decide)
  unfold ShortPaths
  decide +kernel

/-- The neighbors of the five nonroot vertices of the prism, in order. -/
def prismChoices : Fin 5 → Fin 3 → Fin 6 :=
  ![![0,2,4], ![0,1,5], ![4,5,0], ![3,5,1], ![3,4,2]]

def prismDecode (s : Fin 5 → Fin 3) : Fin 6 → Fin 6 :=
  Fin.cases 0 (fun i => prismChoices i (s i))

abbrev PrismCodeOK (s : Fin 5 → Fin 3) : Prop :=
  ∀ v : Fin 6, (prismDecode s)^[5] v = 0

instance (s : Fin 5 → Fin 3) : Decidable (PrismCodeOK s) :=
  inferInstanceAs (Decidable (∀ v : Fin 6, (prismDecode s)^[5] v = 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma prismCode_card : Fintype.card {s : Fin 5 → Fin 3 // PrismCodeOK s} = 75 := by
  decide +kernel

lemma prism6_tree_upper : treeCount Prism6 ≤ 75 := by
  classical
  let P := {s : Fin 5 → Fin 3 // PrismCodeOK s}
  have hcount : treeCount Prism6 ≤ Nat.card P := by
    apply treeCount_le_codes Prism6 0 (fun c : P => prismDecode c.val)
    intro f hf hb hG
    have adj (i : Fin 5) : Prism6.Adj i.succ (f i.succ) := by
      apply hG
      exact parents_adj.mpr ⟨Or.inl rfl, fun h =>
        rooted_no_return hf (Fin.succ_ne_zero i) (by rw [← h, ← h])⟩
    have choices : ∀ (i : Fin 5) (j : Fin 6), Prism6.Adj i.succ j →
        ∃ c : Fin 3, prismChoices i c = j := by decide
    choose s hs using fun i => choices i _ (adj i)
    have he : prismDecode s = f := by
      funext v
      refine Fin.cases hf.1.symm (fun i => ?_) v
      simpa [prismDecode] using hs i
    have hok : PrismCodeOK s := by
      unfold PrismCodeOK
      rw [he]
      exact hb
    exact ⟨⟨s,hok⟩, he⟩
  simpa [P, Nat.card_eq_fintype_card, prismCode_card] using hcount

/-! ### Comparing graphs on the same number of vertices -/

def flatBip_iso (k : ℕ) : bipGraph k ≃g flatBip k where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    all_goals
      simp [flatBip_adj, bipGraph, fromRel_adj, Fin.val_natAdd]

lemma flat_tree_lower (k : ℕ) (hk : 3 ≤ k) : k^2 * 3^(k-1) ≤ treeCount (flatBip k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [← treeCount_congr (flatBip_iso (k+1))]
    simpa only [Nat.add_sub_cancel] using bip_tree_lower k

lemma competitor_from_count {n : ℕ} {G : SimpleGraph (Fin n)} {V : Type} [Fintype V]
    {H : SimpleGraph V} (e : Fin n ≃ V) (h : Three H) (hlt : treeCount H < treeCount G) :
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G := by
  refine ⟨H.comap e, three_fin.mp (three_comap e h), ?_⟩
  change treeCount (H.comap e) < treeCount G
  rwa [treeCount_congr (SimpleGraph.Iso.comap e H)]

lemma wheel_comparison (m : ℕ) : 377 * 3^m < (m+4)^2 * 3^(m+4-1) := by
  have h : 4 ≤ m+4 := by omega
  have hs : 4^2 ≤ (m+4)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul h h
  have hp : 377 < (m+4)^2 * 27 :=
    (show 377 < 4^2 * 27 by decide).trans_le (Nat.mul_le_mul_right 27 hs)
  calc
    377 * 3^m < (m+4)^2 * 27 * 3^m := Nat.mul_lt_mul_of_pos_right hp (by positivity)
    _ = (m+4)^2 * 3^(m+4-1) := by
      rw [show m+4-1 = m+3 by omega, pow_add]
      ring

lemma bip_competitor {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (hk : 3 ≤ k)
    (e : Fin n ≃ Fin (3+k)) (hle : treeCount (flatBip k) ≤ treeCount G) :
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G := by
  have lb := (flat_tree_lower k hk).trans hle
  by_cases h : k = 3
  · subst k
    exact competitor_from_count e prism6_three
      (prism6_tree_upper.trans_lt ((show 75 < 3^2 * 3^(3-1) by decide).trans_le lb))
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    have he : k = m+4 := by omega
    clear hm
    subst k
    have hn := Fintype.card_congr e
    simp only [Fintype.card_fin] at hn
    let e' : Fin n ≃ Option (Fin (m+6)) := Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_option]
      omega)
    exact competitor_from_count e' (wheel_three m)
      ((wheel_tree_upper m).trans_lt ((wheel_comparison m).trans_le lb))

lemma spanning_biclique_competitor {n : ℕ} {G : SimpleGraph (Fin n)}
    {A B : Finset (Fin n)} (h : Biclique G A B) (hu : A ∪ B = Finset.univ) :
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G := by
  let P := packBip A B h.left_card rfl h.disjoint
  let q : Fin (3+B.card) ≃ Fin n := Equiv.ofBijective P.f
    ⟨P.f.injective, fun x => P.covers x (hu.symm ▸ Finset.mem_univ x)⟩
  have hle : (flatBip B.card).comap q.symm ≤ G := by
    intro a b hab
    have hadj := P.adj h.adj (q.symm a) (q.symm b) hab
    change G.Adj (q (q.symm a)) (q (q.symm b)) at hadj
    simpa only [Equiv.apply_symm_apply] using hadj
  apply bip_competitor h.right_card q.symm
  rw [← treeCount_congr (SimpleGraph.Iso.comap q.symm (flatBip B.card))]
  exact treeCount_mono hle

lemma clique_not_minimal {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsThreeConnected G) (hp : ¬ HasMinor G Prism)
    (hc : HasMinor G (⊤ : SimpleGraph (Fin 5)))
    (hm : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H) : False := by
  obtain ⟨f,hf⟩ := k5_embedded hG hp hc
  let e : Fin 5 ≃ Fin n := Equiv.ofBijective f ⟨f.injective, clique_spans hG hp f hf⟩
  let J := almostClique.comap e.symm
  have hle : J ≤ G := by
    intro x y hxy
    have he := hf (e.symm x) (e.symm y) (fun h => hxy.ne (e.symm.injective h))
    change G.Adj (e (e.symm x)) (e (e.symm y)) at he
    simpa only [Equiv.apply_symm_apply] using he
  have hlt : J < G := by
    apply lt_of_le_not_ge hle
    intro h
    have he : almostClique.Adj (e.symm (e 0)) (e.symm (e 1)) := h (hf 0 1 (by decide))
    exact (by decide : ¬ almostClique.Adj 0 1) (by simpa only [Equiv.symm_apply_apply] using he)
  exact hm J hlt (three_fin.mp (three_comap e.symm almostClique_three))

end OMA.PrismFree

-- Dirac's prism-free classification motivates the two cases. Here only the
-- needed subgraphs are derived, directly from the excluded-minor definition.
-- G. A. Dirac, Some Results Concerning the Structure of Graphs (1963),
-- https://doi.org/10.4153/CMB-1963-019-5
theorem OMA.solution : OMA.R_mo_42187_R1.H1 := by
  classical
  intro n G hG hmin hn hp
  by_cases hc : HasMinor G (⊤ : SimpleGraph (Fin 5))
  · exact (OMA.PrismFree.clique_not_minimal hG hp hc hmin).elim
  have hb : HasMinor G K33 := by
    by_contra h
    exact hn ⟨hc,h⟩
  obtain ⟨A,B,h,hall⟩ := OMA.PrismFree.spanning_biclique hG hp hb
  exact OMA.PrismFree.spanning_biclique_competitor h hall
