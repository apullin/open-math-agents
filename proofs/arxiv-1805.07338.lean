import OMAStatements.S_arxiv_1805_07338

/-!
Problem: arxiv-1805.07338
Credit: @apullin

Counterexample to Conjecture 1.3 of Besomi, Pavez-Signé and Stein.
The obstruction is from Hyde and Reed, Procedia Computer Science 223 (2023),
217–222, §3, https://doi.org/10.1016/j.procs.2023.08.263.
We use the 7-by-8 rook graph in place of their random regular graph.
-/

namespace OMA.Arxiv180507338

open SimpleGraph

/-- Add one new vertex adjacent to all existing vertices. -/
def cone {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | some _, none | none, some _ => True
    | some u, some v => G.Adj u v
  symm.symm u v := by
    cases u <;> cases v
    · exact id
    · exact id
    · exact id
    · exact G.symm.symm _ _
  loopless.irrefl u := by
    cases u with
    | none => exact id
    | some u => exact G.loopless.irrefl u

instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (cone G).Adj
  | none, none => isFalse id
  | some _, none | none, some _ => isTrue trivial
  | some u, some v => inferInstanceAs (Decidable (G.Adj u v))

def coneApexNeighbors {V : Type*} (G : SimpleGraph V) : V ≃ (cone G).neighborSet none where
  toFun x := ⟨some x, trivial⟩
  invFun
    | ⟨none, h⟩ => False.elim h
    | ⟨some x, _⟩ => x
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_ | x, hx⟩
    · exact False.elim hx
    · rfl

def coneVertexNeighbors {V : Type*} (G : SimpleGraph V) (x : V) :
    Option (G.neighborSet x) ≃ (cone G).neighborSet (some x) where
  toFun
    | none => ⟨none, trivial⟩
    | some y => ⟨some y.val, y.property⟩
  invFun
    | ⟨none, _⟩ => none
    | ⟨some y, hy⟩ => some ⟨y, hy⟩
  left_inv := by rintro (_ | ⟨y, hy⟩) <;> rfl
  right_inv := by rintro ⟨_ | y, hy⟩ <;> rfl

theorem cone_degree_apex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (cone G).degree none = Fintype.card V := by
  rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_congr (coneApexNeighbors G)).symm

theorem cone_degree_vertex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : (cone G).degree (some x) = G.degree x + 1 := by
  rw [← card_neighborSet_eq_degree, ← Fintype.card_congr (coneVertexNeighbors G x),
    Fintype.card_option, card_neighborSet_eq_degree]

abbrev Board := Fin 7 × Fin 8

def rook : SimpleGraph Board := (completeGraph (Fin 7)).boxProd (completeGraph (Fin 8))

instance : DecidableRel rook.Adj := fun x y =>
  inferInstanceAs (Decidable
    (x.1 ≠ y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1))

theorem rook_degree (x : Board) : rook.degree x = 13 := by
  have h : rook.degree x =
      (completeGraph (Fin 7)).degree x.1 + (completeGraph (Fin 8)).degree x.2 :=
    @degree_boxProd _ _ (completeGraph (Fin 7)) (completeGraph (Fin 8)) x _ _
      (inferInstance : Fintype (rook.neighborSet x))
  rw [h, complete_graph_degree, complete_graph_degree]
  rfl

theorem exists_fin_ne_pair {n : ℕ} (hn : 2 < n) (a b : Fin n) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  have hcard : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_two.trans_lt (by simpa using hn)
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨c, by simpa using hc⟩

theorem rook_common_neighbor (x y : Board) : ∃ z, rook.Adj x z ∧ rook.Adj y z := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  by_cases hr : a = c
  · subst c
    obtain ⟨e, heb, hed⟩ := exists_fin_ne_pair (by decide) b d
    exact ⟨(a, e), Or.inr ⟨Ne.symm heb, rfl⟩, Or.inr ⟨Ne.symm hed, rfl⟩⟩
  · by_cases hc : b = d
    · subst d
      obtain ⟨e, hea, hec⟩ := exists_fin_ne_pair (by decide) a c
      exact ⟨(e, b), Or.inl ⟨Ne.symm hea, rfl⟩, Or.inl ⟨Ne.symm hec, rfl⟩⟩
    · exact ⟨(a, d), Or.inr ⟨hc, rfl⟩, Or.inl ⟨Ne.symm hr, rfl⟩⟩

/-- Assigning a parent of smaller depth to every non-root vertex defines a tree. -/
def parentGraph {V : Type*} (root : V) (p : V → V) (depth : V → ℕ)
    (hp : ∀ x ≠ root, depth (p x) < depth x) : SimpleGraph V where
  Adj u v := (u ≠ root ∧ p u = v) ∨ (v ≠ root ∧ p v = u)
  symm.symm _ _ := Or.symm
  loopless.irrefl x := by
    rintro (⟨hx, he⟩ | ⟨hx, he⟩) <;> exact (Nat.lt_irrefl _ (he ▸ hp x hx))

theorem parentGraph_isTree {V : Type*} [Finite V] [DecidableEq V] (root : V)
    (p : V → V) (depth : V → ℕ) (hp : ∀ x ≠ root, depth (p x) < depth x) :
    (parentGraph root p depth hp).IsTree := by
  let G := parentGraph root p depth hp
  have reachable (n : ℕ) (x : V) (hx : depth x = n) : G.Reachable x root := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases he : x = root
      · subst x
        exact Reachable.refl root
      · have hxp : G.Adj x (p x) := Or.inl ⟨he, rfl⟩
        exact hxp.reachable.trans (ih _ (hx ▸ hp x he) _ rfl)
  have : Nonempty V := ⟨root⟩
  have conn : G.Connected := ⟨fun x y =>
    (reachable _ x rfl).trans (reachable _ y rfl).symm⟩
  let edgeOf (x : {v // v ≠ root}) : G.edgeSet :=
    ⟨s(x.val, p x.val), by rw [mem_edgeSet]; exact Or.inl ⟨x.property, rfl⟩⟩
  have hbij : Function.Bijective edgeOf := by
    constructor
    · intro x y h
      have he : s(x.val, p x.val) = s(y.val, p y.val) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp he with hsame | hswap
      · exact Subtype.ext hsame.1
      · have hx := hp x.val x.property
        have hy := hp y.val y.property
        rw [hswap.2] at hx
        rw [← hswap.1] at hy
        exact (Nat.lt_asymm hx hy).elim
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        rcases he with ⟨hx, hxy⟩ | ⟨hy, hyx⟩
        · exact ⟨⟨x, hx⟩, Subtype.ext (by simp [edgeOf, hxy])⟩
        · exact ⟨⟨y, hy⟩, Subtype.ext (by simp [edgeOf, hyx, Sym2.eq_swap])⟩
  have he := Nat.card_congr (Equiv.ofBijective edgeOf hbij)
  have hv := Nat.card_congr (Equiv.optionSubtypeNe root)
  rw [Finite.card_option, he] at hv
  exact isTree_iff_connected_and_card.mpr ⟨conn, hv⟩

abbrev TreeVertex (r : ℕ) := Option (Bool × Option (Fin r))

def center {r : ℕ} (b : Bool) : TreeVertex r := some (b, none)

/-- Index the neighbors of a center: the root, then its own leaves. -/
def branch {r : ℕ} (b : Bool) : Option (Fin r) → TreeVertex r
  | none => none
  | some i => some (b, some i)

def twigParent {r : ℕ} : TreeVertex r → TreeVertex r
  | none | some (_, none) => none
  | some (b, some _) => center b

def twigDepth {r : ℕ} : TreeVertex r → ℕ
  | none => 0
  | some (_, none) => 1
  | some (_, some _) => 2

theorem twig_parent_lt {r : ℕ} :
    ∀ x : TreeVertex r, x ≠ none → twigDepth (twigParent x) < twigDepth x := by
  rintro (_ | ⟨b, _ | i⟩) hx <;> simp_all [twigDepth, twigParent, center]

def twigs (r : ℕ) : SimpleGraph (TreeVertex r) :=
  parentGraph none twigParent twigDepth twig_parent_lt

theorem twigs_isTree (r : ℕ) : (twigs r).IsTree :=
  parentGraph_isTree none twigParent twigDepth twig_parent_lt

theorem center_adj_branch {r : ℕ} (b : Bool) (i : Option (Fin r)) :
    (twigs r).Adj (center b) (branch b i) := by
  cases i with
  | none => exact Or.inl ⟨Option.some_ne_none _, rfl⟩
  | some i => exact Or.inr ⟨Option.some_ne_none _, rfl⟩

theorem branch_injective {r : ℕ} (b : Bool) : Function.Injective (@branch r b) := by
  rintro (_ | i) (_ | j) hij <;> simp_all [branch]

theorem branch_ne_center {r : ℕ} (b c : Bool) (i : Option (Fin r)) :
    branch b i ≠ center c := by
  cases i <;> simp [branch, center]

theorem branches_intersect_at_root {r : ℕ} (i j : Option (Fin r))
    (h : branch false i = branch true j) : branch false i = none := by
  cases i <;> cases j <;> simp_all [branch]

/-- The Hyde–Reed obstruction: the two large tree neighborhoods overlap too little. -/
theorem no_embedding_into_cone {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hreg : ∀ x, G.degree x = r)
    (hcommon : ∀ x y, ∃ z, G.Adj x z ∧ G.Adj y z)
    (f : TreeVertex r → Option V) (hinj : Function.Injective f)
    (hadj : ∀ u v, (twigs r).Adj u v → (cone G).Adj (f u) (f v)) : False := by
  -- At a center landing off the apex, its neighborhood fills all r + 1 slots.
  have hit (b : Bool) (x : V) (hx : f (center b) = some x) (w : Option V)
      (hw : (cone G).Adj (some x) w) : ∃ i, f (branch b i) = w := by
    let g (i : Option (Fin r)) : (cone G).neighborSet (some x) :=
      ⟨f (branch b i), hx ▸ hadj _ _ (center_adj_branch b i)⟩
    have hgi : Function.Injective g := fun _ _ h =>
      branch_injective b (hinj (congrArg Subtype.val h))
    have hcard : Fintype.card (Option (Fin r)) = Fintype.card ((cone G).neighborSet (some x)) := by
      rw [Fintype.card_option, Fintype.card_fin, card_neighborSet_eq_degree, cone_degree_vertex,
        hreg]
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hgi, hcard⟩).2 ⟨w, hw⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  -- Neither center can use the apex, since the other would need it as a neighbor.
  have noApex (b c : Bool) (hbc : b ≠ c) (hb : f (center b) = none) : False := by
    cases hc : f (center c) with
    | none => exact hbc (by simpa [center] using hinj (hb.trans hc.symm))
    | some x =>
      obtain ⟨i, hi⟩ := hit c x hc none trivial
      exact branch_ne_center c b i (hinj (hi.trans hb.symm))
  rcases h₀ : f (center false) with (_ | x)
  · exact noApex false true (by decide) h₀
  rcases h₁ : f (center true) with (_ | y)
  · exact noApex true false (by decide) h₁
  -- Every shared neighbor must be the root's image, by injectivity.
  have shared (w : Option V) (hx : (cone G).Adj (some x) w) (hy : (cone G).Adj (some y) w) :
      f none = w := by
    obtain ⟨i, hi⟩ := hit false x h₀ w hx
    obtain ⟨j, hj⟩ := hit true y h₁ w hy
    rw [← branches_intersect_at_root i j (hinj (hi.trans hj.symm))]
    exact hi
  obtain ⟨z, hxz, hyz⟩ := hcommon x y
  exact Option.some_ne_none z ((shared (some z) hxz hyz).symm.trans (shared none trivial trivial))

end OMA.Arxiv180507338

open SimpleGraph OMA.Arxiv180507338 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_07338.main) := by
  classical
  intro h
  let eG : Fin 57 ≃ Option Board :=
    (Fintype.equivFinOfCardEq (by norm_num [Board])).symm
  let eT : Fin 29 ≃ TreeVertex 13 :=
    (Fintype.equivFinOfCardEq (by norm_num [TreeVertex, Fintype.card_bool])).symm
  let G := (cone rook).comap eG
  let T := (twigs 13).comap eT
  have hmin : 28 ≤ 2 * G.minDegree := by
    suffices hm : 14 ≤ G.minDegree by omega
    apply G.le_minDegree_of_forall_le_degree
    intro v
    rw [← (Iso.comap eG (cone rook)).degree_eq v]
    change 14 ≤ (cone rook).degree (eG v)
    cases eG v with
    | none => rw [cone_degree_apex]; norm_num [Board]
    | some x => rw [cone_degree_vertex, rook_degree]
  have hmax : 2 * 28 ≤ G.maxDegree := by
    have hd := G.degree_le_maxDegree (eG.symm none)
    rw [← (Iso.comap eG (cone rook)).degree_eq (eG.symm none)] at hd
    change (cone rook).degree (eG (eG.symm none)) ≤ G.maxDegree at hd
    have he : (cone rook).degree (eG (eG.symm none)) = (cone rook).degree none :=
      congrArg (fun v : Option Board => (cone rook).degree v) (eG.apply_symm_apply none)
    rw [he, cone_degree_apex] at hd
    simpa [Board] using hd
  have htree : T.IsTree := (Iso.comap eT (twigs 13)).isTree_iff.mpr (twigs_isTree 13)
  obtain ⟨f, hf, ha⟩ := h 28 57 (by decide) G hmin hmax T htree
  exact no_embedding_into_cone rook rook_degree rook_common_neighbor
    (fun x => eG (f (eT.symm x))) (eG.injective.comp (hf.comp eT.symm.injective)) (by
      intro x y hxy
      apply ha (eT.symm x) (eT.symm y)
      change (twigs 13).Adj (eT (eT.symm x)) (eT (eT.symm y))
      simpa only [Equiv.apply_symm_apply] using hxy)
