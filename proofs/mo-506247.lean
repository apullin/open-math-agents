import OMAStatements.S_mo_506247

-- Problem: mo-506247
-- Credit: @apullin

namespace CoherentInjections

open Set Filter

variable {X : Type}

-- Only finitely many points can use the first n columns.
def Sparse (s : Set X) (f : X → ℕ × ℕ) : Prop :=
  InjOn f s ∧ ∀ n : ℕ, {x ∈ s | (f x).1 ≤ n}.Finite

def Agrees (s : Set X) (f g : X → ℕ × ℕ) : Prop :=
  {x ∈ s | f x ≠ g x}.Finite

lemma avoid (s : Set X) (f : X → ℕ × ℕ) (hf : InjOn f s)
    (t : Set (ℕ × ℕ)) (ht : t.Finite) :
    ∀ᶠ x in cofinite, x ∈ s → f x ∉ t := by
  apply eventually_cofinite.mpr
  simp only [_root_.not_imp, not_not]
  exact Set.Finite.of_finite_image (f := f) (ht.subset (by rintro _ ⟨x, h, rfl⟩; exact h.2))
    (hf.mono fun _ h => h.1)

-- After discarding finitely many points of s, its graph is compatible
-- with the whole graph on t, in both directions.
lemma compatible {s t : Set X} {f g : X → ℕ × ℕ}
    (hf : InjOn f s) (hg : InjOn g t) (h : Agrees (s ∩ t) f g)
    (hn : s ⊆ t ∨ t ⊆ s) :
    ∀ᶠ x in cofinite, x ∈ s → ∀ y ∈ t, (x = y ↔ f x = g y) := by
  have he : ∀ᶠ x in cofinite, x ∈ s ∩ t → f x = g x := by
    rw [eventually_cofinite]
    simp only [_root_.not_imp]
    exact h
  filter_upwards [he, avoid s f hf _ (h.image g)] with x hx ha xs y yt
  refine ⟨fun e => by subst y; exact hx ⟨xs, yt⟩, fun e => ?_⟩
  rcases hn with hs | ht
  · exact hg (hs xs) yt ((hx ⟨xs, hs xs⟩).symm.trans e)
  · by_cases hxy : f y = g y
    · exact hf xs (ht yt) (e.trans hxy.symm)
    · exact (ha xs ⟨y, ⟨⟨ht yt, yt⟩, hxy⟩, e.symm⟩).elim

-- Use one fresh slot per column to fill the rest of a countable set.
lemma fill {s d : Set X} (hs : s.Countable) {f : X → ℕ × ℕ}
    (hf : Sparse d f) :
    ∃ g, Sparse s g ∧ ∀ x ∈ d, g x = f x := by
  classical
  obtain ⟨e, he⟩ := countable_iff_exists_injOn.mp hs
  choose k hk using fun n => ((hf.2 n).image (fun x => (f x).2)).exists_notMem
  let g (x : X) := if x ∈ d then f x else (e x, k (e x))
  have sep : ∀ x ∈ d, ∀ y : X, f x ≠ (e y, k (e y)) := by
    intro x hx y eq
    exact hk (e y) ⟨x, ⟨hx, (congrArg Prod.fst eq).le⟩, congrArg Prod.snd eq⟩
  refine ⟨g, ⟨?_, ?_⟩, fun x hx => if_pos hx⟩
  · intro x hx y hy eq
    dsimp [g] at eq
    split_ifs at eq with xd yd yd
    · exact hf.1 xd yd eq
    · exact (sep x xd y eq).elim
    · exact (sep y yd x eq.symm).elim
    · exact he hx hy (congrArg Prod.fst eq)
  · intro n
    have hem : {x ∈ s | e x ≤ n}.Finite :=
      Set.Finite.of_finite_image (f := e)
        ((finite_Iic n).subset (by rintro _ ⟨x, h, rfl⟩; exact h.2))
        (he.mono fun _ h => h.1)
    apply ((hf.2 n).union hem).subset
    rintro x ⟨hx, h⟩
    by_cases xd : x ∈ d
    · exact Or.inl ⟨xd, by simpa only [g, if_pos xd] using h⟩
    · exact Or.inr ⟨hx, by simpa only [g, if_neg xd] using h⟩

-- Natural priorities make both the number of compatibility tests for
-- a point and the number of graphs contributing to a fixed column finite.
lemma merge {ι : Type} [Countable ι] {s : Set X} (hs : s.Countable)
    (D : ι → Set X) (F : ι → X → ℕ × ℕ)
    (hn : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i)
    (hf : ∀ i, Sparse (D i) (F i))
    (ha : ∀ i j, Agrees (D i ∩ D j) (F i) (F j)) :
    ∃ g, Sparse s g ∧ ∀ i, Agrees (D i) g (F i) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have fin (n : ℕ) : {i | e i ≤ n}.Finite :=
    (finite_Iic n).preimage he.injOn
  let keep (i : ι) (x : X) := x ∈ D i ∧ e i ≤ (F i x).1 ∧
    ∀ j ∈ {j | e j ≤ e i}, ∀ y ∈ D j, (x = y ↔ F i x = F j y)
  have matchUp {i j x y} (hi : keep i x) (hj : keep j y) :
      x = y ↔ F i x = F j y := by
    rcases le_total (e j) (e i) with h | h
    · exact hi.2.2 j h y hj.1
    · exact (eq_comm.trans (hj.2.2 i h x hi.1)).trans eq_comm
  let d := {x | ∃ i, keep i x}
  let f (x : X) := if h : ∃ i, keep i x then F h.choose x else (0, 0)
  have spec (x : X) (hx : x ∈ d) : ∃ i, keep i x ∧ f x = F i x :=
    ⟨Exists.choose hx, Exists.choose_spec hx, dif_pos hx⟩
  have sparse : Sparse d f := by
    constructor
    · intro x hx y hy eq
      obtain ⟨i, hi, ei⟩ := spec x hx
      obtain ⟨j, hj, ej⟩ := spec y hy
      exact (matchUp hi hj).mpr (ei.symm.trans (eq.trans ej))
    · intro n
      apply ((fin n).biUnion fun i _ => (hf i).2 n).subset
      rintro x ⟨hx, low⟩
      obtain ⟨i, hi, ei⟩ := spec x hx
      rw [ei] at low
      exact mem_iUnion₂.mpr ⟨i, hi.2.1.trans low, hi.1, low⟩
  obtain ⟨g, hg, hgf⟩ := fill hs sparse
  refine ⟨g, hg, fun i => ?_⟩
  have hall : ∀ᶠ x in cofinite, ∀ j ∈ {j | e j ≤ e i},
      x ∈ D i → ∀ y ∈ D j, (x = y ↔ F i x = F j y) :=
    (fin (e i)).eventually_all.mpr fun j _ =>
      compatible (hf i).1 (hf j).1 (ha i j) (hn i j)
  have high : ∀ᶠ x in cofinite, x ∈ D i → e i ≤ (F i x).1 := by
    apply eventually_cofinite.mpr
    simp only [_root_.not_imp, not_le]
    exact ((hf i).2 (e i)).subset fun _ h => ⟨h.1, h.2.le⟩
  have ev : ∀ᶠ x in cofinite, x ∈ D i → g x = F i x := by
    filter_upwards [hall, high] with x hx h xD
    have hi : keep i x := ⟨xD, h xD, fun j hj => hx j hj xD⟩
    have xd : x ∈ d := ⟨i, hi⟩
    obtain ⟨j, hj, eq⟩ := spec x xd
    exact (hgf x xd).trans (eq.trans ((matchUp hj hi).mp rfl))
  rw [eventually_cofinite] at ev
  simp only [_root_.not_imp] at ev
  exact ev

variable [LinearOrder X]

lemma overlap {a b : X} {f g : X → ℕ × ℕ}
    (h : a < b → Agrees (Iic a) g f)
    (k : b < a → Agrees (Iic b) f g)
    (e : a = b → f = g) : Agrees (Iic a ∩ Iic b) f g := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (h hab).subset fun _ hx => ⟨hx.1.1, Ne.symm hx.2⟩
  · simp [Agrees, e hab]
  · exact (k hab).subset fun _ hx => ⟨hx.1.2, hx.2⟩

-- At each stage require agreement with all strictly earlier stages.
def Stage (a : X) (F : ∀ b : X, b < a → X → ℕ × ℕ)
    (g : X → ℕ × ℕ) : Prop :=
  Sparse (Iic a) g ∧ ∀ b (h : b < a), Agrees (Iic b) g (F b h)

lemma initialSegments [WellFoundedLT X] (hc : ∀ x : X, (Iio x).Countable) :
    ∃ F : X → X → ℕ × ℕ, ∀ a, Stage a (fun b _ => F b) (F a) := by
  classical
  let step (a : X) (F : ∀ b : X, b < a → X → ℕ × ℕ) :=
    if h : ∃ g, Stage a F g then h.choose else fun _ => (0, 0)
  let F := wellFounded_lt.fix (C := fun _ : X => X → ℕ × ℕ) step
  refine ⟨F, fun a => ?_⟩
  induction a using (wellFounded_lt (α := X)).induction with
  | h a ih =>
    have hca : (Iic a).Countable := by
      exact ((hc a).insert a).mono fun x hx => (le_iff_eq_or_lt.mp hx)
    letI : Countable (Iio a) := hc a
    have hex : ∃ g, Stage a (fun b _ => F b) g := by
      obtain ⟨g, hg, hag⟩ := merge hca (fun i : Iio a => Iic i.val)
        (fun i => F i.val)
        (fun i j => (le_total i.val j.val).imp Iic_subset_Iic.mpr Iic_subset_Iic.mpr)
        (fun i => (ih i.val i.property).1)
        (fun i j => overlap (fun h => (ih j.val j.property).2 i.val h)
          (fun h => (ih i.val i.property).2 j.val h) (fun h => congrArg F h))
      exact ⟨g, hg, fun b h => hag ⟨b, h⟩⟩
    have eq : F a = step a (fun b _ => F b) := wellFounded_lt.fix_eq (C := fun _ : X => X → ℕ × ℕ) step a
    rw [eq]
    dsimp only [step]
    rw [dif_pos hex]
    exact hex.choose_spec

lemma bounded (hc : ∀ x : X, (Iio x).Countable) (hu : ¬ (univ : Set X).Countable)
    {s : Set X} (hs : s.Countable) : ∃ a, s ⊆ Iic a := by
  by_contra h
  apply hu
  apply (hs.biUnion (t := fun y _ => Iio y) (fun y _ => hc y)).mono
  intro x _
  by_contra hx
  exact h ⟨x, fun y hy => le_of_not_gt fun hxy =>
    hx (mem_iUnion₂.mpr ⟨y, hy, hxy⟩)⟩

end CoherentInjections

open Set CoherentInjections

theorem OMA.solution : type_of% @OMA.S_mo_506247.main := by
  classical
  intro X _ _ hc
  by_cases hu : (univ : Set X).Countable
  · obtain ⟨f, hf⟩ := countable_iff_exists_injOn.mp hu
    exact ⟨fun _ => f, fun _ => hf.mono (subset_univ _), fun _ _ => by simp⟩
  obtain ⟨F, hF⟩ := initialSegments (X := X) hc
  choose b hb using fun s : {s : Set X // s.Countable} => bounded hc hu s.property
  let code (p : ℕ × ℕ) := Nat.pair p.1 p.2
  refine ⟨fun s x => code (F (b s) x), ?_, ?_⟩
  · intro s x hx y hy he
    exact (hF (b s)).1.1 (hb s hx) (hb s hy)
      (Prod.ext (Nat.pair_eq_pair.mp he).1 (Nat.pair_eq_pair.mp he).2)
  · intro s t
    have h : Agrees (Iic (b s) ∩ Iic (b t)) (F (b s)) (F (b t)) :=
      overlap ((hF (b t)).2 (b s)) ((hF (b s)).2 (b t)) (fun e => congrArg F e)
    exact h.subset fun _ hx =>
      ⟨⟨hb s hx.1.1, hb t hx.1.2⟩, fun e => hx.2 (congrArg code e)⟩

