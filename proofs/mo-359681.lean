import OMAStatements.S_mo_359681

-- Problem: mo-359681
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Function Encodable Nat.Partrec OMA.S_mo_359681
open scoped Classical Computability
noncomputable section
namespace Council
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

abbrev SeqN := ℕ → ℕ
abbrev Obs := List (ℕ × ℕ)
def fits (f : SeqN) (t : Obs) := ∀ a ∈ t, f a.1 = a.2
def shift (j : SeqN) (t : Obs) : Obs := t.map fun a => (j a.1, a.2)
@[simp] lemma fits_nil (f : SeqN) : fits f [] := by simp [fits]
@[simp] lemma fits_cons (f : SeqN) (a : ℕ × ℕ) (t : Obs) :
    fits f (a :: t) ↔ f a.1 = a.2 ∧ fits f t := by simp [fits]
@[simp] lemma fits_append (f : SeqN) (t u : Obs) :
    fits f (t ++ u) ↔ fits f t ∧ fits f u := by simp [fits, or_imp, forall_and]
@[simp] lemma fits_shift (f j : SeqN) (t : Obs) :
    fits f (shift j t) ↔ fits (fun n => f (j n)) t := by simp only [fits, shift, List.forall_mem_map]

open Primrec
lemma prShift {j : α → SeqN} {t : α → Obs} (hj : Primrec₂ j) (ht : Primrec t) :
    Primrec fun x => shift (j x) (t x) :=
  list_map ht (Primrec₂.mk ((hj.comp fst (fst.comp snd)).pair (snd.comp snd)))

-- A universal real quantifier followed by two finite observation tests.
-- Closing the real parameter gives predicates that can be queried via W.
def PiR (p : α → SeqN → Prop) : Prop :=
  ∃ (δ : Type) (_ : Primcodable δ) (_ : Inhabited δ)
    (u v : α × δ → Obs), Primrec u ∧ Primrec v ∧
    ∀ x f, p x f ↔ ∀ g : SeqN, ∃ w, fits f (u (x,w)) ∧ fits g (v (x,w))

variable {p q : α → SeqN → Prop}
lemma PiR.congr (h : PiR p) (e : ∀ x f, p x f ↔ q x f) : PiR q :=
  (show p = q from funext fun x => funext fun f => propext (e x f)) ▸ h

lemma PiR.pre {d : β → α} (h : PiR p) (hd : Primrec d) :
    PiR fun x f => p (d x) f := by
  obtain ⟨δ,_,_,u,v,U,V,H⟩ := h
  exact ⟨δ, inferInstance, inferInstance, _, _, U.comp ((hd.comp fst).pair snd),
    V.comp ((hd.comp fst).pair snd), fun x => H (d x)⟩

lemma PiR.both (h : PiR p) (k : PiR q) : PiR fun x f => p x f ∧ q x f := by
  obtain ⟨δ,_,_,u,v,U,V,H⟩ := h
  obtain ⟨ε,_,_,a,b,A,B,K⟩ := k
  refine ⟨δ × ε, inferInstance, inferInstance, _, _,
    list_append.comp (U.comp (fst.pair (fst.comp snd))) (A.comp (fst.pair (snd.comp snd))),
    list_append.comp (V.comp (fst.pair (fst.comp snd))) (B.comp (fst.pair (snd.comp snd))), ?_⟩
  intro x f
  simp only [H,K,fits_append]
  exact ⟨fun ⟨l,r⟩ g => by
    obtain ⟨w,l₁,l₂⟩ := l g
    obtain ⟨z,r₁,r₂⟩ := r g
    exact ⟨(w,z),⟨l₁,r₁⟩,l₂,r₂⟩, fun r =>
    ⟨fun g => (r g).elim fun w hw => ⟨w.1,hw.1.1,hw.2.1⟩,
     fun g => (r g).elim fun w hw => ⟨w.2,hw.1.2,hw.2.2⟩⟩⟩

lemma PiR.ex [Inhabited β] {r : α → β → SeqN → Prop}
    (h : PiR fun z : α × β => r z.1 z.2) :
    PiR fun x f => ∃ y, r x y f := by
  obtain ⟨δ,_,_,u,v,U,V,H⟩ := h
  let d : α × β × δ → (α × β) × δ := fun z => ((z.1,z.2.1),z.2.2)
  have D : Primrec d := (fst.pair (fst.comp snd)).pair (snd.comp snd)
  refine ⟨β × δ, inferInstance, inferInstance, _, _, U.comp D,
    prShift (j := fun z => Nat.pair (encode z.2.1))
      (Primrec₂.mk (Primrec₂.natPair.comp (Primrec.encode.comp
        (fst.comp (snd.comp fst))) snd)) (V.comp D), ?_⟩
  intro x f
  constructor
  · rintro ⟨y,hy⟩ g
    obtain ⟨w,hw,hg⟩ := (H (x,y) f).mp hy (fun i => g (Nat.pair (encode y) i))
    exact ⟨(y,w),hw,(fits_shift ..).mpr hg⟩
  · intro k
    by_contra! bad
    have hn : ∀ y, ∃ g : SeqN, ∀ w, ¬ (fits f (u ((x,y),w)) ∧ fits g (v ((x,y),w))) := by
      intro y
      simpa only [not_forall, not_exists] using mt (H (x,y) f).mpr (bad y)
    choose g hg using hn
    obtain ⟨⟨y,w⟩, hw,hv⟩ := k (fun n => g ((decode n.unpair.1).getD default) n.unpair.2)
    apply hg y w
    exact ⟨hw,by simpa [d] using hv⟩

lemma PiR.all [Inhabited β] {r : α → β → SeqN → Prop}
    (h : PiR fun z : α × β => r z.1 z.2) :
    PiR fun x f => ∀ y, r x y f := by
  obtain ⟨δ,_,_,u,v,U,V,H⟩ := h
  let d : α × ℕ × δ → (α × β) × δ :=
    fun z => ((z.1,(decode z.2.1).getD default),z.2.2)
  have D : Primrec d := (fst.pair (option_getD_default.comp
    (Primrec.decode.comp (fst.comp snd)))).pair (snd.comp snd)
  refine ⟨ℕ × δ, inferInstance, inferInstance, _, _, U.comp D,
    list_cons.comp ((const 0).pair (fst.comp snd))
      (prShift (j := fun _ => Nat.succ) (Primrec₂.mk (succ.comp snd)) (V.comp D)), ?_⟩
  intro x f
  constructor
  · intro k g
    obtain ⟨w,hw,hg⟩ := (H (x,(decode (g 0)).getD default) f).mp (k _) (fun i => g i.succ)
    exact ⟨(g 0,w),hw,(fits_cons ..).mpr ⟨rfl,(fits_shift ..).mpr hg⟩⟩
  · intro k y
    apply (H (x,y) f).mpr
    intro g
    obtain ⟨⟨n,w⟩,hw,hv⟩ := k (Nat.casesOn · (encode y) g)
    obtain ⟨e,hg⟩ := (fits_cons ..).mp hv
    change encode y = n at e
    subst n
    exact ⟨w,by simpa [d] using hw,by simpa [d] using hg⟩

lemma PiR.alt (h : PiR p) (k : PiR q) : PiR fun x f => p x f ∨ q x f := by
  obtain ⟨δ,_,_,u,v,U,V,H⟩ := h
  obtain ⟨ε,_,_,a,b,A,B,K⟩ := k
  have t : PiR fun z : α × Bool => if z.2 then p z.1 else q z.1 := by
    refine ⟨δ × ε, inferInstance, inferInstance, _, _,
      Primrec.cond (snd.comp fst) (U.comp ((fst.comp fst).pair (fst.comp snd)))
        (A.comp ((fst.comp fst).pair (snd.comp snd))),
      Primrec.cond (snd.comp fst) (V.comp ((fst.comp fst).pair (fst.comp snd)))
        (B.comp ((fst.comp fst).pair (snd.comp snd))), ?_⟩
    rintro ⟨x, _|_⟩ f <;> simp [H,K]
  exact (PiR.ex (r := fun x (b : Bool) => if b then p x else q x) t).congr
    fun x f => by simp [or_comm]

lemma PiR.atom {r : α → Prop} (h : PrimrecPred r) : PiR fun x _ => r x := by
  refine ⟨ℕ, inferInstance, inferInstance, _, _,
    Primrec.ite (h.comp fst) (const []) (const [(0,0),(0,1)]), const [], ?_⟩
  intro x f
  by_cases e : r x <;> simp [e]
  omega

lemma PiR.query {i j : α → ℕ} (hi : Primrec i) (hj : Primrec j) :
    PiR fun x f => f (i x) = j x := by
  refine ⟨ℕ, inferInstance, inferInstance, _, _,
    list_cons.comp ((hi.comp fst).pair (hj.comp fst)) (const []), const [], ?_⟩
  simp

def Co (p : α → Prop) := PiR (fun x _ => p x)

lemma PiR.close (h : PiR p) : Co fun x => ∀ f, p x f := by
  obtain ⟨δ,_,_,u,v,U,V,H⟩ := h
  refine ⟨δ, inferInstance, inferInstance, _, _, const [],
    list_append.comp
      (prShift (j := fun _ => Nat.pair 0) (Primrec₂.mk (Primrec₂.natPair.comp (const 0) snd)) U)
      (prShift (j := fun _ => Nat.pair 1) (Primrec₂.mk (Primrec₂.natPair.comp (const 1) snd)) V), ?_⟩
  intro x _
  simp only [H,fits_nil,true_and,fits_append,fits_shift]
  refine ⟨fun k g => k _ _, fun k f g => ?_⟩
  simpa using k (fun n => if n.unpair.1 = 0 then f n.unpair.2 else g n.unpair.2)

def unpack (α : Type) [Primcodable α] [Inhabited α] (n : ℕ) : α :=
  (decode n).getD default
lemma up (α : Type) [Primcodable α] [Inhabited α] : Primrec (unpack α) :=
  option_getD_default.comp Primrec.decode
@[simp] lemma up_enc [Inhabited α] (x : α) : unpack α (encode x) = x := by
  simp [unpack]

lemma compile [Inhabited α] [Inhabited β] {r : α × β → Prop} (h : PrimrecPred r) :
    ∃ e, ∀ x : α, stops e (encode x) ↔ ∃ w, r (x,w) := by
  let P (n w : ℕ) := r (unpack α n,unpack β w)
  have H : PrimrecPred (fun z : ℕ × ℕ => P z.1 z.2) :=
    h.comp (((up α).comp fst).pair ((up β).comp snd))
  have R : Partrec (fun n => Nat.rfind (fun w => Part.some (decide (P n w)))) :=
    Partrec.rfind H.decide.to_comp.partrec
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp R)
  refine ⟨encode c,fun x => ?_⟩
  unfold stops
  rw [Denumerable.ofNat_encode,hc]
  refine Nat.rfind_dom.trans ?_
  constructor
  · rintro ⟨n, hn,_⟩
    exact ⟨unpack β n,by simpa [P] using (Part.mem_some_iff.mp hn)⟩
  · rintro ⟨w,hw⟩
    refine ⟨encode w, Part.mem_some_iff.mpr ?_, fun {_} _ => trivial⟩
    simp [P,hw]

def seg (f : SeqN) (k : ℕ) := (List.range k).map f
def seen (t : Obs) (l : List ℕ) := ∀ a ∈ t, l[a.1]? = some a.2

lemma seenPR : PrimrecRel seen := by
  apply PrimrecRel.forall_mem_list
  exact Primrec.eq.comp (list_getElem?.comp snd (fst.comp fst)) (option_some.comp (snd.comp fst))

lemma seen_iff (f : SeqN) (t : Obs) : (∃ k, seen t (seg f k)) ↔ fits f t := by
  constructor
  · rintro ⟨k,h⟩ a ha
    have e := h a ha
    rw [seg,List.getElem?_map] at e
    by_cases b : a.1 < k
    · simpa [List.getElem?_range b] using e
    · simp [List.getElem?_eq_none (show (List.range k).length ≤ a.1 by simpa using Nat.le_of_not_lt b)] at e
  · intro h
    suffices ∃ k, ∀ a ∈ t, a.1 < k by
      obtain ⟨k,hk⟩ := this
      exact ⟨k,fun a ha => by simp [seg,List.getElem?_range (hk a ha),h a ha]⟩
    clear h
    induction t with
    | nil => exact ⟨0,by simp⟩
    | cons a t ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨max (a.1+1) k,by simp only [List.forall_mem_cons]; exact
        ⟨Nat.le_max_left ..,fun b hb => Nat.lt_of_lt_of_le (hk b hb) (Nat.le_max_right ..)⟩⟩

lemma Co.index [Inhabited α] {r : α → Prop} (h : Co r) :
    ∃ e, ∀ x, r x ↔ W (special e (encode x)) := by
  obtain ⟨δ,_,_,u,v,U,V,H⟩ := h
  have Z : PrimrecPred (fun a : ℕ × ℕ => (0 : ℕ) = a.2) :=
    Primrec.eq.comp (const 0) snd
  let R (z : (α × List ℕ) × δ) :=
    fits (fun _ => 0) (u (z.1.1,z.2)) ∧ seen (v (z.1.1,z.2)) z.1.2
  have hR : PrimrecPred R :=
    (Z.forall_mem_list.comp (U.comp ((fst.comp fst).pair snd))).and
    (seenPR.comp (V.comp ((fst.comp fst).pair snd)) (snd.comp fst))
  obtain ⟨e,he⟩ := compile hR
  refine ⟨e,fun x => ?_⟩
  refine (H x (fun _ => 0)).trans ?_
  unfold W
  apply forall_congr'
  intro g
  have E (k : ℕ) : stops (special e (encode x)) (encode (seg g k)) ↔
      ∃ w, R ((x,seg g k),w) := by
    rw [← he]
    simp [stops,special,Code.eval_curry,encode_prod_val]
  change _ ↔ ∃ k, stops _ (encode (seg g k))
  simp only [E,R,← seen_iff g (v _)]
  exact ⟨fun ⟨w,h₁,k,h₂⟩ => ⟨k,w,h₁,h₂⟩,fun ⟨k,w,h₁,h₂⟩ => ⟨w,h₁,k,h₂⟩⟩


lemma PiR.negQuery {i j : α → ℕ} (hi : Primrec i) (hj : Primrec j) :
    PiR fun x f => f (i x) ≠ j x := by
  have h : PiR (fun x f => ∃ n, f (i x) = n ∧ ¬ n = j x) := by
    apply PiR.ex
    exact (PiR.query (hi.comp fst) snd).both (PiR.atom (Primrec.eq.comp snd (hj.comp fst)).not)
  exact h.congr fun _ _ => by simp

def haltAt (e n k : ℕ) := (Code.evaln k (Denumerable.ofNat Code e) n).isSome = true
lemma halts (e n : ℕ) : stops e n ↔ ∃ k, haltAt e n k := by
  simp only [stops, Part.dom_iff_mem,Code.evaln_complete,haltAt,Option.isSome_iff_exists]
  exact exists_comm
lemma prH {e n k : α → ℕ} (a : Primrec e) (b : Primrec n) (c : Primrec k) :
    PrimrecPred fun x => haltAt (e x) (n x) (k x) :=
  Primrec.eq.comp (option_isSome.comp (Code.primrec_evaln.comp
    ((c.pair ((Primrec.ofNat Code).comp a)).pair b))) (const true)

lemma yes {e n : α → ℕ} (a : Primrec e) (b : Primrec n) :
    PiR fun x _ => stops (e x) (n x) := by
  simp only [halts]
  apply PiR.ex
  exact PiR.atom (prH (a.comp fst) (b.comp fst) snd)
lemma no {e n : α → ℕ} (a : Primrec e) (b : Primrec n) :
    PiR fun x _ => ¬ stops (e x) (n x) := by
  simp only [halts,not_exists]
  apply PiR.all
  exact PiR.atom (prH (a.comp fst) (b.comp fst) snd).not

lemma specialPR {e n : α → ℕ} (a : Primrec e) (b : Primrec n) :
    Primrec fun x => special (e x) (n x) :=
  Primrec.encode.comp (Code.primrec₂_curry.comp ((Primrec.ofNat Code).comp a) b)

lemma seg_eq (f : SeqN) (l : List ℕ) :
    (∀ i y, ¬ l[i]? = some y ∨ f i = y) ↔ l = seg f l.length := by
  constructor
  · intro h
    apply List.ext_getElem?; intro i
    by_cases b : i < l.length
    · have e := (h i l[i]).resolve_left (not_not.mpr (List.getElem?_eq_getElem b))
      simp [seg,e,b]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt b),List.getElem?_eq_none (by simpa [seg] using Nat.le_of_not_lt b)]
  · intro h i y
    apply or_iff_not_imp_left.mpr
    intro he
    have e := not_not.mp he
    unfold seg at h
    rw [h,List.getElem?_map] at e
    by_cases b : i < l.length
    · simpa [List.getElem?_range b] using e
    · simp [List.getElem?_eq_none (show (List.range l.length).length ≤ i by simpa using Nat.le_of_not_lt b)] at e

lemma coW : Co W := by
  have k : PiR fun e f => ∃ l : List ℕ, stops e (encode l) ∧
      ∀ i y, ¬ l[i]? = some y ∨ f i = y := by
    apply PiR.ex
    apply PiR.both (yes fst (Primrec.encode.comp snd))
    apply PiR.all
    apply PiR.all
    exact (PiR.atom (Primrec.eq.comp
      (list_getElem?.comp (snd.comp (fst.comp fst)) (snd.comp fst)) (option_some.comp snd)).not).alt
      (PiR.query (snd.comp fst) snd)
  apply PiR.close
  apply k.congr
  intro e f
  simp only [seg_eq]
  exact ⟨fun ⟨l,hl,he⟩ => ⟨l.length,by change stops e (encode (seg f _)); rwa [← he]⟩,
    fun ⟨n,h⟩ => ⟨seg f n,h,by simp [seg]⟩⟩


-- Compare two open covers by a game. The two possible winning
-- certificates exclude each other even for invalid bit graph indices.
abbrev Pos := List ℕ × List ℕ
def nxt (t : Pos) (i j : ℕ) : Pos := (t.1 ++ [i], t.2 ++ [j])
def turn (b : Bool) (P : ℕ → ℕ → Prop) : Prop :=
  if b then ∃ j, ∀ i, P i j else ∀ i, ∃ j, P i j
def step (b : Bool) (a c : ℕ) (R : Pos → Prop) (t : Pos) : Prop :=
  ¬ stops c (encode t.2) ∧ (stops a (encode t.1) ∨ turn b (fun i j => R (nxt t i j)))
def win (b : Bool) (a c : ℕ) (t : Pos) :=
  ∀ R : Pos → Prop, (∀ s, step b a c R s → R s) → R t

lemma step_mono {b a c t} {R S : Pos → Prop} (h : ∀ s, R s → S s) :
    step b a c R t → step b a c S t := by
  rintro ⟨u,v|v⟩
  · exact ⟨u,.inl v⟩
  refine ⟨u,.inr ?_⟩
  cases b
  · exact fun j => (v j).imp fun _ => h _
  · exact v.imp fun _ k j => h _ (k j)

lemma win_iff {b a c t} : win b a c t ↔ step b a c (win b a c) t := by
  have close : ∀ t, step b a c (win b a c) t → win b a c t :=
    fun s u R k => k s (step_mono (fun _ h => h R k) u)
  exact ⟨fun h => h _ (fun _ => step_mono close), close t⟩

lemma exclusive {a c t} (h : win true a c t) : ¬ win false c a t.swap := by
  apply h (fun s => ¬ win false c a s.swap)
  intro s l r
  obtain ⟨u,v⟩ := win_iff.mp r
  obtain ⟨i,hi⟩ := l.2.resolve_left u
  obtain ⟨j,hj⟩ := (v.resolve_left l.1) i
  exact hi j hj

lemma sole {a c} (b : Bool) (ha : W a) (hc : ¬ W c) : win b a c ([],[]) := by
  unfold W at hc
  push Not at hc
  obtain ⟨g,hg⟩ := hc
  let Bad (l : List ℕ) := ¬ win b a c (l,seg g l.length)
  have succBad : ∀ l, Bad l → ∃ i, Bad (l ++ [i]) := by
    intro l hl
    by_contra! hn
    apply hl
    apply win_iff.mpr
    refine ⟨hg _,.inr ?_⟩
    have m (i : ℕ) : win b a c (nxt (l,seg g l.length) i (g l.length)) := by
      have u := not_not.mp (show ¬ ¬ win b a c (l ++ [i],seg g (l ++ [i]).length) from hn i)
      simpa [nxt,seg,List.range_succ] using u
    cases b
    · exact fun i => ⟨_,m i⟩
    · exact ⟨_,m⟩
  have k : ∀ l, ∃ i, Bad l → Bad (l ++ [i]) := by
    intro l
    by_cases h : Bad l
    · exact (succBad l h).imp fun _ hi _ => hi
    exact ⟨0,fun h' => (h h').elim⟩
  choose d hd using k
  let L : ℕ → List ℕ := Nat.rec (motive := fun _ => List ℕ) ([] : List ℕ) (fun _ l => l ++ [d l])
  let f := fun n => d (L n)
  have E (n : ℕ) : seg f n = L n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [seg,List.range_succ,List.map_append]
      change seg f n ++ [d (L n)] = _
      rw [ih]
  by_contra h
  have B (n : ℕ) : Bad (L n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact hd _ ih
  obtain ⟨n,hn⟩ := ha f
  apply B n
  exact win_iff.mpr ⟨hg _,.inl (by rw [← E]; exact hn)⟩

lemma winForm (b : Bool) (a c : ℕ) (t : Pos) :
    win b a c t ↔ ∀ f : SeqN, f (encode t) = 0 ∨
       ∃ s, f (encode s) ≠ 0 ∧ step b a c (fun y => f (encode y) = 0) s := by
  constructor
  · intro h f
    by_contra! e
    apply e.1
    apply h (fun y => f (encode y) = 0)
    intro s hs
    by_contra hn
    exact e.2 s hn hs
  · intro h R k
    let f := fun n => if R (unpack Pos n) then 0 else 1
    have eq (s : Pos) : f (encode s) = 0 ↔ R s := by simp [f]
    rcases h f with e|⟨s,ne,hs⟩
    · exact (eq t).mp e
    exact (ne ((eq s).mpr (k s (step_mono (fun y => (eq y).mp) hs)))).elim

lemma nxtPR {t : α → Pos} {i j : α → ℕ} (ht : Primrec t) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => nxt (t x) (i x) (j x) :=
  (list_concat.comp (fst.comp ht) hi).pair (list_concat.comp (snd.comp ht) hj)

lemma coWin (b : Bool) {a c : α → ℕ} (ha : Primrec a) (hc : Primrec c) :
    Co fun x => win b (a x) (c x) ([],[]) := by
  simp only [winForm]
  apply PiR.close
  apply PiR.alt (PiR.query (const _) (const _))
  apply PiR.ex
  apply PiR.both (PiR.negQuery (Primrec.encode.comp snd) (const _))
  unfold step
  apply PiR.both (no (hc.comp fst) (Primrec.encode.comp (snd.comp snd)))
  apply PiR.alt (yes (ha.comp fst) (Primrec.encode.comp (fst.comp snd)))
  cases b <;> simp only [turn,Bool.false_eq_true,if_false,if_true]
  · apply PiR.all
    apply PiR.ex
    exact PiR.query (Primrec.encode.comp (nxtPR (snd.comp (fst.comp fst)) (snd.comp fst) snd)) (const _)
  · apply PiR.ex
    apply PiR.all
    exact PiR.query (Primrec.encode.comp (nxtPR (snd.comp (fst.comp fst)) snd (snd.comp fst))) (const _)

def bit (e i : ℕ) (b : Bool) :=
  win b (special e (encode (i,b))) (special e (encode (i,!b))) ([],[])
lemma uniqueBit {e i b d} (h : bit e i b) (k : bit e i d) : b = d := by
  cases b <;> cases d
  · rfl
  · exact (exclusive k h).elim
  · exact (exclusive h k).elim
  · rfl

lemma bitPR {e i : α → ℕ} {b : α → Bool} (E : Primrec e) (I : Primrec i) (B : Primrec b) :
    PiR fun x _ => bit (e x) (i x) (b x) := by
  have H (d : Bool) : PiR fun x : α => fun _ => bit (e x) (i x) d :=
    coWin d (specialPR E (Primrec.encode.comp (I.pair (const d))))
      (specialPR E (Primrec.encode.comp (I.pair (const (!d)))))
  exact (((PiR.atom (Primrec.eq.comp B (const true))).both (H true)).alt
    ((PiR.atom (Primrec.eq.comp B (const false))).both (H false))).congr
      fun x _ => by cases b x <;> simp


-- A rule fixes a single bit, a zero tail on a W row, or a column
-- given by a single-valued bit graph. Every constraint is cellwise.
abbrev Rule := Cell × Bool × Bool × ℕ
abbrev Cond := List Rule
abbrev Trace := List (Cell × Bool)
def single (x : Cell) (b : Bool) : Rule := (x,false,b,0)
def row (s : Bool) (n k : ℕ) : Rule := ((s,true,n,k),true,false,0)
def col (s : Bool) (n e : ℕ) : Rule := ((s,false,n,0),true,false,e)

def hits (r : Rule) (x : Cell) : Prop :=
  (r.2.1 = false ∧ r.1 = x) ∨
  (r.2.1 = true ∧ r.1.1 = x.1 ∧ r.1.2.1 = x.2.1 ∧
    r.1.2.2.1 = x.2.2.1 ∧ r.1.2.2.2 ≤ x.2.2.2)

def ask (r : Rule) (x : Cell) (b : Bool) :=
  (r.2.1 = false ∧ r.2.2.1 = b) ∨
  (r.2.1 = true ∧ ((x.2.1 = true ∧ W x.2.2.1 ∧ b = false) ∨
    (x.2.1 = false ∧ bit r.2.2.2 x.2.2.2 b)))

lemma only {r x b d} (h : ask r x b) (k : ask r x d) : b = d := by
  unfold ask at *
  rcases h with ⟨_,h⟩|⟨_,⟨_,_,h⟩|⟨_,h⟩⟩ <;>
    rcases k with ⟨_,k⟩|⟨_,⟨_,_,k⟩|⟨_,k⟩⟩ <;> first | exact uniqueBit h k | grind

def allow (p : Cond) (x : Cell) (b : Bool) :=
  ∀ r, ¬ r ∈ p ∨ ¬ hits r x ∨ ask r x b
def good (p : Cond) := ∀ x, ∃ b, allow p x b
def bans (p : Cond) (x : Cell) (b : Bool) :=
  ∃ r, r ∈ p ∧ hits r x ∧ ask r x (!b)
def incl (p q : Cond) := ∀ r ∈ p, r ∈ q
def pins (t : Trace) := t.map fun a => single a.1 a.2
def add (p : Cond) (t : Trace) := pins t ++ p

lemma memPR {l : α → List β} {v : α → β} (L : Primrec l) (V : Primrec v) :
    PrimrecPred fun x => v x ∈ l x := by
  exact (Primrec.eq.exists_mem_list.comp L V).of_eq fun x => by simp
lemma hitsPR {r : α → Rule} {x : α → Cell} (R : Primrec r) (X : Primrec x) :
    PrimrecPred fun z => hits (r z) (x z) :=
  ((Primrec.eq.comp (fst.comp (snd.comp R)) (Primrec.const false)).and
    (Primrec.eq.comp (fst.comp R) X)).or
    ((Primrec.eq.comp (fst.comp (snd.comp R)) (const true)).and
    ((Primrec.eq.comp (fst.comp (fst.comp R)) (fst.comp X)).and
    ((Primrec.eq.comp (fst.comp (snd.comp (fst.comp R))) (fst.comp (snd.comp X))).and
    ((Primrec.eq.comp (fst.comp (snd.comp (snd.comp (fst.comp R)))) (fst.comp (snd.comp (snd.comp X)))).and
    (nat_le.comp (snd.comp (snd.comp (snd.comp (fst.comp R)))) (snd.comp (snd.comp (snd.comp X))))))))
lemma askPR {r : α → Rule} {x : α → Cell} {b : α → Bool} (R : Primrec r) (X : Primrec x)
    (B : Primrec b) : PiR fun z _ => ask (r z) (x z) (b z) := by
  unfold ask
  apply PiR.alt (PiR.atom ((Primrec.eq.comp (fst.comp (snd.comp R)) (const _)).and
    (Primrec.eq.comp (fst.comp (snd.comp (snd.comp R))) B)))
  apply PiR.both (PiR.atom (Primrec.eq.comp (fst.comp (snd.comp R)) (const _)))
  apply PiR.alt
  · apply PiR.both (PiR.atom (Primrec.eq.comp (fst.comp (snd.comp X)) (const _)))
    exact (PiR.pre coW (fst.comp (snd.comp (snd.comp X)))).both (PiR.atom (Primrec.eq.comp B (const _)))
  · apply PiR.both (PiR.atom (Primrec.eq.comp (fst.comp (snd.comp X)) (const _)))
    exact bitPR (snd.comp (snd.comp (snd.comp R))) (snd.comp (snd.comp (snd.comp X))) B

lemma goodPR : Co good := by
  unfold Co good allow
  apply PiR.all
  apply PiR.ex
  apply PiR.all
  apply PiR.alt (PiR.atom (memPR (fst.comp (fst.comp fst)) snd).not)
  apply PiR.alt (PiR.atom (hitsPR snd (snd.comp (fst.comp fst))).not)
  exact askPR snd (snd.comp (fst.comp fst)) (snd.comp fst)

lemma bansPR {p : α → Cond} {x : α → Cell} {b : α → Bool} (P : Primrec p) (X : Primrec x)
    (B : Primrec b) : PiR fun z _ => bans (p z) (x z) (b z) := by
  unfold bans
  apply PiR.ex
  apply PiR.both (PiR.atom (memPR (P.comp fst) snd))
  apply PiR.both (PiR.atom (hitsPR snd (X.comp fst)))
  exact askPR snd (X.comp fst) (Primrec.not.comp (B.comp fst))

lemma inclPR {p q : α → Cond} (P : Primrec p) (Q : Primrec q) :
    PiR fun z _ => incl (p z) (q z) := by
  simp only [incl,imp_iff_not_or]
  apply PiR.all
  exact PiR.atom ((memPR (P.comp fst) snd).not.or (memPR (Q.comp fst) snd))

lemma addPR {p : α → Cond} {t : α → Trace} (P : Primrec p) (T : Primrec t) :
    Primrec fun z => add (p z) (t z) :=
  list_append.comp (list_map T (g := fun _ (a : Cell × Bool) => single a.1 a.2)
    (Primrec₂.mk ((fst.comp snd).pair ((Primrec.const false).pair ((snd.comp snd).pair (const 0)))))) P

variable {p q : Cond} {x : Cell} {b : Bool} {G : Tape} {t : Trace}
def models (G : Tape) (p : Cond) := ∀ x, allow p x (G x)
lemma allow_iff : allow p x b ↔ ∀ r ∈ p, hits r x → ask r x b := by
  simp only [allow,imp_iff_not_or]
lemma allow.mono (h : allow q x b) (i : incl p q) : allow p x b :=
  allow_iff.mpr fun r hr => allow_iff.mp h r (i r hr)
lemma models.mono (h : models G q) (i : incl p q) : models G p :=
  fun x => (h x).mono i
lemma models.good (h : models G p) : good p := fun x => ⟨_,h x⟩
lemma good.model (h : good p) : ∃ G, models G p := Classical.axiomOfChoice h
lemma extendsAdd (p : Cond) (t : Trace) : incl p (add p t) :=
  fun _ h => List.mem_append_right _ h

lemma addAllow : allow (add p t) x b ↔ allow p x b ∧ ∀ a ∈ t, a.1 = x → a.2 = b := by
  simp only [allow_iff,add,pins,List.forall_mem_append,List.forall_mem_map,single]
  rw [and_comm]
  simp [hits,ask]
lemma addModel : models G (add p t) ↔ models G p ∧ agrees G t := by
  simp only [models,addAllow,forall_and,agrees]
  exact and_congr_right fun _ => ⟨fun h a ha => (h _ a ha rfl).symm,
    fun h _ a ha e => e ▸ (h a ha).symm⟩

def miss (p : Cond) (t : Trace) :=
  ∃ x, bans (add p t) x true ∧ bans (add p t) x false

lemma notBans (h : allow p x b) : ¬ bans p x b := by
  rintro ⟨r,hr,e,k⟩
  have l := only (allow_iff.mp h _ hr e) k
  cases b <;> contradiction

lemma miss_iff (h : good p) : miss p t ↔ ¬ good (add p t) := by
  constructor
  · rintro ⟨x,a,c⟩ k
    obtain ⟨b,hb⟩ := k x
    cases b
    · exact notBans hb c
    · exact notBans hb a
  · intro k
    unfold good at k
    push Not at k
    obtain ⟨x,hx⟩ := k
    have u (b : Bool) : bans (add p t) x b := by
      have m := mt addAllow.mpr (hx b)
      by_cases a : allow p x b
      · have d := not_and.mp m a
        push Not at d
        obtain ⟨y,hy,e,ne⟩ := d
        have eq : y.2 = !b := by cases b <;> simp at ne ⊢ <;> assumption
        exact ⟨single y.1 y.2,List.mem_append_left _ (List.mem_map.mpr ⟨y,hy,rfl⟩),
          by simp [single,hits,e],by simp [single,ask,eq]⟩
      · obtain ⟨d,hd⟩ := h x
        have eq : d = !b := by cases b <;> cases d <;> first | rfl | exact (a hd).elim
        have l := mt allow_iff.mpr a
        push Not at l
        obtain ⟨r,hr,e,_⟩ := l
        exact ⟨r,extendsAdd p t r hr,e,eq ▸ allow_iff.mp hd _ hr e⟩
    exact ⟨x,u _,u _⟩


abbrev Strip := List (Addr × Bool)
def liftT (s : Bool) (t : Strip) : Trace := t.map fun a => ((s,a.1),a.2)
lemma liftPR (s : Bool) {t : α → Strip} (T : Primrec t) : Primrec fun x => liftT s (t x) :=
  list_map T (g := fun _ (a : Addr × Bool) => ((s,a.1),a.2))
    (Primrec₂.mk (((Primrec.const s).pair (fst.comp snd)).pair (snd.comp snd)))
lemma liftAgree {G : Tape} {s : Bool} {t : Strip} :
    agrees G (liftT s t) ↔ agrees (side G s) t := by
  simp only [agrees,liftT,List.forall_mem_map,side]

def block (p : Cond) (e : ℕ) :=
  ∃ m : ℕ, ∀ t : Trace, ¬ stops e (encode (m,t)) ∨ miss p t
def see (p : Cond) (e m : ℕ) :=
  ∃ t : Trace, stops e (encode (m,t)) ∧ incl (pins t) p
def clash (p : Cond) (e d : ℕ) :=
  ∃ (n : ℕ) (b : Bool) (t u : Strip),
    stops e (encode (n,b,t)) ∧ stops d (encode (n,!b,u)) ∧
    incl (pins (liftT false t ++ liftT true u)) p
def cap (p : Cond) (s : Bool) (n : ℕ) := ∃ k, row s n k ∈ p
def tall (p : Cond) (s : Bool) (n k : ℕ) :=
  ∃ m, k ≤ m ∧ single (s,true,n,m) true ∈ p
def put (p : Cond) (s : Bool) (e : ℕ) := ∃ n, col s n e ∈ p

lemma blockPR : Co fun z : Cond × ℕ => block z.1 z.2 := by
  unfold Co block miss
  apply PiR.ex
  apply PiR.all
  apply PiR.alt (no (snd.comp (fst.comp fst)) (Primrec.encode.comp ((snd.comp fst).pair snd)))
  apply PiR.ex
  apply PiR.both <;> exact bansPR (addPR (fst.comp (fst.comp (fst.comp fst))) (snd.comp fst)) snd (const _)

lemma pinsPR {t : α → Trace} (T : Primrec t) : Primrec fun x => pins (t x) :=
  list_map T (g := fun _ (a : Cell × Bool) => single a.1 a.2)
    (Primrec₂.mk ((fst.comp snd).pair ((Primrec.const false).pair ((snd.comp snd).pair (const 0)))))

lemma seePR : Co fun z : Cond × ℕ × ℕ => see z.1 z.2.1 z.2.2 := by
  unfold Co see
  apply PiR.ex
  exact (yes (fst.comp (snd.comp fst))
    (Primrec.encode.comp ((snd.comp (snd.comp fst)).pair snd))).both
    (inclPR (pinsPR snd) (fst.comp fst))

set_option maxHeartbeats 800000 in
lemma clashPR : Co fun z : Cond × ℕ × ℕ => clash z.1 z.2.1 z.2.2 := by
  unfold Co clash
  apply PiR.ex
  apply PiR.ex
  apply PiR.ex
  apply PiR.ex
  apply PiR.both
  · exact yes (fst.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))
      (Primrec.encode.comp ((snd.comp (fst.comp (fst.comp fst))).pair
        ((snd.comp (fst.comp fst)).pair (snd.comp fst))))
  apply PiR.both
  · exact yes (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))
      (Primrec.encode.comp ((snd.comp (fst.comp (fst.comp fst))).pair
        ((Primrec.not.comp (snd.comp (fst.comp fst))).pair snd)))
  exact inclPR (pinsPR (list_append.comp (liftPR false (snd.comp fst)) (liftPR true snd)))
    (fst.comp (fst.comp (fst.comp (fst.comp fst))))

lemma capPR : Co fun z : Cond × Bool × ℕ => cap z.1 z.2.1 z.2.2 := by
  unfold Co cap
  apply PiR.ex
  apply PiR.atom
  apply memPR (fst.comp fst)
  exact ((fst.comp (snd.comp fst)).pair ((Primrec.const true).pair
    ((snd.comp (snd.comp fst)).pair snd))).pair (const _)
lemma tallPR : Co fun z : Cond × Bool × ℕ × ℕ => tall z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  unfold Co tall
  apply PiR.ex
  apply PiR.both (PiR.atom (nat_le.comp (snd.comp (snd.comp (snd.comp fst))) snd))
  apply PiR.atom
  apply memPR (fst.comp fst)
  exact ((fst.comp (snd.comp fst)).pair ((Primrec.const true).pair
    ((fst.comp (snd.comp (snd.comp fst))).pair snd))).pair (const _)
lemma putPR : Co fun z : Cond × Bool × ℕ => put z.1 z.2.1 z.2.2 := by
  unfold Co put
  apply PiR.ex
  apply PiR.atom
  apply memPR (fst.comp fst)
  exact ((fst.comp (snd.comp fst)).pair ((Primrec.const false).pair
    (snd.pair (const 0)))).pair ((Primrec.const true).pair
    ((Primrec.const false).pair (snd.comp (snd.comp fst))))

abbrev Job := ℕ × Bool × ℕ × ℕ
def req (p : Cond) (j : Job) :=
  (j.1 = 0 ∧ block p j.2.2.1) ∨
  (j.1 = 1 ∧ see p j.2.2.1 j.2.2.2.unpair.1) ∨
  (j.1 = 2 ∧ clash p j.2.2.1 j.2.2.2) ∨
  (j.1 = 3 ∧ cap p j.2.1 j.2.2.1) ∨
  (j.1 = 4 ∧ tall p j.2.1 j.2.2.1 j.2.2.2) ∨
  (j.1 = 5 ∧ put p j.2.1 j.2.2.1)
lemma reqPR : Co fun z : Cond × Job => req z.1 z.2 := by
  unfold Co req
  apply PiR.alt
  · exact (PiR.atom (Primrec.eq.comp (fst.comp snd) (const _))).both
      (PiR.pre blockPR (fst.pair (fst.comp (snd.comp (snd.comp snd)))))
  apply PiR.alt
  · exact (PiR.atom (Primrec.eq.comp (fst.comp snd) (const _))).both
      (PiR.pre seePR (fst.pair ((fst.comp (snd.comp (snd.comp snd))).pair
        (fst.comp (unpair.comp (snd.comp (snd.comp (snd.comp snd))))))))
  apply PiR.alt
  · exact (PiR.atom (Primrec.eq.comp (fst.comp snd) (const _))).both
      (PiR.pre clashPR (fst.pair (snd.comp (snd.comp snd))))
  apply PiR.alt
  · exact (PiR.atom (Primrec.eq.comp (fst.comp snd) (const _))).both
      (PiR.pre capPR (fst.pair ((fst.comp (snd.comp snd)).pair (fst.comp (snd.comp (snd.comp snd))))))
  apply PiR.alt
  · exact (PiR.atom (Primrec.eq.comp (fst.comp snd) (const _))).both
      (PiR.pre tallPR (fst.pair (snd.comp snd)))
  exact (PiR.atom (Primrec.eq.comp (fst.comp snd) (const _))).both
    (PiR.pre putPR (fst.pair ((fst.comp (snd.comp snd)).pair (fst.comp (snd.comp (snd.comp snd))))))


def Rel (f : ℕ → ℕ) := Nat.RecursiveIn {numbers W} (fun n => Part.some (f n))
lemma relPr {f : ℕ → ℕ} (h : Primrec f) : Rel f :=
  (Primrec.nat_iff.mp h).recursiveIn
lemma Rel.comp {f g} (h : Rel f) (k : Rel g) : Rel fun n => f (g n) :=
  (Nat.RecursiveIn.comp h k).of_eq fun n => by simp [Part.bind_eq_bind]
lemma Rel.join {f g} (h : Rel f) (k : Rel g) : Rel fun n => Nat.pair (f n) (g n) :=
  (Nat.RecursiveIn.pair h k).of_eq fun n => by simp [seq_eq_bind_map, Part.bind_eq_bind]
def flag (P : Prop) : ℕ := if P then 1 else 0
lemma relSearch {P : ℕ → ℕ → Prop} (h : ∀ a, ∃ n, P a n)
    (k : Rel fun z => flag (¬ P z.unpair.1 z.unpair.2)) :
    ∃ f, Rel f ∧ ∀ a, P a (f a) := by
  let F (a : ℕ) := Nat.rfind fun n => Part.some (decide (P a n))
  have D (a : ℕ) : (F a).Dom := by
    obtain ⟨n,hn⟩ := h a
    exact Nat.rfind_dom.mpr ⟨n, by simp [hn], fun {_} _ => trivial⟩
  refine ⟨fun a => (F a).get (D a), ?_, fun a => ?_⟩
  · apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.rfind k)
    intro a
    have E : (fun n => (fun m => decide (m = 0)) <$>
        Part.some (flag (¬ P (Nat.pair a n).unpair.1 (Nat.pair a n).unpair.2))) =
        (fun n => Part.some (decide (P a n))) := by
      funext n
      by_cases hn : P a n <;> simp [flag,hn]
    rw [E]
    exact Part.get_mem (D a)
  · simpa using Nat.rfind_spec (Part.get_mem (D a))

def iter (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => f (Nat.pair n (iter f a n))

lemma relIter {f} (h : Rel f) (a : ℕ) : Rel (iter f a) := by
  have u := Nat.RecursiveIn.prec (relPr (const a)) (h.comp (relPr (snd.comp unpair)))
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp u
    (relPr (Primrec₂.natPair.comp (const 0) Primrec.id)))
  intro n
  simp only [Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair,id_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [iter,ih,Part.bind_eq_bind]

lemma Co.rel {P : ℕ → Prop} (h : Co P) : Rel fun n => flag (P n) := by
  obtain ⟨e,H⟩ := Co.index h
  have w : Rel fun n => flag (W n) := Nat.RecursiveIn.oracle (numbers W) (by simp)
  simp_rw [H]
  exact w.comp (relPr (specialPR (const e) Primrec.encode))

lemma joint {p q : α → Cond} {j : α → Job} (P : Primrec p) (Q : Primrec q) (J : Primrec j) :
    Co fun z => good (q z) ∧ incl (p z) (q z) ∧ req (q z) (j z) :=
  (PiR.pre goodPR Q).both ((inclPR P Q).both (PiR.pre reqPR (Q.pair J)))
-- Each stage asks W both whether an extension exists and whether
-- a candidate is one. When none exists the old condition is retained.
def selectQ (a n : ℕ) := good (unpack Cond n) ∧
  incl (unpack Cond a.unpair.2) (unpack Cond n) ∧
  req (unpack Cond n) (unpack Job a.unpair.1.unpair.1)
lemma selectPR : Co fun z : ℕ × ℕ => selectQ z.1 z.2 := by
  unfold Co selectQ
  have N : Primrec fun z : ℕ × ℕ => unpack Cond z.2 := (up Cond).comp snd
  have M : Primrec fun z : ℕ × ℕ => unpack Cond z.1.unpair.2 :=
    (up Cond).comp (snd.comp (unpair.comp fst))
  have J : Primrec fun z : ℕ × ℕ => unpack Job z.1.unpair.1.unpair.1 :=
    (up Job).comp (fst.comp (unpair.comp (fst.comp (unpair.comp fst))))
  exact joint M N J

def validQ (a n : ℕ) := selectQ a n ∨ (¬ ∃ i, selectQ a i) ∧ n = a.unpair.2
lemma selector : ∃ f, Rel f ∧ ∀ a, validQ a (f a) := by
  apply relSearch
  · intro a
    by_cases h : ∃ i, selectQ a i
    · exact h.imp fun _ k => .inl k
    · exact ⟨_,.inr ⟨h,rfl⟩⟩
  have exQ : Co fun a => ∃ i, selectQ a i :=
    PiR.ex (r := fun a i _ => selectQ a i) selectPR
  have A := Co.rel (PiR.pre selectPR Primrec.unpair)
  have B := (Co.rel exQ).comp (relPr (fst.comp unpair))
  let R (z : ℕ) := z.unpair.1.unpair.1 = 1 ∨ z.unpair.1.unpair.2 = 0 ∧
    z.unpair.2.unpair.2 = z.unpair.2.unpair.1.unpair.2
  have U := unpair.comp (fst.comp unpair)
  have V := unpair.comp (snd.comp unpair)
  have H : PrimrecPred R := (Primrec.eq.comp (fst.comp U) (const 1)).or
    ((Primrec.eq.comp (snd.comp U) (const 0)).and
      (Primrec.eq.comp (snd.comp V) (snd.comp (unpair.comp (fst.comp V)))))
  have K := (relPr (Primrec.ite H (const 0) (const 1))).comp
    ((A.join B).join (relPr Primrec.id))
  refine (show (fun n : ℕ => (if R (Nat.pair (Nat.pair (flag (selectQ n.unpair.1 n.unpair.2))
      (flag (∃ i, selectQ n.unpair.1 i))) n) then 0 else 1 : ℕ)) =
      (fun n => flag (¬ validQ n.unpair.1 n.unpair.2)) from ?_) ▸ K
  funext n
  simp [validQ,R,flag]
  split_ifs <;> grind

def possible (p : Cond) (j : Job) := ∃ q, good q ∧ incl p q ∧ req q j
def run (c : ℕ → Cond) :=
  (∀ n, good (c n)) ∧ (∀ n, incl (c n) (c (n+1))) ∧
  ∀ n, possible (c n) (unpack Job n.unpair.1) → req (c (n+1)) (unpack Job n.unpair.1)
lemma chain : ∃ f, Rel f ∧ run (fun n => unpack Cond (f n)) := by
  obtain ⟨f,h,H⟩ := selector
  let g := iter f (encode ([] : Cond))
  let c (i : ℕ) := unpack Cond (g i)
  have K (i : ℕ) : (good (c (i+1)) ∧ incl (c i) (c (i+1)) ∧
        req (c (i+1)) (unpack Job i.unpair.1)) ∨
        ¬ possible (c i) (unpack Job i.unpair.1) ∧ c (i+1) = c i := by
    have V := H (Nat.pair i (g i))
    simp only [validQ, selectQ, Nat.unpair_pair] at V
    rcases V with h|⟨k,l⟩
    · exact .inl h
    refine .inr ⟨?_,congrArg (unpack Cond) l⟩
    rintro ⟨q,hq⟩
    exact k ⟨encode q, by simpa only [up_enc] using hq⟩
  refine ⟨g,relIter h _,?_,?_,?_⟩
  · intro n
    change good (c n)
    induction n with
    | zero =>
      change good (unpack Cond (encode ([] : Cond)))
      rw [up_enc]
      exact fun x => ⟨false,fun r => .inl List.not_mem_nil⟩
    | succ i ih => exact (K i).elim And.left fun h => h.2.symm ▸ ih
  · intro n
    change incl (c n) (c (n+1))
    exact (K n).elim (fun h => h.2.1) fun h => by rw [h.2]; exact fun _ hr => hr
  · intro n p
    exact ((K n).resolve_right fun h => h.1 p).2.2

variable {c : ℕ → Cond}
lemma run.inc (h : run c) {m n : ℕ} (l : m ≤ n) : incl (c m) (c n) := by
  intro r hr
  induction l with
  | refl => exact hr
  | step _ ih => exact h.2.1 _ _ ih

lemma run.realize (h : run c) : ∃ G, ∀ n, models G (c n) := by
  have H (x : Cell) : ∃ b, ∀ n, allow (c n) x b := by
    by_contra! k
    obtain ⟨i,hi⟩ := k true
    obtain ⟨j,hj⟩ := k false
    obtain ⟨b,hb⟩ := h.1 (max i j) x
    cases b
    · exact hj (hb.mono (h.inc (le_max_right _ _)))
    · exact hi (hb.mono (h.inc (le_max_left _ _)))
  choose G HG using H
  exact ⟨G,fun i x => HG x i⟩

def slot (j : Job) (k : ℕ) := Nat.pair (encode j) k
lemma run.meet (h : run c) (j : Job) (k : ℕ) :
    possible (c (slot j k)) j → req (c (slot j k + 1)) j := by
  simpa only [slot,Nat.unpair_pair,up_enc] using h.2.2 (slot j k)

lemma models.pinned (h : models G p) (i : incl (pins t) p) : agrees G t := by
  suffices H : models G (add p t) from (addModel.mp H).2
  exact h.mono (by simp only [incl, add, List.mem_append]; exact fun r hr => hr.elim (i r) id)

def testJ (e : ℕ) : Job := (0,false,e,0)
def whenJ (e : ℕ) := slot (testJ e) 0
-- If no extension can block the test, a later job for each m can
-- pin a halting trace. Thus the one scheduled blocking job decides it.
lemma run.jump (h : run c) (hg : ∀ i, models G (c i)) (e : ℕ) :
    jumpTwo G e ↔ block (c (whenJ e + 1)) e := by
  constructor
  · rintro ⟨m,hm⟩
    apply (show req (c (whenJ e + 1)) (testJ e) → block (c (whenJ e + 1)) e by
      simp [testJ,req])
    apply h.meet
    let j : Job := (1,false,e,Nat.pair m 0)
    let i := slot j (whenJ e)
    by_contra hn
    have nb : ¬ block (c i) e := fun hb =>
      hn ⟨_,h.1 i,h.inc (Nat.right_le_pair _ _),.inl ⟨rfl,hb⟩⟩
    unfold block at nb
    push Not at nb
    obtain ⟨t,ht,hg'⟩ := nb m
    have hp : possible (c i) j := by
      refine ⟨add (c i) t,not_not.mp (mt (miss_iff (h.1 i)).mpr hg'),extendsAdd _ _,?_⟩
      refine .inr (.inl ⟨rfl,?_⟩)
      simp only [j,Nat.unpair_pair]
      exact ⟨t,ht,fun _ k => List.mem_append_left _ k⟩
    have hs := h.meet j (whenJ e) hp
    simp [j, req] at hs
    obtain ⟨u,hu,hi⟩ := hs
    exact hm ⟨u,hu,(hg _).pinned hi⟩
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    rintro ⟨t,ht,ha⟩
    exact (miss_iff (h.1 _)).mp ((hm t).resolve_left (not_not.mpr ht))
      (addModel.mpr ⟨hg _,ha⟩).good

lemma run.upper {f : ℕ → ℕ} (hf : Rel f) (h : run fun n => unpack Cond (f n))
    (hg : ∀ i, models G (unpack Cond (f i))) : numbers (jumpTwo G) ≤ᵀ numbers W := by
  have pr : Primrec fun e => whenJ e + 1 :=
    succ.comp (Primrec₂.natPair.comp (Primrec.encode.comp
      ((const 0).pair ((Primrec.const false).pair (Primrec.id.pair (const 0))))) (const 0))
  have co : Co fun n : ℕ => block (unpack Cond n.unpair.1) n.unpair.2 :=
    PiR.pre blockPR (((up Cond).comp (fst.comp unpair)).pair (snd.comp unpair))
  have K := (Co.rel co).comp ((hf.comp (relPr pr)).join (relPr Primrec.id))
  apply RecursiveIn.iff_nat.mpr
  apply Nat.RecursiveIn.of_eq K
  intro n
  simp only [Nat.unpair_pair,id_eq,numbers,h.jump hg,flag]

lemma fresh (p : Cond) : ∃ k : ℕ, ∀ r ∈ p, r.1.2.2.1 < k ∧ r.1.2.2.2 < k := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | cons a p ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + a.1.2.2.1 + a.1.2.2.2 + 1,fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl|hr
    · omega
    · have := hk _ hr
      omega

lemma good.more (h : good p) (r : Rule) (F : ∀ x, hits r x → ∃ b,
    ask r x b ∧ ∀ u ∈ p, hits u x → ask u x b) : good (r :: p) := by
  intro x
  by_cases a : hits r x
  · obtain ⟨b,k,l⟩ := F x a
    refine ⟨b,allow_iff.mpr ?_⟩
    simpa only [List.forall_mem_cons] using And.intro (fun _ : hits r x => k) l
  obtain ⟨b,k⟩ := h x
  refine ⟨b,allow_iff.mpr ?_⟩
  rw [List.forall_mem_cons]
  exact ⟨fun hv => (a hv).elim,allow_iff.mp k⟩

lemma extendRow (h : good p) (s : Bool) (n : ℕ) (hw : W n) :
    ∃ k, good (row s n k :: p) := by
  obtain ⟨k,hk⟩ := fresh p
  refine ⟨k,h.more _ ?_⟩
  rintro ⟨a,b,i,m⟩ hx
  simp [row,hits] at hx
  obtain ⟨rfl,rfl,rfl,l⟩ := hx
  refine ⟨false,by simp [row,ask,hw],?_⟩
  intro r hr H
  have L := (hk _ hr).2
  rcases H with ⟨_,e⟩|⟨e,_⟩
  · rw [e] at L
    exact (Nat.not_lt.mpr l L).elim
  · simp [ask,e,hw]

lemma extendTall (h : good p) (s : Bool) (n k : ℕ) (hw : ¬ W n) :
    ∃ m, k ≤ m ∧ good (single (s,true,n,m) true :: p) := by
  obtain ⟨i,hi⟩ := fresh p
  refine ⟨max k i,le_max_left _ _,h.more _ ?_⟩
  intro x hx
  simp [single,hits] at hx
  subst x
  refine ⟨true,by simp [single,ask],?_⟩
  intro r hr H
  obtain ⟨b,hb⟩ := h (s,true,n,max k i)
  have E := allow_iff.mp hb _ hr H
  rcases H with ⟨_,e⟩|⟨e,_⟩
  · have L := (hi _ hr).2
    rw [e] at L
    exact (Nat.not_lt.mpr (le_max_right k i) L).elim
  · simp [ask,e,hw] at E

lemma extendCol (h : good p) (s : Bool) (e : ℕ) (he : ∀ i, ∃ b, bit e i b) :
    ∃ n, good (col s n e :: p) := by
  obtain ⟨k,hk⟩ := fresh p
  refine ⟨k,h.more _ ?_⟩
  rintro ⟨a,b,i,m⟩ hx
  simp [col,hits] at hx
  obtain ⟨rfl,rfl,rfl⟩ := hx
  obtain ⟨v,hv⟩ := he m
  refine ⟨v,by simp [col,ask,hv],?_⟩
  intro r hr H
  have L := (hk _ hr).1
  rcases H with ⟨_,e⟩|⟨_,_,_,e,_⟩
  · rw [e] at L
    exact (Nat.lt_irrefl _ L).elim
  · exact (Nat.ne_of_lt L e).elim

lemma run.dense (h : run c) (j : Job)
    (d : ∀ p, good p → ∃ r, good (r :: p) ∧ req (r :: p) j) :
    ∃ i, req (c i) j := by
  obtain ⟨r,H,R⟩ := d _ (h.1 (slot j 0))
  exact ⟨_, h.meet j 0 ⟨_,H,fun _ hr => List.mem_cons_of_mem _ hr,R⟩⟩

lemma run.rows (h : run c) (hg : ∀ i, models G (c i)) (s : Bool) (n : ℕ) :
    finiteRow G s n ↔ W n := by
  constructor
  · rintro ⟨k,hk⟩
    by_contra hw
    have H := h.dense (4,s,n,k) fun p hp => by
      obtain ⟨m,l,H⟩ := extendTall hp s n k hw
      refine ⟨_,H,?_⟩
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl,m,l,List.mem_cons_self⟩))))
    simp [req,tall] at H
    obtain ⟨i,m,l,hm⟩ := H
    have A := allow_iff.mp (hg i (s,true,n,m)) _ hm (by simp [single,hits])
    simp [ask,single,hk _ l] at A
  · intro hw
    have H := h.dense (3,s,n,0) fun p hp => by
      obtain ⟨k,H⟩ := extendRow hp s n hw
      exact ⟨_,H,.inr (.inr (.inr (.inl ⟨rfl,k,List.mem_cons_self⟩)))⟩
    simp [req,cap] at H
    obtain ⟨i,k,hk⟩ := H
    refine ⟨k,fun m l => ?_⟩
    have A := allow_iff.mp (hg i (s,true,n,m)) _ hk (by simp [row,hits,l])
    simpa [ask,row,hw] using A

lemma run.columns (h : run c) (hg : ∀ i, models G (c i)) (s : Bool)
    {X : ℕ → Bool} (hx : hyp X) : ∃ n, ∀ m, G (s,false,n,m) = X m := by
  obtain ⟨e,he⟩ := hx
  have B (i : ℕ) : bit e i (X i) :=
    sole _ ((he (i,X i)).mp rfl)
      (mt (he (i,!X i)).mpr (by simp))
  have H := h.dense (5,s,e,0) fun p hp => by
    obtain ⟨n,H⟩ := extendCol hp s e fun i => ⟨_,B i⟩
    exact ⟨_,H,.inr (.inr (.inr (.inr (.inr ⟨rfl,n,List.mem_cons_self⟩))))⟩
  simp [req,put] at H
  obtain ⟨i,n,hn⟩ := H
  refine ⟨n,fun m => ?_⟩
  have A := allow_iff.mp (hg i (s,false,n,m)) _ hn (by simp [col,hits])
  exact uniqueBit (by simpa [ask,col] using A) (B m)

def accepts (p : Cond) (e : ℕ) (y : ℕ × Bool) :=
  ∃ t : Strip, stops e (encode (y.1,y.2,t)) ∧ good (add p (liftT false t))

lemma acceptsPR (p : Cond) (e : ℕ) : Co (accepts p e) := by
  unfold Co accepts
  apply PiR.ex
  apply PiR.both
  · exact yes (const e) (Primrec.encode.comp
      ((fst.comp fst).pair ((snd.comp fst).pair snd)))
  · exact PiR.pre goodPR (addPR (const p) (liftPR false snd))

lemma joined {t u : Strip} {F : Tape} (a : models F p) (b : models G p)
    (ht : agrees (side F false) t) (hu : agrees (side G true) u) :
    good (add p (liftT false t ++ liftT true u)) := by
  let L : Tape := fun x => if x.1 then G x else F x
  have H : models L p := by
    intro x
    unfold L
    split
    · exact b _
    · exact a _
  apply models.good (G := L)
  apply addModel.mpr
  refine ⟨H,?_⟩
  rw [agrees,List.forall_mem_append]
  exact ⟨(liftAgree (G := L) (s := false)).mpr ht,(liftAgree (G := L) (s := true)).mpr hu⟩

-- With no possible clash, every compatible left computation must
-- agree with the actual right answer: splice the two tapes cellwise.
lemma run.common (h : run c) (hg : ∀ i, models G (c i)) {X : ℕ → Bool}
    (a : reads X (side G false)) (b : reads X (side G true)) : hyp X := by
  obtain ⟨e,he⟩ := a
  obtain ⟨d,hd⟩ := b
  let j : Job := (2,false,e,d)
  let i := slot j 0
  have NC : ¬ possible (c i) j := by
    intro hp
    have H := h.meet j 0 hp
    simp [j,req] at H
    obtain ⟨n,v,t,u,ht,hu,I⟩ := H
    have A := (hg _).pinned I
    rw [agrees,List.forall_mem_append] at A
    have F := (he n v).mpr ⟨t,ht,liftAgree.mp A.1⟩
    have T := (hd n (!v)).mpr ⟨u,hu,liftAgree.mp A.2⟩
    simp [F] at T
  unfold hyp
  apply Co.index
  apply (acceptsPR (c i) e).congr
  rintro ⟨n,v⟩ _
  constructor
  · rintro ⟨t,ht,H⟩
    by_contra hv
    have E : X n = !v := by change X n ≠ v at hv; cases v <;> simp at hv ⊢ <;> assumption
    obtain ⟨u,hu,U⟩ := (hd n _).mp E
    obtain ⟨F,hF⟩ := H.model
    obtain ⟨M,T⟩ := addModel.mp hF
    apply NC
    refine ⟨_,joined M (hg i) (liftAgree.mp T) U, extendsAdd _ _,?_⟩
    exact .inr (.inr (.inl ⟨rfl,n,v,t,u,ht,hu,fun _ hr => List.mem_append_left _ hr⟩))
  · intro hv
    obtain ⟨t,ht,A⟩ := (he n v).mp hv
    exact ⟨t,ht,(addModel.mpr ⟨hg i,liftAgree.mpr A⟩).good⟩

lemma reduceBy {P Q : ℕ → Prop} {f : ℕ → ℕ} (hf : Primrec f)
    (h : ∀ i, P i ↔ Q (f i)) : numbers P ≤ᵀ numbers Q := by
  apply RecursiveIn.iff_nat.mpr
  have K : Nat.RecursiveIn {numbers Q} (numbers Q) := .oracle _ (by simp)
  apply (K.comp (Primrec.nat_iff.mp hf).recursiveIn).of_eq
  intro n
  change (Part.some (f n)).bind (numbers Q) = numbers P n
  refine (Part.bind_some (f n) (fun k => numbers Q k)).trans ?_
  simp only [numbers,h]

lemma compileParam [Inhabited α] [Inhabited β] {R : (ℕ × α) × β → Prop}
    (H : PrimrecPred R) : ∃ f : ℕ → ℕ, Primrec f ∧
      ∀ n (x : α), stops (f n) (encode x) ↔ ∃ w, R ((n,x),w) := by
  obtain ⟨e,he⟩ := compile H
  refine ⟨_,specialPR (const e) Primrec.encode,fun n x => ?_⟩
  rw [← he]
  simp [stops,special,Code.eval_curry,encode_prod_val]

lemma lower [Inhabited α] (A : α → Bool) (a : ℕ → ℕ → α) (ha : Primrec₂ a)
    (H : ∀ n, (∃ k, ∀ m ≥ k, A (a n m) = false) ↔ W n) :
    numbers W ≤ᵀ numbers (jumpTwo A) := by
  let R (z : (ℕ × ℕ × List (α × Bool)) × ℕ) :=
    z.1.2.1 ≤ z.2 ∧ z.1.2.2 = [(a z.1.1 z.2,true)]
  have PR : PrimrecPred R := (nat_le.comp (fst.comp (snd.comp fst)) snd).and
    (Primrec.eq.comp (snd.comp (snd.comp fst))
      (list_cons.comp ((ha.comp (fst.comp fst) snd).pair (Primrec.const true)) (const [])))
  obtain ⟨f,hf,E⟩ := compileParam PR
  apply reduceBy hf
  intro n
  rw [← H n]
  unfold jumpTwo
  apply exists_congr
  intro k
  simp only [E,R]
  constructor
  · rintro hk ⟨_,⟨m,l,rfl⟩,ht⟩
    have B := ht (a n m,true) List.mem_cons_self
    simp [hk m l] at B
  · intro hn m l
    by_contra h
    apply hn
    exact ⟨_,⟨m,l,rfl⟩,by simpa [agrees] using h⟩

lemma readCol (s : Bool) {X : ℕ → Bool} (H : ∃ n, ∀ m, G (s,false,n,m) = X m) :
    reads X (side G s) := by
  obtain ⟨n,h⟩ := H
  let R (z : (ℕ × Bool × Strip) × ℕ) := z.1.2.2 = [((false,n,z.1.1),z.1.2.1)]
  have PR : PrimrecPred R := Primrec.eq.comp (snd.comp (snd.comp fst))
    (list_cons.comp (((Primrec.const false).pair ((const n).pair (fst.comp fst))).pair
      (fst.comp (snd.comp fst))) (const []))
  obtain ⟨e,E⟩ := compile PR
  refine ⟨e,fun i b => ?_⟩
  simp only [E,R,exists_const]
  constructor
  · intro hi
    exact ⟨_,rfl,by simp [agrees,side,h,hi]⟩
  · rintro ⟨_,rfl,ht⟩
    simpa [side,h] using ht ((false,n,i),b) List.mem_cons_self

lemma sideUpper (G : Tape) (s : Bool) :
    numbers (jumpTwo (side G s)) ≤ᵀ numbers (jumpTwo G) := by
  let R (z : (ℕ × ℕ × Trace) × Strip × ℕ) :=
    haltAt z.1.1 (encode (z.1.2.1,z.2.1)) z.2.2 ∧ z.1.2.2 = liftT s z.2.1
  have PR : PrimrecPred R :=
    (prH (fst.comp fst) (Primrec.encode.comp
      ((fst.comp (snd.comp fst)).pair (fst.comp snd))) (snd.comp snd)).and
    (Primrec.eq.comp (snd.comp (snd.comp fst)) (liftPR s (fst.comp snd)))
  obtain ⟨f,hf,E⟩ := compileParam PR
  apply reduceBy hf
  intro e
  unfold jumpTwo
  apply exists_congr
  intro m
  apply not_congr
  simp only [E,R]
  constructor
  · rintro ⟨t,ht,A⟩
    obtain ⟨k,hk⟩ := (halts ..).mp ht
    exact ⟨_,⟨(t,k),hk,rfl⟩,liftAgree.mpr A⟩
  · rintro ⟨_,⟨⟨t,k⟩,hk,rfl⟩,A⟩
    exact ⟨t,(halts ..).mpr ⟨k,hk⟩,liftAgree.mp A⟩

end Council

open Council Primrec

theorem OMA.solution : type_of% @OMA.S_mo_359681.main := by
  obtain ⟨f,hf,h⟩ := chain
  obtain ⟨G,hg⟩ := h.realize
  have H := run.upper hf h hg
  have R := h.rows hg
  refine ⟨G,R,⟨H,?_⟩,?_,?_,?_⟩
  · exact lower G (fun n m => (false,true,n,m))
      (Primrec₂.mk ((Primrec.const false).pair ((Primrec.const true).pair (fst.pair snd))))
      (R false)
  · intro s
    exact ⟨(sideUpper G s).trans H,lower (side G s) (fun n m => (true,n,m))
      (Primrec₂.mk ((Primrec.const true).pair (fst.pair snd))) (R s)⟩
  · rintro s ⟨e,he⟩
    have E : finiteRow G s = W := funext fun n => propext (R s n)
    have L := he e
    rw [thirdQuestion,E] at L
    exact iff_not_self L.symm
  · intro X
    exact ⟨fun a => h.common hg a.1 a.2, fun hx =>
      ⟨readCol _ (h.columns hg _ hx),readCol _ (h.columns hg _ hx)⟩⟩

end
