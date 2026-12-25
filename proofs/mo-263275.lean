import OMAStatements.S_mo_263275

-- Problem: mo-263275
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_263275 FirstOrder FirstOrder.Language Cardinal Order ZFSet

namespace Reflection263275
universe u

abbrev D (o : Ordinal.{u}) := Dom (vonNeumann o)
abbrev F (α : Type) := LSet.Formula α
variable {κ δ : Ordinal.{u}} {α β : Type}

lemma below (x : D κ) : rank x.1 < κ := mem_vonNeumann.mp x.2

noncomputable def vn (h : δ < κ) : D κ := ⟨vonNeumann δ, vonNeumann_mem_of_lt h⟩

lemma limit (h : Worldly κ) : IsSuccLimit κ := by
  obtain ⟨w, _⟩ := h.infinity
  refine (isSuccLimit_iff_of_orderBot).2 ⟨(lt_of_le_of_lt bot_le (below w)).ne',
    isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro a ha
  obtain ⟨z, hz⟩ := h.pairing (vn ha) (vn ha)
  have lt := rank_lt_of_mem ((hz (vn ha)).mpr (Or.inl rfl))
  change rank (vonNeumann a) < _ at lt
  rw [rank_vonNeumann] at lt
  exact (succ_le_of_lt lt).trans_lt (below z)

def extV {M : Type*} (x : M) (v : α → M) : Option α → M := fun o => o.elim x v

noncomputable def allF (φ : F (Option α)) : F α :=
  Formula.iAlls Unit (Formula.relabel (fun o => o.elim (Sum.inr ()) Sum.inl) φ)

noncomputable def exF (φ : F (Option α)) : F α :=
  Formula.iExs Unit (Formula.relabel (fun o => o.elim (Sum.inr ()) Sum.inl) φ)

def memF (i j : α) : F α :=
  Relations.formula₂ (L := LSet) SetRel.mem (.var i) (.var j)

def eqF (i j : α) : F α :=
  Term.equal (.var i) (.var j)

variable {v : α → D κ} {i j : α} {φ : F (Option α)}

lemma rmem : (memF i j).Realize v ↔ (v i).1 ∈ (v j).1 :=
  Formula.realize_rel₂

lemma req : (eqF i j).Realize v ↔ v i = v j :=
  Formula.realize_equal

lemma rall : (allF φ).Realize v ↔ ∀ x, φ.Realize (extV x v) := by
  simp only [allF, Formula.realize_iAlls, Formula.realize_relabel]
  have E (f : Unit → D κ) :
      Sum.elim v f ∘ (fun o : Option α => o.elim (Sum.inr ()) Sum.inl) = extV (f ()) v := by
    funext o; cases o <;> rfl
  simp_rw [E]
  exact ⟨fun h x => h (fun _ => x), fun h f => h (f ())⟩

lemma rex : (exF φ).Realize v ↔ ∃ x, φ.Realize (extV x v) := by
  simp only [exF, Formula.realize_iExs, Formula.realize_relabel]
  have E (f : Unit → D κ) :
      Sum.elim v f ∘ (fun o : Option α => o.elim (Sum.inr ()) Sum.inl) = extV (f ()) v := by
    funext o; cases o <;> rfl
  simp_rw [E]
  exact ⟨fun ⟨f,h⟩ => ⟨f (),h⟩, fun ⟨x,h⟩ => ⟨fun _ => x,h⟩⟩

lemma ev0 {M : Type*} (x : M) (v : α → M) : extV x v none = x := rfl
lemma ev1 {M : Type*} (x : M) (v : α → M) (i : α) : extV x v (some i) = v i := rfl

-- Variables are numbered from the innermost quantifier outwards.
abbrev v0 {α : Type} : Option α := none
abbrev v1 {α : Type} : Option (Option α) := (some none)
abbrev v2 {α : Type} : Option (Option (Option α)) := (some (some none))
abbrev v3 {α : Type} : Option (Option (Option (Option α))) := (some (some (some none)))

-- Certify a hierarchy level by a set of levels, each of which consists
-- of all subsets of its predecessors in the certificate.
noncomputable def stageF (i : α) : F α :=
  (exF ((memF (some i) v0) ⊓
    (allF (Formula.imp (memF v0 v1) (allF (Formula.iff (memF v0 v1)
        (exF ((memF v0 v3) ⊓ (memF v0 v2) ⊓
          (allF (Formula.imp (memF v0 v2) (memF v0 v1)))))))))))

def Stage (x : D κ) : Prop :=
  ∃ S : D κ, x.1 ∈ S.1 ∧ ∀ a : D κ, a.1 ∈ S.1 → ∀ t : D κ,
    t.1 ∈ a.1 ↔ ∃ y : D κ, y.1 ∈ S.1 ∧ y.1 ∈ a.1 ∧
      ∀ z : D κ, z.1 ∈ t.1 → z.1 ∈ y.1

lemma rstage : (stageF i).Realize v ↔ Stage (v i) := by
  simp only [stageF, Stage, v0, v1, v2, v3, rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1, and_assoc]

lemma subD {x y : D κ} (h : ∀ z : D κ, z.1 ∈ x.1 → z.1 ∈ y.1) : x.1 ⊆ y.1 :=
  fun z hz => h ⟨z, (isTransitive_vonNeumann κ).subset_of_mem x.2 hz⟩ hz

lemma stage_sound {x : D κ} (hx : Stage x) : x.1 = vonNeumann (rank x.1) := by
  obtain ⟨S, hx, hs⟩ := hx
  suffices ∀ a : D κ, a.1 ∈ S.1 → a.1 = vonNeumann (rank a.1) from this x hx
  intro a
  induction a using (InvImage.wf (fun t : D κ => rank t.1) wellFounded_lt).induction with
  | h a ih =>
    intro ha
    apply ZFSet.ext
    intro t
    refine ⟨fun ht => mem_vonNeumann.mpr (rank_lt_of_mem ht), fun ht => ?_⟩
    let d : D κ := ⟨t, mem_vonNeumann.mpr ((mem_vonNeumann.mp ht).trans (below a))⟩
    obtain ⟨b,hb,hbt⟩ := lt_rank_iff.mp (mem_vonNeumann.mp ht)
    let e : D κ := ⟨b, (isTransitive_vonNeumann κ).subset_of_mem a.2 hb⟩
    obtain ⟨y,hy,hya,hey⟩ := (hs a ha e).mp hb
    have hy' := ih y (rank_lt_of_mem hya) hy
    have sub : t ⊆ y.1 := by
      rw [hy', subset_vonNeumann]
      exact hbt.trans (rank_mono (subD hey))
    exact (hs a ha d).mpr ⟨y,hy,hya,fun _ hz => sub hz⟩

lemma stage_vn (h : IsSuccLimit κ) (ha : δ < κ) : Stage (vn ha) := by
  let S := ZFSet.sep (fun x => ∃ a, x = vonNeumann a) (vonNeumann (succ δ))
  have hs : S ∈ vonNeumann κ :=
    mem_vonNeumann_of_subset sep_subset (vonNeumann_mem_of_lt (h.succ_lt ha))
  refine ⟨⟨S,hs⟩, by simp [S,vn,mem_sep], ?_⟩
  intro a ha' t
  dsimp only [S] at ha' ⊢
  obtain ⟨hm,b,hb⟩ := mem_sep.mp ha'
  rw [hb, vonNeumann_mem_vonNeumann_iff] at hm
  rw [hb]
  constructor
  · intro ht
    have l := mem_vonNeumann.mp ht
    refine ⟨vn (l.trans (hm.trans (h.succ_lt ha))), mem_sep.mpr
      ⟨vonNeumann_mem_of_lt (l.trans hm), _,rfl⟩, vonNeumann_mem_of_lt l, ?_⟩
    exact fun _ hz => (subset_vonNeumann_self _) hz
  · rintro ⟨y,_,hy,hsub⟩
    exact mem_vonNeumann_of_subset (subD hsub) hy

-- Select the first stage containing a witness.
noncomputable def hasF (p : F (Option α)) (t : Option α) : F (Option α) :=
  exF (memF none (some t) ⊓ Formula.relabel (Option.map some) p)

lemma rhas {p : F (Option α)} {t : Option α} {w : Option α → D κ} :
    (hasF p t).Realize w ↔ ∃ z : D κ, z.1 ∈ (w t).1 ∧ p.Realize (extV z (w ∘ some)) := by
  simp only [hasF, rex, Formula.realize_inf, rmem, ev0, ev1, Formula.realize_relabel]
  have he (z : D κ) : extV z w ∘ Option.map some = extV z (w ∘ some) := by
    funext o; cases o <;> rfl
  simp_rw [he]

noncomputable def minF (p : F (Option α)) : F (Option α) :=
  stageF none ⊓ hasF p none ⊓
    allF (Formula.imp (stageF none ⊓ memF none (some none))
      (Formula.not (Formula.relabel (Option.map some) (hasF p none))))

def HasW (p : F (Option α)) (v : α → D κ) (t : D κ) : Prop :=
  ∃ z : D κ, z.1 ∈ t.1 ∧ p.Realize (extV z v)

lemma rmin {p : F (Option α)} {t : D κ} :
    (minF p).Realize (extV t v) ↔ (Stage t ∧ HasW p v t) ∧
      ∀ s : D κ, Stage s ∧ s.1 ∈ t.1 → ¬HasW p v s := by
  simp only [minF, rall, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
    Formula.realize_relabel, rstage, rmem, ev0, ev1, rhas]
  rfl

lemma boundOne (h : Worldly κ) (ha : δ < κ) {n : ℕ}
    (p : F (Option (Option (Fin n)))) (v : Fin n → D κ) :
    ∃ b < κ, ∀ x : D κ, rank x.1 < δ → ∀ y : D κ, p.Realize (extV y (extV x v)) →
      ∃ z : D κ, rank z.1 < b ∧ p.Realize (extV z (extV x v)) := by
  have uniq : ∀ x y z : D κ, (minF p).Realize (extV y (extV x v)) →
      (minF p).Realize (extV z (extV x v)) → y = z := by
    intro x y z hy hz
    obtain ⟨⟨sy,wy⟩,my⟩ := rmin.mp hy
    obtain ⟨⟨sz,wz⟩,mz⟩ := rmin.mp hz
    have ey := stage_sound sy
    have ez := stage_sound sz
    rcases lt_trichotomy (rank y.1) (rank z.1) with l|e|l
    · exact (mz y ⟨sy, by rw [ey, ez]; exact vonNeumann_mem_of_lt l⟩ wy).elim
    · exact Subtype.ext (ey.trans ((congrArg vonNeumann e).trans ez.symm))
    · exact (my z ⟨sz, by rw [ez, ey]; exact vonNeumann_mem_of_lt l⟩ wz).elim
  obtain ⟨B,hB⟩ := h.replacement n (minF p) v (vn ha) uniq
  refine ⟨rank B.1, below B, ?_⟩
  intro x hx y hy
  let A : Set (D κ) := {t | Stage t ∧ HasW p (extV x v) t}
  have ne : A.Nonempty :=
    ⟨vn ((limit h).succ_lt (below y)), stage_vn (limit h) _,
      y, mem_vonNeumann.mpr (lt_succ _), hy⟩
  obtain ⟨t,ht,hm⟩ := (InvImage.wf (fun t : D κ => rank t.1) wellFounded_lt).has_min A ne
  have htB : t.1 ∈ B.1 := (hB t).mpr ⟨x, mem_vonNeumann.mpr hx,
    rmin.mpr ⟨ht, fun s hs hw => hm s ⟨hs.1,hw⟩ (rank_lt_of_mem hs.2)⟩⟩
  obtain ⟨z,hz,hp⟩ := ht.2
  exact ⟨z, (rank_lt_of_mem hz).trans (rank_lt_of_mem htB), hp⟩

noncomputable def twoF (i j k : α) : F α :=
  (allF (Formula.iff (memF none (some k)) ((eqF none (some i)) ⊔ (eqF none (some j)))))

lemma rtwo {k : α} : (twoF i j k).Realize v ↔ (v k).1 = {(v i).1,(v j).1} := by
  simp only [twoF, rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [mem_pair]
    by_cases hz : z ∈ vonNeumann κ
    · simpa only [Subtype.ext_iff] using h ⟨z,hz⟩
    · exact iff_of_false (fun hm => hz ((isTransitive_vonNeumann κ).subset_of_mem (v k).2 hm))
        (fun he => hz (he.elim (fun e => e.symm ▸ (v i).2) (fun e => e.symm ▸ (v j).2)))
  · intro e z
    rw [e, mem_pair, Subtype.ext_iff, Subtype.ext_iff]

noncomputable def pairF (i j k : α) : F α :=
  (exF (exF (((twoF (some (some i)) (some (some i)) (some none)) ⊓
      (twoF (some (some i)) (some (some j)) none)) ⊓
    (twoF (some none) none (some (some k))))))

lemma rpair {k : α} : (pairF i j k).Realize v ↔ (v k).1 = ZFSet.pair (v i).1 (v j).1 := by
  simp only [pairF, rex, Formula.realize_inf, rtwo, ev0, ev1, pair_eq_singleton, ZFSet.pair]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,e⟩
    rw [e,ha,hb]
  · intro e
    have sub := (isTransitive_vonNeumann κ).subset_of_mem (v k).2
    rw [e] at sub
    exact ⟨⟨_,sub (mem_pair.mpr (Or.inl rfl))⟩, ⟨_,sub (mem_pair.mpr (Or.inr rfl))⟩,
      ⟨rfl,rfl⟩, e⟩

lemma pair_lt {x y : ZFSet.{u}} (hx : rank x < δ) (hy : rank y < δ) :
    rank (ZFSet.pair x y) < succ (succ δ) := by
  rw [ZFSet.pair, rank_pair, rank_pair, rank_singleton]
  exact max_lt (succ_lt_succ (succ_lt_succ hx))
    (succ_lt_succ (max_lt (succ_lt_succ hx) (succ_lt_succ hy)))

noncomputable def edgeF (i j k : α) : F α :=
  (exF ((pairF (some i) (some j) none) ⊓ (memF none (some k))))

lemma redge {k : α} : (edgeF i j k).Realize v ↔ ZFSet.pair (v i).1 (v j).1 ∈ (v k).1 := by
  simp only [edgeF, rex, Formula.realize_inf, rpair, rmem, ev0, ev1]
  exact ⟨fun ⟨_,e,h⟩ => e ▸ h, fun h =>
    ⟨⟨_,(isTransitive_vonNeumann κ).subset_of_mem (v k).2 h⟩,rfl,h⟩⟩

variable {n : ℕ}
abbrev Args (n : ℕ) := Option (Option (Fin n))

def mergeIdx : Args (n+1) → Option (Option (Args n))
  | none => some (some none)
  | some none => none
  | some (some i) => Fin.cases (some none) (fun j => some (some (some (some j)))) i

noncomputable def mergeF (p : F (Args (n+1))) : F (Args n) :=
  exF (exF (pairF none (some none) (some (some (some none))) ⊓ Formula.relabel mergeIdx p))

lemma rmerge {p : F (Args (n+1))} {x y a b : D κ} {v : Fin n → D κ}
    (he : x.1 = ZFSet.pair a.1 b.1) :
    (mergeF p).Realize (extV y (extV x v)) ↔
      p.Realize (extV y (extV a (Fin.cons b v))) := by
  simp only [mergeF, rex, Formula.realize_inf, rpair, ev0, ev1, Formula.realize_relabel]
  have eq : extV a (extV b (extV y (extV x v))) ∘ mergeIdx =
      extV y (extV a (Fin.cons b v)) := by
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    · cases i using Fin.cases <;> simp [mergeIdx, ev0, ev1]
  constructor
  · rintro ⟨b',a',e,hp⟩
    obtain ⟨rfl,rfl⟩ : a = a' ∧ b = b' :=
      (pair_inj.mp (he.symm.trans e)).imp Subtype.ext Subtype.ext
    rwa [eq] at hp
  · exact fun hp => ⟨b,a,he,eq.symm ▸ hp⟩

-- Fold the tuple into a single argument, two coordinates at a time.
lemma boundMany (h : Worldly κ) (ha : δ < κ) (p : F (Args n)) :
    ∃ c < κ, ∀ (x : D κ) (v : Fin n → D κ), rank x.1 < δ →
      (∀ i, rank (v i).1 < δ) → ∀ y : D κ, p.Realize (extV y (extV x v)) →
      ∃ z : D κ, rank z.1 < c ∧ p.Realize (extV z (extV x v)) := by
  induction n generalizing δ with
  | zero =>
    obtain ⟨c,hc,hb⟩ := boundOne h ha p Fin.elim0
    refine ⟨c,hc,fun x v hx _ => ?_⟩
    rw [Subsingleton.elim v Fin.elim0]
    exact hb x hx
  | succ n ih =>
    have l := (limit h).succ_lt ((limit h).succ_lt ha)
    obtain ⟨c,hc,hb⟩ := ih l (mergeF p)
    refine ⟨c,hc,fun x v hx hv y hy => ?_⟩
    have hp := pair_lt hx (hv 0)
    let a : D κ := ⟨_,mem_vonNeumann.mpr (hp.trans l)⟩
    have e : a.1 = ZFSet.pair x.1 (v 0).1 := rfl
    have q : (mergeF p).Realize (extV y (extV a (Fin.tail v))) :=
      (rmerge e).mpr (by simpa using hy)
    obtain ⟨z,hz,hw⟩ := hb a (Fin.tail v) hp
      (fun i => (hv i.succ).trans (lt_succ _ |>.trans (lt_succ _))) y q
    exact ⟨z,hz,by simpa using (rmerge e).mp hw⟩

abbrev Tests := Σ n, F (Args n)

lemma countTests : Countable Tests := by
  haveI : ∀ n, Countable (SetRel n) := by
    intro n
    haveI : Subsingleton (SetRel n) := ⟨by intro x y; cases x; cases y; rfl⟩
    infer_instance
  haveI : Countable LSet.Symbols := by unfold Symbols LSet; dsimp; infer_instance
  unfold Tests F
  infer_instance

lemma countSup {ι : Type} [Countable ι] {f : ι → Ordinal.{u}}
    (hc : ℵ₀ < κ.cof) (hf : ∀ i, f i < κ) : (⨆ i, f i) < κ := by
  apply Ordinal.lift_iSup_lt_of_lt_cof _ hf
  rw [← Ordinal.lift_cof]
  exact (lift_le.mpr (mk_le_aleph0_iff.mpr inferInstance)).trans_lt
    (by simpa using hc)

def checkF (p : LSet.BoundedFormula Empty (n+1)) : F (Args n) :=
  Formula.relabel (Sum.elim Empty.elim (Fin.lastCases none (fun i => some (some i)))) p.toFormula

lemma rcheck {p : LSet.BoundedFormula Empty (n+1)} {x y : D κ} {v : Fin n → D κ} :
    (checkF p).Realize (extV y (extV x v)) ↔
      p.Realize default (Fin.snoc v y : Fin (n+1) → D κ) := by
  rw [checkF, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    cases i using Fin.lastCases <;> simp [ev0, ev1]

-- A bound for the witnesses needed in the Tarski–Vaught test.
def TV (κ a b : Ordinal.{u}) : Prop :=
  ∀ (n : ℕ) (p : LSet.BoundedFormula Empty (n+1)) (v : Fin n → D κ),
    (∀ i, rank (v i).1 ≤ a) → ∀ y : D κ, p.Realize default (Fin.snoc v y : _ → D κ) →
    ∃ z : D κ, rank z.1 < b ∧ p.Realize default (Fin.snoc v z : _ → D κ)

lemma step (h : Worldly κ) (hc : ℵ₀ < κ.cof) (ha : δ < κ) :
    ∃ b < κ, δ < b ∧ TV κ δ b := by
  haveI := countTests
  choose f hf hb using fun p : Tests => boundMany h ((limit h).succ_lt ha) p.2
  refine ⟨max (succ δ) (⨆ i, f i), max_lt ((limit h).succ_lt ha) (countSup hc hf),
    (lt_succ δ).trans_le (le_max_left _ _), ?_⟩
  intro n p v hv y hy
  obtain ⟨z,hz,hp⟩ := hb ⟨n,checkF p⟩ (vn ha) v
    (by simp [vn]) (fun i => lt_succ_of_le (hv i)) y (rcheck.mpr hy)
  exact ⟨z, hz.trans_le ((Ordinal.le_iSup f _).trans (le_max_right _ _)), rcheck.mp hp⟩

def Good (κ δ : Ordinal.{u}) : Prop :=
  δ < κ ∧ 0 < δ ∧ ∀ a < δ, ∃ b < δ, TV κ a b

lemma club (h : Worldly κ) (hc : ℵ₀ < κ.cof) : ClubIn {δ | Good κ δ} κ := by
  refine ⟨fun _ hg => hg.1, ?_, ?_⟩
  · intro d hd
    choose f hf using fun a : Set.Iio κ => step h hc a.2
    let g : Set.Iio κ → Set.Iio κ := fun a => ⟨f a,(hf a).1⟩
    let s : ℕ → Set.Iio κ := fun n => g^[n] ⟨d,hd⟩
    let t : ℕ → Ordinal := fun n => (s n).1
    have hs (n : ℕ) : t n < t (n+1) ∧ TV κ (t n) (t (n+1)) := by
      have e : s (n+1) = g (s n) := Function.iterate_succ_apply' g n _
      dsimp only [t]
      rw [e]
      exact (hf (s n)).2
    have ht (n : ℕ) : t n < ⨆ i, t i := (hs n).1.trans_le (Ordinal.le_iSup t (n+1))
    have hd' : d < ⨆ i, t i := ht 0
    refine ⟨_,⟨countSup hc (fun i => (s i).2), lt_of_le_of_lt bot_le hd', ?_⟩,hd'⟩
    intro a ha
    obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp ha
    exact ⟨_,ht (i+1),fun n p v hv =>
      (hs i).2 n p v (fun j => (hv j).trans hi.le)⟩
  · intro γ hγ h0 hco
    refine ⟨hγ,lt_of_le_of_ne bot_le (Ne.symm h0),fun a ha => ?_⟩
    obtain ⟨x,hx,hax,hxγ⟩ := hco a ha
    obtain ⟨b,hb,ht⟩ := hx.2.2 a hax
    exact ⟨b,hb.trans hxγ,ht⟩

def inclusion (hd : δ < κ) : D δ ↪[LSet] D κ where
  toFun x := ⟨x.1, (vonNeumann_subset_of_le hd.le) x.2⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun x : D κ => x.1) he)
  map_fun' := fun f => Empty.elim f
  map_rel' := by intro n r x; cases r; rfl

lemma elementary (hg : Good κ δ) : Nonempty (D δ ↪ₑ[LSet] D κ) := by
  refine ⟨(inclusion hg.1).toElementaryEmbedding ?_⟩
  intro n p x y hy
  obtain ⟨a,ha,hm⟩ : ∃ a < δ, ∀ i, rank (x i).1 ≤ a := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl he => exact ⟨0,hg.2.1,fun i => (he.false i).elim⟩
    | inr he =>
      obtain ⟨i,hi⟩ := Finite.exists_max (fun j => rank (x j).1)
      exact ⟨_,below (x i),hi⟩
  obtain ⟨b,hb,ht⟩ := hg.2.2 a ha
  obtain ⟨z,hz,hp⟩ := ht n p (inclusion hg.1 ∘ x) hm y hy
  exact ⟨⟨z.1,mem_vonNeumann.mpr (hz.trans hb)⟩,hp⟩

lemma compV {M : Type*} (w : β → M) (i : β) (g : α → β) :
    w ∘ extV i g = extV (w i) (w ∘ g) := by
  funext o; cases o <;> rfl

-- Transfer the ordinary axioms as sentences. For each instance of a
-- scheme, keep its parameters free and relabel under the quantifiers.
lemma transfer (h : Worldly κ) (e : D δ ↪ₑ[LSet] D κ) : Worldly δ := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have ht := e.map_formula
      ((allF (allF (Formula.imp (allF (Formula.iff (memF v0 v2) (memF v0 v1))) (eqF v1 v0)))) :
        F Empty) default
    simp only [rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1, v0, v1, v2, v3] at ht
    exact ht.mp h.extensionality
  · have ht := e.map_formula
      ((allF (Formula.imp (exF (memF v0 v1)) (exF ((memF v0 v1) ⊓ (allF
        (Formula.imp (memF v0 v1) (Formula.not (memF v0 v2)))))))) :
        F Empty) default
    simp only [rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1, v0, v1, v2, v3] at ht
    exact ht.mp h.foundation
  · have ht := e.map_formula
      ((allF (allF (exF (allF (Formula.iff (memF v0 v1) ((eqF v0 v3) ⊔ (eqF v0 v2))))))) :
        F Empty) default
    simp only [rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1, v0, v1, v2, v3] at ht
    exact ht.mp h.pairing
  · have ht := e.map_formula
      ((allF (exF (allF (Formula.iff (memF v0 v1) (exF ((memF v0 v3) ⊓ (memF v1 v0))))))) :
        F Empty) default
    simp only [rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1, v0, v1, v2, v3] at ht
    exact ht.mp h.union
  · have ht := e.map_formula
      ((allF (exF (allF (Formula.iff (memF v0 v1) (allF
        (Formula.imp (memF v0 v1) (memF v0 v3))))))) :
        F Empty) default
    simp only [rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1, v0, v1, v2, v3] at ht
    exact ht.mp h.powerset
  · have ht := e.map_formula
      ((exF ((exF ((memF v0 v1) ⊓ (allF (Formula.not (memF v0 v1))))) ⊓ (allF
        (Formula.imp (memF v0 v1) (exF ((memF v0 v2) ⊓ (allF
          (Formula.iff (memF v0 v1) ((memF v0 v2) ⊔ (eqF v0 v2)))))))))) :
        F Empty) default
    simp only [rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1, v0, v1, v2, v3] at ht
    exact ht.mp h.infinity
  · intro n p w
    let q : F (Fin n) := allF (exF (allF (Formula.iff (memF v0 v1)
      (memF v0 v2 ⊓ Formula.relabel (extV v0 (fun i => some (some (some i)))) p))))
    have ht := e.map_formula q w
    simp only [q, rall, rex, rmem, Formula.realize_iff, Formula.realize_inf,
      Formula.realize_relabel, compV, v0, v1, v2, ev0, ev1] at ht
    exact ht.mp (h.separation n p (e ∘ w))
  · intro n p w
    let atom (i j : Option (Option (Option (Option (Fin n))))) :=
      Formula.relabel (extV i (extV j
        (fun k => some (some (some (some k)))))) p
    let q : F (Fin n) := allF (Formula.imp
      (allF (allF (allF (Formula.imp (atom v1 v2)
        (Formula.imp (atom v0 v2) (eqF v1 v0))))))
      (exF (allF (Formula.iff (memF v0 v1)
        (exF (memF v0 v3 ⊓ atom v1 v0))))))
    have ht := e.map_formula q w
    simp only [q, atom, rall, rex, rmem, req, Formula.realize_iff, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_relabel, compV, v0, v1, v2, v3, ev0, ev1] at ht
    exact ht.mp (h.replacement n p (e ∘ w))
  · have ht := e.map_formula
      ((allF (Formula.imp (allF (Formula.imp (memF v0 v1) (exF (memF v0 v1))))
        (Formula.imp (allF (allF (allF (Formula.imp (memF v2 v3)
          (Formula.imp (memF v1 v3) (Formula.imp (memF v0 v2)
            (Formula.imp (memF v0 v1) (eqF v2 v1)))))))) (exF (allF
              (Formula.imp (memF v0 v2) (exF ((memF v0 v1) ⊓ ((memF v0 v2) ⊓ (allF
                (Formula.imp (memF v0 v2) (Formula.imp (memF v0 v3) (eqF v0 v1))))))))))))) :
        F Empty) default
    simp only [rall, rex, rmem, req, Formula.realize_iff, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_sup, Formula.realize_not, ev0, ev1, v0, v1, v2, v3] at ht
    exact ht.mp h.choice
def Edge (R x y : D κ) : Prop := ZFSet.pair x.1 y.1 ∈ R.1

lemma codeRel (h : IsSuccLimit κ) (ha : δ < κ) (r : D κ → D κ → Prop)
    (hr : ∀ x y, r x y → rank x.1 < δ ∧ rank y.1 < δ) :
    ∃ R : D κ, ∀ x y, Edge R x y ↔ r x y := by
  let S := ZFSet.sep (fun z => ∃ x y : D κ, z = ZFSet.pair x.1 y.1 ∧ r x y)
    (vonNeumann (succ (succ δ)))
  have hs : S ∈ vonNeumann κ := mem_vonNeumann_of_subset sep_subset
    (vonNeumann_mem_of_lt (h.succ_lt (h.succ_lt ha)))
  refine ⟨⟨S,hs⟩,fun x y => ?_⟩
  simp only [Edge, S, mem_sep]
  constructor
  · rintro ⟨_,a,b,e,hab⟩
    obtain ⟨rfl,rfl⟩ : x = a ∧ y = b := (pair_inj.mp e).imp Subtype.ext Subtype.ext
    exact hab
  · intro hxy
    obtain ⟨hx,hy⟩ := hr x y hxy
    exact ⟨mem_vonNeumann.mpr (pair_lt hx hy),x,y,rfl,hxy⟩

-- Partial collapses: every predecessor must be represented, and every
-- member of the image must come from a predecessor.
def Coherent (R G : D κ) : Prop :=
  ∀ x y, Edge G x y →
    (∀ w, Edge R w x → ∃ t, Edge G w t ∧ t.1 ∈ y.1) ∧
    (∀ t : D κ, t.1 ∈ y.1 → ∃ w, Edge R w x ∧ Edge G w t)

def Collapse (R x y : D κ) : Prop :=
  (∃ w, Edge R x w) ∧ ∃ G, Edge G x y ∧ Coherent R G

noncomputable def coherentF (r g : α) : F α :=
  allF (allF (Formula.imp (edgeF v1 v0 (some (some g)))
    (allF (Formula.imp (edgeF v0 v2 (some (some (some r))))
      (exF (edgeF v1 v0 (some (some (some (some g)))) ⊓ memF v0 v2))) ⊓
    allF (Formula.imp (memF v0 v1)
      (exF (edgeF v0 v3 (some (some (some (some r)))) ⊓
        edgeF v0 v1 (some (some (some (some g))))))))))

lemma rcoherent : (coherentF i j).Realize v ↔ Coherent (v i) (v j) := by
  simp only [coherentF, Coherent, Edge, rall, rex, Formula.realize_imp,
    Formula.realize_inf, redge, rmem, v0, v1, v2, v3, ev0, ev1]

noncomputable def collapseF : F (Args 1) :=
  exF (edgeF v2 v0 (some (some (some 0)))) ⊓
    exF (edgeF v2 v1 v0 ⊓ coherentF (some (some (some 0))) v0)

lemma rcollapse {R x y : D κ} :
    collapseF.Realize (extV y (extV x (fun _ => R))) ↔ Collapse R x y := by
  simp only [collapseF, Collapse, rex, Formula.realize_inf, redge,
    rcoherent, v0, v1, v2, ev0, ev1, Edge]

abbrev Ix (κ : Ordinal.{u}) := Set.Iio κ

noncomputable def ordD (i : Ix κ) : D κ :=
  ⟨i.1.toZFSet, mem_vonNeumann.mpr (by rw [Ordinal.rank_toZFSet]; exact i.2)⟩

lemma ordD_mem (i : Ix κ) (z : D κ) :
    z.1 ∈ (ordD i).1 ↔ ∃ j : Ix κ, j < i ∧ z = ordD j := by
  change z.1 ∈ i.1.toZFSet ↔ _
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨⟨a,ha.trans i.2⟩,ha,Subtype.ext e.symm⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.1,hj,rfl⟩

def Codes (R : D κ) (c : Ix κ → D κ) : Prop :=
  ∀ x y, Edge R x y ↔ ∃ i j, i < j ∧ x = c i ∧ y = c j

variable {c : Ix κ → D κ} {R G : D κ}

lemma collapse_sound (hc : Function.Injective c) (hr : Codes R c) (hg : Coherent R G)
    (i : Ix κ) (y : D κ) (hy : Edge G (c i) y) : y = ordD i := by
  induction i using (wellFounded_lt (α := ↥(Ix κ))).induction generalizing y with
  | h i ih =>
    obtain ⟨forth,back⟩ := hg _ _ hy
    apply Subtype.ext
    apply le_antisymm
    · apply subD
      intro t ht
      obtain ⟨w,hw,htw⟩ := back t ht
      obtain ⟨j,k,hjk,rfl,he⟩ := (hr _ _).mp hw
      obtain rfl := hc he
      exact (ordD_mem i t).mpr ⟨j,hjk,ih j hjk t htw⟩
    · apply subD
      intro t ht
      obtain ⟨j,hj,rfl⟩ := (ordD_mem i t).mp ht
      obtain ⟨z,hz,hzy⟩ := forth (c j) ((hr _ _).mpr ⟨j,i,hj,rfl,rfl⟩)
      rwa [← ih j hj z hz]

lemma collapse_exists (h : IsSuccLimit κ) (ha : δ < κ)
    (hc : Function.Injective c) (hb : ∀ i, rank (c i).1 < δ) (hr : Codes R c)
    (i : Ix κ) : Collapse R (c i) (ordD i) := by
  let s : Ix κ := ⟨succ i.1,h.succ_lt i.2⟩
  refine ⟨⟨c s,(hr _ _).mpr ⟨i,s,lt_succ i.1,rfl,rfl⟩⟩,?_⟩
  let r : D κ → D κ → Prop := fun x y => ∃ j ≤ i, x = c j ∧ y = ordD j
  obtain ⟨g,hg⟩ := codeRel h (max_lt ha s.2) r (by
    rintro _ _ ⟨j,hj,rfl,rfl⟩
    refine ⟨(hb j).trans_le (le_max_left _ _), ?_⟩
    change rank j.1.toZFSet < _
    rw [Ordinal.rank_toZFSet]
    exact (lt_succ_of_le (show j.1 ≤ i.1 from hj)).trans_le (le_max_right _ _))
  refine ⟨g,(hg _ _).mpr ⟨i,le_rfl,rfl,rfl⟩,?_⟩
  intro x y hxy
  obtain ⟨j,hj,rfl,rfl⟩ := (hg _ _).mp hxy
  constructor
  · intro w hw
    obtain ⟨k,l,hkl,rfl,e⟩ := (hr _ _).mp hw
    obtain rfl := hc e
    exact ⟨ordD k,(hg _ _).mpr ⟨k,hkl.le.trans hj,rfl,rfl⟩,
      (ordD_mem _ _).mpr ⟨k,hkl,rfl⟩⟩
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := (ordD_mem _ _).mp ht
    exact ⟨c k,(hr _ _).mpr ⟨k,j,hk,rfl,rfl⟩,(hg _ _).mpr ⟨k,hk.le.trans hj,rfl,rfl⟩⟩

-- A low-rank code of the entire ordering would allow replacement to
-- collect every ordinal below κ, including the rank of the collecting set.
lemma noCode (h : Worldly κ) (ha : δ < κ) (hc : Function.Injective c)
    (hb : ∀ i, rank (c i).1 < δ) : False := by
  obtain ⟨r,hr⟩ : ∃ r, Codes r c := codeRel (limit h) ha
    (fun x y => ∃ i j, i < j ∧ x = c i ∧ y = c j) (by
      rintro _ _ ⟨i,j,_,rfl,rfl⟩
      exact ⟨hb i,hb j⟩)
  obtain ⟨b,hb'⟩ := h.replacement 1 collapseF (fun _ => r) (vn ha) (by
    intro x y z hy hz
    obtain ⟨⟨w,hw⟩,g,hg,hs⟩ := rcollapse.mp hy
    obtain ⟨i,j,_,rfl,_⟩ := (hr _ _).mp hw
    obtain ⟨_,g',hg',hs'⟩ := rcollapse.mp hz
    exact (collapse_sound hc hr hs i y hg).trans (collapse_sound hc hr hs' i z hg').symm)
  let i : Ix κ := ⟨rank b.1,below b⟩
  have hm : (ordD i).1 ∈ b.1 := (hb' _).mpr ⟨c i,mem_vonNeumann.mpr (hb i),
    rcollapse.mpr (collapse_exists (limit h) ha hc hb hr i)⟩
  have lt : rank i.1.toZFSet < rank b.1 := rank_lt_of_mem hm
  rw [Ordinal.rank_toZFSet] at lt
  exact (lt_irrefl _ lt)

lemma initial (h : Worldly κ) : κ.card.ord = κ := by
  by_contra he
  have ha := (ord_card_le κ).lt_of_ne he
  obtain ⟨e⟩ : Nonempty (Ix κ ≃ Ix κ.card.ord) := Cardinal.eq.mp (by
    rw [mk_Iio_ordinal, mk_Iio_ordinal, card_ord])
  let c : Ix κ → D κ := fun i => vn ((e i).2.trans ha)
  have hc : Function.Injective c := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact vonNeumann_injective (congrArg (fun x : D κ => x.1) hij)
  exact noCode h ha hc (fun i => by
    change rank (vonNeumann (e i).1) < κ.card.ord
    rw [rank_vonNeumann]
    exact (e i).2)

lemma reflectClub (h : Worldly κ) (hc : ℵ₀ < κ.cof) :
    ∃ C, ClubIn C κ ∧ ∀ θ ∈ C, Worldly θ := by
  refine ⟨_,club h hc,fun θ hθ => ?_⟩
  obtain ⟨e⟩ := elementary hθ
  exact transfer h e

end Reflection263275

open Reflection263275

theorem OMA.solution : type_of% @OMA.S_mo_263275.main := by
  refine ⟨fun _ => initial, fun _ => reflectClub, ?_⟩
  intro κ h hmin
  have hl := Ordinal.aleph0_le_cof.mpr (limit h)
  apply le_antisymm _ hl
  by_contra! hc
  obtain ⟨C,hC,hw⟩ := reflectClub h hc
  obtain ⟨θ,hθ,_⟩ := hC.2.1 0 (lt_of_le_of_lt bot_le (below h.infinity.choose))
  exact hmin θ (hC.1 hθ) (hw θ hθ)

