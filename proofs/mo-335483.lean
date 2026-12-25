import OMAStatements.S_mo_335483

-- Problem: mo-335483
-- Credit: @apullin

open Cardinal Set OMA.S_mo_335483

namespace LadderProof

variable {lam : Cardinal.{0}} {S : Set Ordinal.{0}} {c : Ordinal.{0} → Set Ordinal.{0}}
  {α δ : Ordinal.{0}}

lemma bounded {A : Set Ordinal.{0}} (hα : α.cof = lam.ord.cof)
    (ha : A ⊆ Iio α) (hs : OMA.S_mo_335483.Small lam A) :
    ∃ b < α, ∀ x ∈ A, x < b := by
  let f : A → Iio α := fun x => ⟨x, ha x.property⟩
  have hn : ¬ IsCofinal (range f) := by
    intro h
    have hh := (Order.cof_le h).trans (mk_range_le (f := f))
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hα] at hh
    exact hs.not_ge hh
  unfold IsCofinal at hn
  push Not at hn
  obtain ⟨b, hb⟩ := hn
  exact ⟨b, b.property, fun x hx => hb (f ⟨x,hx⟩) (mem_range_self _)⟩

lemma positive (hl : ℵ₀ ≤ lam) (hα : α.cof = lam.ord.cof) : 0 < α := by
  rw [← Ordinal.cof_pos, hα, Ordinal.cof_pos]
  exact pos_of_ne_zero (isSuccLimit_ord hl).ne_zero

lemma ladder_exists (hS : S ⊆ CofSet lam) : ∃ c, LadderSystem lam S c := by
  choose f hf using fun a : Ordinal.{0} => Ordinal.exists_isFundamentalSeq (o := a) rfl
  refine ⟨fun a => range (fun i => (f a i).val), ?_⟩
  intro a ha
  have co : ∀ b < a, ∃ i, b ≤ (f a i).val := by
    intro b hb
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (hf a).isCofinal_range ⟨b, hb⟩
    exact ⟨i, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (f a i).property
  · intro b hb
    obtain ⟨i, hi⟩ := co b hb
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  · intro b hb
    obtain ⟨i, hi⟩ := co b hb
    let g : Iio i.val → Ordinal.{0} := fun j =>
      (f a ⟨j, (mem_Iio.mp j.property).trans i.property⟩).val
    have hs : range (fun j => (f a j).val) ∩ Iio b ⊆ range g := by
      rintro _ ⟨⟨j, rfl⟩, hj⟩
      have hji : j < i := (hf a).strictMono.lt_iff_lt.mp ((mem_Iio.mp hj).trans_le hi)
      exact ⟨⟨j, hji⟩, rfl⟩
    apply ((mk_le_mk_of_subset hs).trans mk_range_le).trans_lt
    rw [mk_Iio_ordinal, lift_lt, ← (hS ha).2, ← lt_ord]
    exact i.property

lemma obstruction (hS : S ⊆ CofSet lam) (hw : WeakDiamond lam S)
    (hc : LadderSystem lam S c) :
    ∃ g : Ordinal.{0} → Bool, ∀ F : Ordinal.{0} → Bool,
      StatIn (Order.succ lam).ord {a ∈ S |
        ¬ OMA.S_mo_335483.Small lam {x ∈ c a | F x ≠ g a}} := by
  classical
  let E (a : Ordinal.{0}) (F : Ordinal.{0} → Bool) (v : Bool) :=
    {x ∈ c a ∩ Iio a | F x ≠ v}
  let P (a : Ordinal.{0}) (F : Ordinal.{0} → Bool) :=
    decide (OMA.S_mo_335483.Small lam (E a F false))
  have hp : ∀ a F G, (∀ x < a, F x = G x) → P a F = P a G := by
    intro a F G he
    have eq : E a F false = E a G false := by
      ext x
      simp only [E, mem_setOf_eq, mem_inter_iff, mem_Iio]
      by_cases hx : x < a
      · rw [he x hx]
      · simp [hx]
    simp only [P, eq]
  obtain ⟨g, hg⟩ := hw P hp
  refine ⟨g, fun F C hC => ?_⟩
  obtain ⟨a, ⟨ha, he⟩, haC⟩ := hg F C hC
  refine ⟨a, ⟨ha, ?_⟩, haC⟩
  intro hs
  have hsub := (hc a ha).1
  obtain ⟨b, hb, hb'⟩ := bounded (hS ha).2 (fun _ hx => hsub hx.1) hs
  rw [← he] at hs hb'
  by_cases h : OMA.S_mo_335483.Small lam (E a F false)
  · obtain ⟨d, hd, hd'⟩ := bounded (hS ha).2 (fun _ hx => hx.1.2) h
    obtain ⟨x, hx, hl⟩ := (hc a ha).2.1 _ (max_lt hb hd)
    have heq : F x = false := by
      by_contra hn
      exact (hd' x ⟨⟨hx, hsub hx⟩, hn⟩).not_ge ((le_max_right _ _).trans hl)
    exact (hb' x ⟨hx, by simp [P, h, heq]⟩).not_ge ((le_max_left _ _).trans hl)
  · apply h
    have hP : P a F = false := by simp [P, h]
    rw [hP] at hs
    unfold E
    rwa [inter_eq_self_of_subset_left hsub]

lemma weak (hd : Diamond lam S) : WeakDiamond lam S := by
  obtain ⟨h, hh⟩ := hd
  intro P hp
  refine ⟨fun a => P a (h a), fun F C hC => ?_⟩
  obtain ⟨a, ⟨ha, he⟩, haC⟩ := hh F C hC
  exact ⟨a, ⟨ha, hp a F (h a) he⟩, haC⟩

lemma product_colors (hS : S ⊆ CofSet lam) (hc : LadderSystem lam S c)
    (hu : ConstUnif Bool lam S c) (Θ : Type) (ht : #Θ < lam.ord.cof) :
    ConstUnif (Θ → Bool) lam S c := by
  intro g
  choose F hF using fun i : Θ => hu (fun a => g a i)
  refine ⟨fun x i => F i x, ?_⟩
  intro a ha
  have he : ∀ i, ∃ b < a, ∀ x ∈ {x ∈ c a | F i x ≠ g a i}, x < b :=
    fun i => bounded (hS ha).2 (fun _ hx => (hc a ha).1 hx.1) (hF i a ha)
  choose b hb he' using he
  have hlt : (⨆ i, b i + 1) < a :=
    Ordinal.iSup_add_one_lt_of_lt_cof (by rwa [(hS ha).2]) hb
  refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) ((hc a ha).2.2 _ hlt)
  intro x hx
  refine ⟨hx.1, ?_⟩
  by_contra hn
  apply hx.2
  funext i
  by_contra hi
  exact hn ((he' i x ⟨hx.1, hi⟩).trans (Ordinal.lt_iSup_add_one b i))

def Trim (S : Set Ordinal.{0}) (c : Ordinal.{0} → Set Ordinal.{0}) (δ : Ordinal.{0}) : Prop :=
  ∃ d : Ordinal.{0} → Ordinal.{0}, (∀ a ∈ S, a < δ → d a < a) ∧
    ∀ a ∈ S, a < δ → ∀ b ∈ S, b < δ →
      ∀ x ∈ c a, d a ≤ x → x ∈ c b → d b ≤ x → a = b

lemma trim_succ (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam) (hc : LadderSystem lam S c)
    (ih : Trim S c δ) : Trim S c (δ + 1) := by
  classical
  obtain ⟨d, hd, huniq⟩ := ih
  have cut : ∀ a ∈ S, a < δ + 1 → ∃ r < a,
      a < δ → d a ≤ r ∧ (δ ∈ S → ∀ x ∈ c δ ∩ Iio a, x < r) := by
    intro a ha _
    by_cases h : a < δ
    · by_cases hδ : δ ∈ S
      · obtain ⟨b, hb, he⟩ := bounded (hS ha).2 inter_subset_right ((hc δ hδ).2.2 a h)
        refine ⟨max (d a) b, max_lt (hd a ha h) hb, fun _ => ⟨le_max_left _ _, ?_⟩⟩
        exact fun _ x hx => (he x hx).trans_le (le_max_right _ _)
      · exact ⟨d a, hd a ha h, fun _ => ⟨le_rfl, fun h' => (hδ h').elim⟩⟩
    · exact ⟨0, positive hl (hS ha).2, fun h' => (h h').elim⟩
  choose! r hr he using cut
  refine ⟨r, hr, ?_⟩
  intro a ha haδ b hb hbδ x hxa hax hxb hbx
  rcases (Order.lt_succ_iff.mp haδ).eq_or_lt with rfl | ha'
  · rcases (Order.lt_succ_iff.mp hbδ).eq_or_lt with h | hb'
    · exact h.symm
    · exact ((he b hb hbδ hb').2 ha x ⟨hxa, (hc b hb).1 hxb⟩).not_ge hbx |>.elim
  · rcases (Order.lt_succ_iff.mp hbδ).eq_or_lt with rfl | hb'
    · exact ((he a ha haδ ha').2 hb x ⟨hxb, (hc a ha).1 hxa⟩).not_ge hax |>.elim
    · exact huniq a ha ha' b hb hb' x hxa ((he a ha haδ ha').1.trans hax)
        hxb ((he b hb hbδ hb').1.trans hbx)

lemma club_gap (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam) {C : Set Ordinal.{0}}
    (hC : ClubIn δ C) (hdis : Disjoint C S) (ha : α ∈ S) (haδ : α < δ) :
    ∃ r < α, ∀ x, r ≤ x → x < α →
      {y ∈ C | x < y} = {y ∈ C | α < y} := by
  have hn : α ∉ C := fun h => disjoint_left.mp hdis h ha
  have ng := mt (hC.2.2 α haδ (positive hl (hS ha).2).ne') hn
  push Not at ng
  obtain ⟨r, hr, hg⟩ := ng
  refine ⟨r, hr, fun x hrx hxa => ?_⟩
  ext y
  simp only [mem_setOf_eq]
  refine ⟨fun hy => ⟨hy.1, ?_⟩, fun hy => ⟨hy.1, hxa.trans hy.2⟩⟩
  exact (hg y hy.1 (hrx.trans_lt hy.2)).lt_of_ne (by rintro rfl; exact hn hy.1)

lemma trim_limit (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam) (hc : LadderSystem lam S c)
    {C : Set Ordinal.{0}} (hC : ClubIn δ C) (hdis : Disjoint C S)
    (ih : ∀ t < δ, Trim S c t) : Trim S c δ := by
  classical
  let q (a : Ordinal.{0}) := sInf {y ∈ C | a < y}
  have hq : ∀ a ∈ S, a < δ → a < q a ∧ q a < δ := by
    intro a ha haδ
    obtain ⟨y, hy, hay⟩ := hC.2.1 a haδ
    have hy' : a < y := hay.lt_of_ne (by rintro rfl; exact disjoint_left.mp hdis hy ha)
    have hm : q a ∈ {z ∈ C | a < z} := csInf_mem ⟨y, hy, hy'⟩
    exact ⟨hm.2, hC.1 hm.1⟩
  choose! r hr he using fun a ha haδ => club_gap hl hS hC hdis (α := a) ha haδ
  unfold Trim at ih
  choose! d hd hu using ih
  refine ⟨fun a => max (r a) (d (q a) a), ?_, ?_⟩
  · intro a ha haδ
    obtain ⟨h, h'⟩ := hq a ha haδ
    exact max_lt (hr a ha haδ) (hd _ h' a ha h)
  · intro a ha haδ b hb hbδ x hxa hax hxb hbx
    obtain ⟨haq, hqδ⟩ := hq a ha haδ
    have hbq := (hq b hb hbδ).1
    obtain ⟨hra, hda⟩ := max_le_iff.mp hax
    obtain ⟨hrb, hdb⟩ := max_le_iff.mp hbx
    have eq : q b = q a :=
      congrArg sInf ((he b hb hbδ x hrb ((hc b hb).1 hxb)).symm.trans
        (he a ha haδ x hra ((hc a ha).1 hxa)))
    rw [eq] at hbq hdb
    exact hu _ hqδ a ha haq b hb hbq x hxa hda hxb hdb

lemma trim_all (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam) (hc : LadderSystem lam S c)
    (hn : NonReflecting lam S) (hδ : δ < (Order.succ lam).ord) : Trim S c δ := by
  induction δ using Ordinal.limitRecOn with
  | zero =>
    exact ⟨id, fun a _ ha => (not_lt_of_ge bot_le ha).elim,
      fun a _ ha => (not_lt_of_ge bot_le ha).elim⟩
  | add_one o ih =>
    exact trim_succ hl hS hc (ih ((Order.lt_succ o).trans hδ))
  | limit o ho ih =>
    obtain ⟨C, hC, hdis⟩ := hn o hδ ho
    exact trim_limit hl hS hc hC hdis (fun t ht => ih t ht (ht.trans hδ))

lemma disjoint_tails (ht : Trim S c δ) :
    ∃ d : Ordinal.{0} → Ordinal.{0}, (∀ a ∈ S, a < δ → d a < a) ∧
      ∀ a ∈ S, ∀ b ∈ S, a < δ → b < δ → a ≠ b →
        Disjoint (c a \ Iio (d a)) (c b \ Iio (d b)) := by
  obtain ⟨d, hd, hu⟩ := ht
  refine ⟨d, hd, ?_⟩
  intro a ha b hb haδ hbδ hne
  apply disjoint_left.mpr
  intro x hx hy
  exact hne (hu a ha haδ b hb hbδ x hx.1 (le_of_not_gt hx.2) hy.1 (le_of_not_gt hy.2))

lemma uniformize (hc : LadderSystem lam S c) (ht : Trim S c δ)
    (X : Type) (f : Ordinal.{0} → Ordinal.{0} → X) :
    ∃ F, Uniformizes lam {a ∈ S | a < δ} c f F := by
  classical
  obtain ⟨d, hd, hu⟩ := ht
  let T (x a : Ordinal.{0}) := a ∈ S ∧ a < δ ∧ x ∈ c a ∧ d a ≤ x
  have owner : ∀ x, (∃ a, T x a) → ∃ a, T x a := fun _ h => h
  choose! p hp using owner
  refine ⟨fun x => f (p x) x, ?_⟩
  rintro a ⟨ha, haδ⟩
  refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) ((hc a ha).2.2 _ (hd a ha haδ))
  rintro x ⟨hx, hne⟩
  refine ⟨hx, ?_⟩
  by_contra hn
  have hax : d a ≤ x := le_of_not_gt hn
  obtain ⟨hb, hbδ, hy, hbx⟩ := hp x ⟨a, ha, haδ, hx, hax⟩
  exact hne (congrArg (fun b => f b x) (hu (p x) hb hbδ a ha haδ x hy hbx hx hax))

lemma exclude (hS : S ⊆ CofSet lam) (hu : ∀ c, LadderSystem lam S c → ConstUnif Bool lam S c) :
    ¬ WeakDiamond lam S ∧ ¬ Diamond lam S := by
  suffices hn : ¬ WeakDiamond lam S from ⟨hn, fun hd => hn (weak hd)⟩
  intro hw
  obtain ⟨c, hc⟩ := ladder_exists hS
  obtain ⟨g, hg⟩ := obstruction hS hw hc
  obtain ⟨F, hF⟩ := hu c hc g
  have hC : ClubIn (Order.succ lam).ord (Iio (Order.succ lam).ord) :=
    ⟨Subset.rfl, fun b hb => ⟨b, hb, le_rfl⟩, fun _ he _ _ => he⟩
  obtain ⟨a, ⟨ha, hbad⟩, _⟩ := hg F _ hC
  exact hbad (hF a ha)

end LadderProof

open LadderProof

theorem OMA.solution : type_of% @OMA.S_mo_335483.main := by
  intro lam hl S hS
  refine ⟨fun hw _ hc => obstruction hS hw hc, weak,
    fun _ => ⟨ladder_exists hS, exclude hS⟩, fun _ hc hu => product_colors hS hc hu, ?_⟩
  intro hn c hc δ hδ
  have ht := trim_all hl hS hc hn hδ
  exact ⟨disjoint_tails ht, fun X f _ => uniformize hc ht X f⟩
