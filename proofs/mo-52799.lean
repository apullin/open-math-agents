import OMAStatements.S_mo_52799

-- Problem: mo-52799
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_52799 Module
open scoped Classical
namespace Moving52799
variable {F I : Type} [Field F] [Algebra ℂ F] {S : Model F I}

lemma regular_scalar (P : Flag F) (c : ℂ) : 0 ≤ P.v (algebraMap ℂ F c) := by
  by_cases hc : c = 0
  · simp [hc, P.zero]
  · exact (P.scalar c hc).1.ge

lemma fixed_unique (h : S.Surface) : ∃! B, S.fixed B := by
  have one : (1 : F) ∈ S.sections S.K := by
    right
    intro i
    have hv := regular_scalar (S.flag i) 1
    rw [map_one] at hv
    exact add_nonneg hv (h.effective i)
  let A (i : I) := {m : ℤ | ∃ f ∈ S.sections S.K, f ≠ 0 ∧
    (S.flag i).v f + S.K i = m}
  have hK (i : I) : S.K i ∈ A i := by
    refine ⟨1, one, one_ne_zero, ?_⟩
    simpa using ((S.flag i).scalar 1 one_ne_zero).1
  have hn (i : I) (m : ℤ) (hm : m ∈ A i) : 0 ≤ m := by
    obtain ⟨f,hf,hf0,rfl⟩ := hm
    exact hf.resolve_left hf0 i
  have hex (i : I) : ∃ b, IsLeast (A i) b := by
    obtain ⟨b,hb,hle⟩ := Int.exists_least_of_bdd (P := fun m => m ∈ A i)
      ⟨0,hn i⟩ ⟨_,hK i⟩
    exact ⟨b,hb,fun {m} => hle m⟩
  choose b hb using hex
  have hs (i : I) (hi : b i ≠ 0) : i ∈ S.K.support := by
    apply Finsupp.mem_support_iff.mpr
    have := (hb i).2 (hK i)
    have := hn i _ (hb i).1
    omega
  refine ⟨Finsupp.onFinset S.K.support b hs, ⟨fun i => hn i _ (hb i).1, hb⟩, ?_⟩
  intro B hB
  exact Finsupp.ext fun i => (hB.2 i).unique (hb i)

variable {B : OMA.S_mo_52799.Div I}

lemma moving_bound (hb : S.fixed B) {x : F} (hx : x ∈ S.sections S.K) (hx0 : x ≠ 0)
    (i : I) : 0 ≤ (S.flag i).v x + (S.K - B) i := by
  have hu : B i ≤ (S.flag i).v x + S.K i := (hb.2 i).2 ⟨x,hx,hx0,rfl⟩
  rw [Finsupp.sub_apply]
  omega

lemma moving_nonneg (h : S.Surface) (hb : S.fixed B) (i : I) :
    0 ≤ (S.K - B) i := by
  have hs : (1 : F) ∈ S.sections S.K := by
    right
    intro j
    have hv := regular_scalar (S.flag j) 1
    rw [map_one] at hv
    exact add_nonneg hv (h.effective j)
  have hv := ((S.flag i).scalar 1 one_ne_zero).1
  rw [map_one] at hv
  simpa [hv] using moving_bound hb hs one_ne_zero i

lemma moving_pos (h : S.Surface) (hb : S.fixed B) (hp : 1 < S.pg) :
    ∃ i, 0 < (S.K - B) i := by
  by_contra! hn
  have hl : S.sections S.K ≤ Submodule.span ℂ {(1 : F)} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ Submodule.zero_mem _
    obtain ⟨c,rfl⟩ := h.constants x (fun i => by
      have := moving_bound hb hx hx0 i
      have := hn i
      omega)
    exact Submodule.mem_span_singleton.mpr ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  exact hp.not_ge ((Submodule.finrank_mono hl).trans (finrank_span_singleton one_ne_zero).le)

-- Avoid the finitely many subspaces that lose a pole.
lemma full_poles (h : S.Surface) (hb : S.fixed B) (hp : 1 < S.pg) :
    ∃ f ∈ S.sections S.K, (∀ c : ℂ, f ≠ algebraMap ℂ F c) ∧
      ∀ i, 0 < (S.K - B) i → (S.flag i).v f + (S.K - B) i = 0 := by
  let M := S.K - B
  let p (i : ↥M.support) :=
    (S.sections (M - Finsupp.single i.val 1)).comap (S.sections S.K).subtype
  have proper (i : ↥M.support) : p i ≠ ⊤ := by
    obtain ⟨x,hx,hx0,he⟩ := (hb.2 i.val).1
    intro ht
    have hx' : (⟨x,hx⟩ : S.sections S.K) ∈ p i := ht.symm ▸ Submodule.mem_top
    change x ∈ S.sections (M - Finsupp.single i.val 1) at hx'
    have hz := hx'.resolve_left hx0 i.val
    simp only [M,Finsupp.sub_apply,Finsupp.single_eq_same] at hz
    omega
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p proper
  have hmin (i : I) (hi : 0 < M i) : (S.flag i).v f.val + M i = 0 := by
    have hn := hf ⟨i,Finsupp.mem_support_iff.mpr hi.ne'⟩
    change f.val ∉ S.sections (M - Finsupp.single i 1) at hn
    have hf0 : f.val ≠ 0 := fun e => hn (e.symm ▸ Submodule.zero_mem _)
    have hb' (j : I) : 0 ≤ (S.flag j).v f.val + M j := moving_bound hb f.property hf0 j
    by_contra hne
    apply hn
    right
    intro j
    have := hb' j
    rw [Finsupp.sub_apply,Finsupp.single_apply]
    split
    · subst j
      omega
    · omega
  refine ⟨f.val, f.property, ?_, hmin⟩
  intro c hc
  obtain ⟨i,hi⟩ := moving_pos h hb hp
  have he := hmin i hi
  rw [hc] at he
  have := regular_scalar (S.flag i) c
  change 0 < M i at hi
  omega

lemma pos_add (P : Flag F) {x y : F} (hs : x + y ≠ 0)
    (hx : x = 0 ∨ 0 < P.v x) (hy : y = 0 ∨ 0 < P.v y) :
    0 < P.v (x + y) := by
  by_cases h : x = 0
  · rw [h,zero_add] at hs ⊢
    exact hy.resolve_left hs
  by_cases k : y = 0
  · rw [k,add_zero] at hs ⊢
    exact hx.resolve_left hs
  exact lt_of_lt_of_le (lt_min (hx.resolve_left h) (hy.resolve_left k)) (P.lower x y h k hs)

lemma avoid (S : Model F I) (f : F) (T : Set I) (ht : T.Finite) :
    ∃ c : ℂ, ∀ i ∈ T, (S.flag i).v (f - algebraMap ℂ F c) ≤ 0 := by
  let bad (i : I) := {c : ℂ | 0 < (S.flag i).v (f - algebraMap ℂ F c)}
  have small (i : I) : (bad i).Subsingleton := by
    intro c hc d hd
    change 0 < (S.flag i).v (f - algebraMap ℂ F c) at hc
    change 0 < (S.flag i).v (f - algebraMap ℂ F d) at hd
    by_contra hne
    have hdc := sub_ne_zero.mpr (Ne.symm hne)
    have he : (f - algebraMap ℂ F c) + (-1 : F) * (f - algebraMap ℂ F d) =
        algebraMap ℂ F (d - c) := by rw [map_sub]; ring
    have hs := he.trans_ne ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hdc)
    have hv := pos_add (S.flag i) hs (.inr hc) (by
      by_cases hz : f - algebraMap ℂ F d = 0
      · exact .inl (by rw [hz,mul_zero])
      right
      rw [((S.flag i).mul _ _ (neg_ne_zero.mpr one_ne_zero) hz).1]
      have hn := regular_scalar (S.flag i) (-1)
      rw [map_neg,map_one] at hn
      omega)
    rw [he, ((S.flag i).scalar _ hdc).1] at hv
    omega
  obtain ⟨c,hc⟩ := (ht.biUnion (t := bad) (fun i _ => (small i).finite)).exists_notMem
  exact ⟨c, fun i hi => le_of_not_gt fun e => hc (Set.mem_iUnion₂.mpr ⟨i,hi,e⟩)⟩

-- A double zero away from K forces a zero of the bracket.
lemma simple (h : S.Surface) (i : I) (hk : S.K i = 0)
    {x z : F} (hz : 0 ≤ (S.flag i).v z) (hne : S.bracket x z ≠ 0)
    (hbr : (S.flag i).v (S.bracket x z) = 0) : (S.flag i).v x ≤ 1 := by
  let P := S.flag i
  have term (a b : F) (ha : 0 < P.v a) (hb : 0 < P.v b) :
      a * S.bracket b z = 0 ∨ 0 < P.v (a * S.bracket b z) := by
    by_cases he : S.bracket b z = 0
    · exact .inl (by rw [he,mul_zero])
    have ha0 : a ≠ 0 := by intro e; simp [e,P.zero] at ha
    have hv : -S.K i ≤ P.v (S.bracket b z) :=
      (h.canonical i).2 ⟨b,z,hb.le,hz,he,rfl⟩
    right
    rw [(P.mul _ _ ha0 he).1]
    omega
  by_contra! hx
  change 1 < P.v x at hx
  have hx0 : x ≠ 0 := by intro e; simp [e,P.zero] at hx
  obtain ⟨t,ht,htv⟩ := P.uniformizer
  let u := x / t
  have hu : u ≠ 0 := div_ne_zero hx0 ht
  have htu : t * u = x := mul_div_cancel₀ _ ht
  have hv := (P.mul _ _ ht hu).1
  rw [htu] at hv
  have hu' : 0 < P.v u := by omega
  have he : t * S.bracket u z + u * S.bracket t z = S.bracket x z := by
    conv => rhs; rw [← htu]
    simp only [Model.bracket,Derivation.leibniz,smul_eq_mul]
    ring
  have hv' := pos_add P (he.trans_ne hne)
    (term t u (by omega) hu') (term u t hu' (by omega))
  rw [he] at hv'
  exact hv'.ne' hbr

lemma pole_shift (P : Flag F) {f : F} (hf : ∀ c : ℂ, f ≠ algebraMap ℂ F c)
    (c : ℂ) (hp : P.v f < 0) : P.v (f - algebraMap ℂ F c) ≤ P.v f := by
  by_cases hc : c = 0
  · simp [hc]
  have hn : algebraMap ℂ F c ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ F).injective).mpr hc
  have he := sub_add_cancel f (algebraMap ℂ F c)
  have hf0 : f ≠ 0 := by simpa using hf 0
  have hv := P.lower _ _ (sub_ne_zero.mpr (hf c)) hn (he.trans_ne hf0)
  rw [he,(P.scalar c hc).1] at hv
  omega

lemma reduced (h : S.Surface) (hb : S.fixed B) (hp : 1 < S.pg) :
    ∃ (g : F) (D : OMA.S_mo_52799.Div I), g ≠ 0 ∧ S.meet D = S.meet (S.K - B) ∧
      (∀ i, D i = (S.flag i).v g + (S.K - B) i) ∧
      ∀ i ∈ D.support, S.K i = 0 ∧ 0 < S.deg i ∧ (S.flag i).v g = 1 ∧ D i = 1 := by
  obtain ⟨f,hf,hfc,hpole⟩ := full_poles h hb hp
  obtain ⟨z,hz⟩ := h.frame f hfc
  have hz0 : z ≠ 0 := by
    intro he
    simp [Model.bracket,he] at hz
  obtain ⟨Z,_,hZ⟩ := h.principal z hz0
  obtain ⟨A,_,hA⟩ := h.principal _ hz
  let T : Set I := {i | S.deg i = 0} ∪ ↑S.K.support ∪ ↑Z.support ∪ ↑A.support
  have ht : T.Finite := ((h.exceptional.union S.K.support.finite_toSet).union
    Z.support.finite_toSet).union A.support.finite_toSet
  obtain ⟨c,hc⟩ := avoid S f T ht
  let g := f - algebraMap ℂ F c
  have hg : g ≠ 0 := sub_ne_zero.mpr (hfc c)
  have hgK : g ∈ S.sections S.K :=
    (S.sections S.K).sub_mem hf (Or.inr fun i =>
      add_nonneg (regular_scalar _ _) (h.effective i))
  have he : S.bracket g z = S.bracket f z := by
    simp [g,Model.bracket,Derivation.map_algebraMap]
  obtain ⟨G,hmeet,hG⟩ := h.principal g hg
  refine ⟨g,G + (S.K - B),hg,by rw [map_add,hmeet,zero_add],
    fun i => by rw [Finsupp.add_apply,hG],?_⟩
  intro i hi
  have hn := Finsupp.mem_support_iff.mp hi
  rw [Finsupp.add_apply,hG] at hn
  have hpos := lt_of_le_of_ne (moving_bound hb hgK hg i) (Ne.symm hn)
  have hm : (S.K - B) i = 0 := by
    by_contra hm
    have hm' := lt_of_le_of_ne (moving_nonneg h hb i) (Ne.symm hm)
    have hv := hpole i hm'
    have hu : (S.flag i).v g ≤ (S.flag i).v f := pole_shift _ hfc c (by omega)
    omega
  rw [hm,add_zero] at hpos
  have hnt : i ∉ T := fun hit => hpos.not_ge (hc i hit)
  simp only [T,Set.mem_union,Set.mem_setOf_eq,Finset.mem_coe,
    Finsupp.mem_support_iff,not_or,not_not] at hnt
  obtain ⟨⟨⟨hd,hk⟩,hzv⟩,ha⟩ := hnt
  rw [hZ] at hzv
  rw [hA,← he] at ha
  have hu := simple h i hk hzv.ge (he.trans_ne hz) ha
  have hv : (S.flag i).v g = 1 := by omega
  exact ⟨hk,Nat.pos_of_ne_zero hd,hv,by rw [Finsupp.add_apply,hG,hv,hm,add_zero]⟩

-- The subspace at a given step of the flag filtration.
noncomputable def cut (P : Flag F) (b : ℤ) : Submodule ℂ F where
  carrier := {x | x = 0 ∨ 0 < P.v x ∨ 0 = P.v x ∧ b ≤ P.w x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hx0 : x = 0
    · simpa [hx0] using hy
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    by_cases hs : x+y = 0
    · exact Or.inl hs
    exact Or.inr (P.lower₂ x y hx0 hy0 hs 0 b (hx.resolve_left hx0) (hy.resolve_left hy0))
  smul_mem' := by
    intro c x hx
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    by_cases hx0 : x = 0
    · exact Or.inl (by simp [hx0])
    right
    have hn := (map_ne_zero_iff _ (algebraMap ℂ F).injective).mpr hc
    obtain ⟨hv,hw⟩ := P.mul _ _ hn hx0
    rw [Algebra.smul_def,hv,hw,(P.scalar c hc).1,(P.scalar c hc).2,zero_add,zero_add]
    exact hx.resolve_left hx0

lemma one_step (P : Flag F) (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (b : ℤ) (hl : U ≤ cut P b) :
    finrank ℂ U ≤ finrank ℂ (U ⊓ cut P (b+1) : Submodule ℂ F) + 1 := by
  let V := U ⊓ cut P (b+1)
  haveI : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (show V ≤ U from inf_le_left)
  have outside (x : F) (hx : x ∈ U) (hn : x ∉ V) :
      x ≠ 0 ∧ P.v x = 0 ∧ P.w x = b := by
    have ha := hl hx
    have hb : x ∉ cut P (b+1) := fun h => hn ⟨hx,h⟩
    change x = 0 ∨ 0 < P.v x ∨ 0 = P.v x ∧ b ≤ P.w x at ha
    change ¬ (x = 0 ∨ 0 < P.v x ∨ 0 = P.v x ∧ b+1 ≤ P.w x) at hb
    have h0 : x ≠ 0 := fun e => hb (.inl e)
    have h1 := ha.resolve_left h0
    have h2 := fun e => hb (Or.inr e)
    exact ⟨h0,by omega,by omega⟩
  by_cases he : U ≤ V
  · exact (Submodule.finrank_mono he).trans (Nat.le_succ _)
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp (show ¬ (U : Set F) ⊆ V from he)
  obtain ⟨hy0,hyv,hyw⟩ := outside y hy hn
  have hle : U ≤ V ⊔ Submodule.span ℂ {y} := by
    intro x hx
    by_cases hm : x ∈ V
    · exact (show V ≤ V ⊔ Submodule.span ℂ {y} from le_sup_left) hm
    obtain ⟨hx0,hxv,hxw⟩ := outside x hx hm
    obtain ⟨c,hc⟩ := P.cancel x y hx0 hy0 (hxv.trans hyv.symm) (hxw.trans hyw.symm)
    refine Submodule.mem_sup.mpr ⟨x - c • y, ⟨U.sub_mem hx (U.smul_mem c hy), ?_⟩,
      c • y, Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
    rw [hxv,hxw] at hc
    exact hc.imp_right fun e => e.imp_right fun a => ⟨a.1,by omega⟩
  have ha := Submodule.finrank_mono hle
  have hb := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℂ {y})
  rw [finrank_span_singleton hy0] at hb
  change finrank ℂ U ≤ finrank ℂ V + 1
  omega

-- Discard at most one dimension per possible second order.
lemma shrink (P : Flag F) (n : ℕ) (b : ℤ) (U : Submodule ℂ F)
    [FiniteDimensional ℂ U] (hl : U ≤ cut P b)
    (hu : ∀ x ∈ U, x ≠ 0 → P.v x = 0 → P.w x < b + n) :
    ∃ V : Submodule ℂ F, V ≤ U ∧ finrank ℂ U ≤ finrank ℂ V + n ∧
      ∀ x ∈ V, x ≠ 0 → 0 < P.v x := by
  induction n generalizing U b with
  | zero =>
    refine ⟨U,le_rfl,le_rfl,?_⟩
    intro x hx hx0
    rcases (hl hx).resolve_left hx0 with e | ⟨e,hw⟩
    · exact e
    · have := hu x hx hx0 e.symm
      omega
  | succ n ih =>
    let W := U ⊓ cut P (b+1)
    have hw : W ≤ U := inf_le_left
    haveI := Submodule.finiteDimensional_of_le hw
    obtain ⟨V,hv,hfin,hpos⟩ := ih (b+1) W inf_le_right (by
      intro x hx hx0 he
      have := hu x (hw hx) hx0 he
      omega)
    have hstep : finrank ℂ U ≤ finrank ℂ W + 1 := one_step P U b hl
    exact ⟨V,hv.trans hw,by omega,hpos⟩

lemma at_prime (h : S.Surface) (i : I) (hk : S.K i = 0) (U : Submodule ℂ F)
    (hU : U ≤ S.sections S.K) :
    ∃ V : Submodule ℂ F, V ≤ U ∧ finrank ℂ U ≤ finrank ℂ V + (S.deg i + 1) ∧
      ∀ x ∈ V, x ≠ 0 → 0 < (S.flag i).v x := by
  haveI := h.finite
  haveI := Submodule.finiteDimensional_of_le hU
  let P := S.flag i
  have regular (x : F) (hx : x ∈ U) (hx0 : x ≠ 0) : 0 ≤ P.v x := by
    simpa [hk] using (hU hx).resolve_left hx0 i
  have diam (x y : F) (hx : x ∈ U) (hy : y ∈ U) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
      (ex : P.v x = 0) (ey : P.v y = 0) : P.w x - P.w y ≤ S.deg i := by
    have hw : S.width i (S.deg i) := (h.restriction i).1
    simpa using hw 1 one_pos x (by simpa using hU hx) y (by simpa using hU hy)
      hx0 hy0 (by simpa [hk] using ex)
      (by simpa [hk] using ey)
  let A (a : ℤ) := ∃ x ∈ U, x ≠ 0 ∧ P.v x = 0 ∧ P.w x = a
  by_cases hex : ∃ a, A a
  · have hlow : ∃ b, ∀ a, A a → b ≤ a := by
      obtain ⟨_,x,hx,hx0,ex,_⟩ := hex
      refine ⟨P.w x - S.deg i, ?_⟩
      rintro _ ⟨y,hy,hy0,ey,rfl⟩
      have := diam x y hx hy hx0 hy0 ex ey
      omega
    obtain ⟨b,⟨y,hy,hy0,ey,hyb⟩,hmin⟩ := Int.exists_least_of_bdd hlow hex
    apply shrink P _ b U
    · intro x hx
      by_cases hx0 : x = 0
      · exact .inl hx0
      right
      rcases (regular x hx hx0).eq_or_lt with e | e
      · exact .inr ⟨e,hmin _ ⟨x,hx,hx0,e.symm,rfl⟩⟩
      · exact .inl e
    · intro x hx hx0 ex
      have := diam x y hx hy hx0 hy0 ex ey
      omega
  · refine ⟨U,le_rfl,Nat.le_add_right _ _,?_⟩
    intro x hx hx0
    exact (regular x hx hx0).lt_of_ne fun e => hex ⟨_,x,hx,hx0,e.symm,rfl⟩

lemma at_primes (h : S.Surface) (s : Finset I)
    (hs : ∀ i ∈ s, S.K i = 0 ∧ 0 < S.deg i) :
    ∃ V : Submodule ℂ F, V ≤ S.sections S.K ∧
      S.pg ≤ finrank ℂ V + 2 * ∑ i ∈ s, S.deg i ∧
      ∀ i ∈ s, ∀ x ∈ V, x ≠ 0 → 0 < (S.flag i).v x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S.sections S.K, le_rfl, by simp [Model.pg], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨hk,hd⟩ := hs i (Finset.mem_insert_self _ _)
    obtain ⟨U,hU,hfin,hpos⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨V,hV,hfin',hpos'⟩ := at_prime h i hk U hU
    refine ⟨V,hV.trans hU,?_,?_⟩
    · rw [Finset.sum_insert hi]
      omega
    · intro j hj x hx hx0
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hpos' x hx hx0
      · exact hpos j hj x (hV hx) hx0

lemma ratio (h : S.Surface) {x g : F} (hx : x ≠ 0) (hg : g ≠ 0)
    (hle : ∀ i, (S.flag i).v g ≤ (S.flag i).v x) :
    x ∈ Submodule.span ℂ {g} := by
  have hr (i : I) : 0 ≤ (S.flag i).v (x / g) := by
    have he := ((S.flag i).mul _ _ (div_ne_zero hx hg) hg).1
    rw [div_mul_cancel₀ _ hg] at he
    have := hle i
    omega
  obtain ⟨c,hc⟩ := h.constants _ hr
  exact Submodule.mem_span_singleton.mpr ⟨c,by rw [Algebra.smul_def,← hc,div_mul_cancel₀ _ hg]⟩

lemma pg_bound (h : S.Surface) (hb : S.fixed B) (hp : 1 < S.pg) :
    (S.pg : ℤ) ≤ 1 + 2 * S.meet (S.K - B) := by
  obtain ⟨g,D,hg,hm,hD,hs⟩ := reduced h hb hp
  obtain ⟨V,hV,hfin,hpos⟩ := at_primes h D.support
    (fun i hi => ⟨(hs i hi).1,(hs i hi).2.1⟩)
  have line : V ≤ Submodule.span ℂ {g} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ Submodule.zero_mem _
    apply ratio h hx0 hg
    intro i
    by_cases hi : i ∈ D.support
    · rw [(hs i hi).2.2.1]
      exact hpos i hi x hx hx0
    · have hz := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)
      rw [hD] at hz
      have := moving_bound hb (hV hx) hx0 i
      omega
  have hdim := Submodule.finrank_mono line
  rw [finrank_span_singleton hg] at hdim
  have hsum : S.meet D = ((∑ i ∈ D.support, S.deg i : ℕ) : ℤ) := by
    change (∑ i ∈ D.support, D i * (S.deg i : ℤ)) = _
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(hs i hi).2.2.2,one_mul]
  rw [← hm,hsum]
  exact_mod_cast (show S.pg ≤ 1 + 2 * ∑ i ∈ D.support, S.deg i by omega)

end Moving52799

theorem OMA.solution : type_of% @OMA.S_mo_52799.main := by
  intro F I _ _ S h hp
  refine ⟨Moving52799.fixed_unique h, ?_⟩
  intro B hb
  have hu := Moving52799.pg_bound h hb hp
  dsimp only [Model.canonicalSquare, Model.euler, Model.signature]
  omega

