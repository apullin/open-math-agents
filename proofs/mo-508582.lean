import OMAStatements.S_mo_508582

-- Problem: mo-508582
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Nat.Partrec (Code)
open OMA.S_mo_508582 Encodable Denumerable

namespace Beaver

-- Use one fixed point, then specialize the first input to the enumerator index.
theorem uniformDiag : ∃ f : Code → Code, Computable f ∧
    ∀ e : Code, Halts (f e) ↔ (e.eval (encode (f e))).Dom := by
  let g (c : Code) (n : ℕ) :=
    (ofNat Code n.unpair.1).eval (encode (c.curry n.unpair.1))
  have hg : Partrec₂ g := by
    have hi : Computable fun p : Code × ℕ => p.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    exact Code.eval_part.comp ((Computable.ofNat Code).comp hi)
      (Computable.encode.comp (Code.primrec₂_curry.to_comp.comp Computable.fst hi))
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hg
  refine ⟨fun e => c.curry (encode e),
    (Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode).to_comp, ?_⟩
  intro e
  simp [Halts, Code.eval_curry, hc, g]

theorem avoid {p : Code → Prop} (hp : REPred p) (hs : ∀ c, p c → ¬ Halts c) :
    ∃ c, ¬ Halts c ∧ ¬ p c := by
  by_contra! h
  exact ComputablePred.halting_problem_not_re 0 (hp.of_eq fun c => ⟨hs c,h c⟩)

theorem reCode {α : Type} [Primcodable α] {p : α → Prop} (h : REPred p) :
    ∃ c : Code, ∀ a, (c.eval (encode a)).Dom ↔ p a := by
  unfold REPred at h
  obtain ⟨c,hc⟩ := Code.exists_code.mp h
  exact ⟨c, fun a => by simp [hc, Part.dom_iff_mem]⟩

-- Dovetail over the witness and the fuel for its recognition.
theorem reProject {α β : Type} [Primcodable α] [Denumerable β]
    {p : α × β → Prop} (hp : REPred p) : REPred fun x => ∃ y, p (x,y) := by
  obtain ⟨c,hc⟩ := reCode hp
  let test (x : α) (i : ℕ) := Code.evaln i.unpair.2 c (encode (x, ofNat β i.unpair.1))
  have ht : Computable₂ test := by
    have hi : Computable fun z : α × ℕ => z.2.unpair :=
      Computable.unpair.comp Computable.snd
    exact Code.primrec_evaln.to_comp.comp
      (((Computable.snd.comp hi).pair (Computable.const c)).pair
        (Computable.encode.comp
          (Computable.fst.pair ((Computable.ofNat β).comp (Computable.fst.comp hi)))))
  refine (Partrec.rfindOpt ht).dom_re.of_eq fun x => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i,v,hv⟩
    exact ⟨ofNat β i.unpair.1, (hc _).mp (Part.dom_iff_mem.mpr ⟨v,Code.evaln_sound hv⟩)⟩
  · rintro ⟨y,hy⟩
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp ((hc _).mpr hy)
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hv
    exact ⟨Nat.pair (encode y) k,v,by simpa [test] using hk⟩

theorem reFilter {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : REPred p) {g : α → β} (hg : Computable g)
    {q : α → Prop} (hq : PrimrecPred q) : REPred fun a => p (g a) ∧ q a := by
  have hq' := hq.computablePred.to_re
  unfold REPred at hp hq'
  refine ((hp.comp hg).bind (hq'.comp Computable.fst).to₂).dom_re.of_eq fun a => ?_
  simp [Part.dom_iff_mem]

theorem reBound (B : Set (ℕ × ℕ)) (hb : REPred fun p => p ∈ B) :
    REPred fun z : Code × (ℕ × ℕ) =>
      z.2 ∈ B ∧ encode z.1 ≤ z.2.1 ∧ ¬ (Code.evaln z.2.2 z.1 0).isSome := by
  apply reFilter hb Computable.snd
  exact (Primrec.nat_le.comp (Primrec.encode.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)).and
      (Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
        (((Primrec.snd.comp Primrec.snd).pair Primrec.fst).pair (Primrec.const 0))))
        (Primrec.const true)).not

theorem boundedRun {c : Code} {n k : ℕ} (hc : Halts c) (hn : encode c ≤ n)
    (hb : BB n ≤ k) : (Code.evaln k c 0).isSome := by
  obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hc
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp hx
  have htime : time c ≤ k := by
    refine le_trans ?_ hb
    unfold BB
    simpa using (Finset.le_sup (f := fun i => time (ofNat Code i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hmin : (Code.evaln (time c) c 0).isSome :=
    Nat.sInf_mem (s := {t | (Code.evaln t c 0).isSome})
      ⟨t, Option.isSome_iff_exists.mpr ⟨x, ht⟩⟩
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hmin
  exact Option.isSome_iff_exists.mpr ⟨y, Code.evaln_mono htime hy⟩

end Beaver

open Beaver

theorem OMA.solution : type_of% @OMA.S_mo_508582.main := by
  refine ⟨uniformDiag, ?_, ?_, ?_⟩
  · intro N H hN hH hcon
    exact avoid hN fun c hn hc => hcon c ⟨hn, hH c hc⟩
  · intro N hN hs
    have hswap : REPred fun z : Code × ℕ => z.1 ∈ N z.2 := by
      unfold REPred at hN ⊢
      exact hN.comp (Computable.snd.pair Computable.fst)
    obtain ⟨c, hc, hmiss⟩ := avoid (reProject hswap) (by
      rintro c ⟨i,hi⟩
      exact hs i c hi)
    exact ⟨c, hc, fun i hi => hmiss ⟨i,hi⟩⟩
  · intro B hB hs
    -- A sound bound certifies divergence of every covered code that misses its fuel.
    obtain ⟨c, hc, hmiss⟩ := avoid (reProject (reBound B hB)) (by
      rintro c ⟨p,hp,hn,hfail⟩ hhalt
      exact hfail (boundedRun hhalt hn (hs p hp)))
    refine ⟨encode c, fun n hn k hp => hmiss ⟨(n,k), hp, hn, ?_⟩⟩
    intro hrun
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hrun
    exact hc (Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩)

