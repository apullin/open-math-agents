import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1

-- Proof of RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1
-- Credit: @apullin
-- Self-contained verified binary-resolution refutation of baseF ++ cube1.

namespace OMA.RamseyH1Refutation

def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

private lemma land_comm_aux (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private lemma lor_comm_aux (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private lemma testBit_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0

private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']

def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none

private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp

theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_aux _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_aux]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_aux p2 p1, lor_comm_aux n2 n1, hcomm] at hsym
        exact hsym

inductive CTree (α : Type) where
  | leaf (v : α)
  | node (l r : CTree α)

def CTree.mkD {α : Type} (x : α) : Nat → CTree α
  | 0 => .leaf x
  | d + 1 => let sub := CTree.mkD x d; .node sub sub

def CTree.get {α : Type} : CTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)

def CTree.set {α : Type} : CTree α → Nat → α → CTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)

def CTree.All {α : Type} (P : α → Prop) : CTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

private lemma CTree.all_mkD {α : Type} {P : α → Prop} {x : α} (hx : P x) :
    ∀ d, (CTree.mkD x d).All P
  | 0 => hx
  | d + 1 => ⟨CTree.all_mkD hx d, CTree.all_mkD hx d⟩

private lemma CTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : CTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold CTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _

private lemma CTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : CTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold CTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩

def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)

def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []

private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2

private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

def loadTreeAux {α : Type} : CTree α → Nat → List α → CTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : CTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (CTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (CTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : CTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (CTree.mkD c0 depth) 0
      (CTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)

def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)

def runChain (bits mask perChunkM1 : Nat) (t : CTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f

private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : CTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h

def replay (bits mask perChunkM1 : Nat) (tree : CTree (Nat × Nat))
    (stream : BitStream) (steps chainFuel : Nat) : Option (CTree (Nat × Nat)) :=
  match steps with
  | 0 => some tree
  | n + 1 =>
    match stream.next bits mask perChunkM1 with
    | none => none
    | some (0, _) => none
    | some (dest + 1, st1) =>
      match st1.next bits mask perChunkM1 with
      | none => none
      | some (0, _) => none
      | some (first + 1, st2) =>
        match runChain bits mask perChunkM1 tree st2 (tree.get first) chainFuel with
        | none => none
        | some (clause, st3) =>
          replay bits mask perChunkM1 (tree.set dest clause) st3 n chainFuel

theorem replay_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps tree stream fuel result, tree.All (validCl a) →
      replay bits mask perChunkM1 tree stream steps fuel = some result → result.All (validCl a)
  | 0, _, _, _, _, hin, h => by
      simp only [replay, Option.some.injEq] at h
      exact h ▸ hin
  | n + 1, tree, stream, fuel, result, hin, h => by
      unfold replay at h
      cases hd : stream.next bits mask perChunkM1 with
      | none => rw [hd] at h; cases h
      | some d =>
        rcases d with ⟨dest, st1⟩
        rw [hd] at h
        cases dest with
        | zero => cases h
        | succ dest =>
          dsimp only at h
          cases hf : st1.next bits mask perChunkM1 with
          | none => rw [hf] at h; cases h
          | some f =>
            rcases f with ⟨first, st2⟩
            rw [hf] at h
            cases first with
            | zero => cases h
            | succ first =>
              dsimp only at h
              cases hc : runChain bits mask perChunkM1 tree st2 (tree.get first) fuel with
              | none => rw [hc] at h; cases h
              | some x =>
                rcases x with ⟨clause, st3⟩
                rw [hc] at h
                have hcl := runChain_sound hin fuel st2 (tree.get first) clause st3
                  (tree.get_all hin first) hc
                exact replay_sound n (tree.set dest clause) st3 fuel result
                  (tree.set_all hin dest clause hcl) h

def checkRefutation (depth bits mask perChunkM1 steps fuel baseMask : Nat)
    (F units : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask baseMask F ++ units) with
  | none => false
  | some tree =>
    match replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => false
    | some result =>
      let fin := result.get 0
      Nat.beq fin.1 0 && Nat.beq fin.2 0

theorem checkRefutation_sound {a : Nat → Bool} {depth bits mask perChunkM1 steps fuel baseMask : Nat}
    {F units : List (Nat × Nat)} {chunks : List Nat}
    (hF : ∀ cl ∈ F, validCl a cl) (hU : ∀ cl ∈ units, validCl a cl)
    (h : checkRefutation depth bits mask perChunkM1 steps fuel baseMask F units chunks = true) :
    False := by
  have hstart : ∀ cl ∈ filterMask baseMask F ++ units, validCl a cl := by
    intro cl hc
    rcases List.mem_append.mp hc with hf | hu
    · exact hF cl (mem_filterMask hf)
    · exact hU cl hu
  unfold checkRefutation at h
  cases hl : loadTree depth (filterMask baseMask F ++ units) with
  | none => rw [hl] at h; cases h
  | some tree =>
    rw [hl] at h
    dsimp only at h
    cases hr : replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => rw [hr] at h; cases h
    | some result =>
      rw [hr] at h
      dsimp only at h
      have hall := replay_sound steps tree (.mk 0 0 chunks) fuel result (loadTree_all hstart hl) hr
      have h0 := result.get_all hall 0
      rw [Bool.and_eq_true] at h
      have hp : (result.get 0).1 = 0 := Nat.eq_of_beq_eq_true h.1
      have hn : (result.get 0).2 = 0 := Nat.eq_of_beq_eq_true h.2
      obtain ⟨_, ⟨v, hv⟩⟩ := h0
      rw [hp, hn] at hv
      simp at hv

private def stream_0 : List Nat := [
  0x153a86d5700153d1522a00153d2ba5700153620d5600153a59d5500153e8150200153e285540015348911200153d09d5300153e0bd5200153e35c6b00153e4fc9f0015362555100153696d2d00153692d5000153400801,
  0x2275780054f44d5740054e9f33e40054f8d95700054e87356c0054f9252480054fa5f4bc0054f7655680054ca9a46eac800a995360740e00153dd7baf0015368b51600153dc7d580015365f4be00153e1642c00153890120,
  0x1e441483258852002a654d8530aa15000a9953801803001532a6802004002a6001002002a654d8290560a000a9f4668c800a9953a0a41400153dc8b910015324e560001532a7429852002a752ea5c002a6d00abe002a654e,
  0xa9e008018128868850d4428ac0a631a0f88115eab4588c11662ec5aac6002a654da9d53e07001004ec609d6182103dd80ad184d391e23b1755880054f825046b080000200e14a614c442e0a8000020600d01744405c0054f,
  0xa99536a7123248495915670000040b81901805a0e222542052b30001a234857b59aca002a78010048fd1da3d1855900054ca9b53aa7c0e00200801c438c904e0941081f58ea9a1f0211022121aaac0c511412001532a6d4e,
  0x194341ae570000aa95483eade00012027ad15b8000020068d11b9ddada002a78010048a9149ebad80013528751011d3500008c18437a6aad600000802704774f5a38ad400001976782f0c6056900000801b87700776b4000,
  0xaf00019132326b5dc0054e28c4ad75576000ef9dc97caea00000802006931270d5156319a2574001536a741400400e1500782d0ad2f25f85d54a1610885a976b980000608c1282843d5c80054f84b0901002142b5c4000b7,
  0x1c237d2b41d0000040141c01802ebdba31c23780054f00200a0e41d1c1086112a902604407a131c0002a7801004378702561c0002a780100400dd481202084ebd80000400c0700d7535e80000318c31de757900101578131,
  0x8193026f0ba2672fe6faf297c2665eb2f5e04ac70000a9b53aa7c140020d20b8090545e9af82482c85de4c0c9bc8889a955266cd204aef2562ee702f09bebbc0054f0020080880f4263780054f00200a0e41d1bd07c7057a,
  0x400db0c0c82f2c6600b496505a09d6182103d23cb497f5565f3c497a4cd7812b668cbc4c2f0001532a6d4ea9e0066eaef552e922cc588af159631001c0e81e21771c0002a654da9d53e070058233760840f77d38061b61,
  0x4aa4215c43101d0c10d034054ab8703873d67a9ba384462175778003a279dba0e0001532a6d4ea9f03a0a00100400e6ec175deaa47041674916609c58ac315e0845681eb18802f018030d23af0001532a6d4ea9f03a0a001,
  0xa9d53e0700100400c1202786403c882efaf8aa62c80e43f1580f4578b08680240f44504208aef001532a6d4ea9e0040100c43f0be1900f0470c15d431af8002a654da9d53e0741400200801c1701002617c168275860840f,
  0xac2aba080e081ee1cf51eb462e11ba05db00000008020395f8f3b84718184379ea45d5fc00002006e1dc41eaafc002a654da9d53e0700100400e2180d8b203909a1f8ad1080f457aad1610d00481e88a08411afa002a654d,
  0x5e9378001665d6bd04909f110cc66f800a99536a74dd9bc2d4bdcdf5e0599792f413abc00035f6c0332c180000400dc39ea46360433a7a51c12ac10000c819d468670001202e8664f16040054ca9b53a0700100400e09d7f,
  0xa9f03a0a0010040960b97bacee820b4e082304207bbe18461465a456c02e66faec8133789ab3566a002a654da9d53e074140020081297b82ee820b41182103ddf4e0b066157824517337d764de668cd5980989c0000a5088,
  0xb00002a749692c00001bc17820000100344360800001466cd40054f6e2dc40054ca9b53aa7c0e8280040100355caa484417010025d211074105802c11b008620801e2f703d0d58266a79ce8bccabadc8d5372001532a6d4e,
  0xb044f3d7f45b042b3b2f81e5290d5852e05f1df35b17d6140057628d5c175d85001536bb927662cbd9909765e0012dba83a25eeaea2d7986a9168000028e2c20000020090fcdd000005112f0000005d04e000153c01227,
  0x29820d9732165a206b1000a9c4ad754de10e2445caf1180c497e083106002a654da9d0380080200638209b87ac27a8f5c10708dd20785d462dc80054ca9b53aa7c0e828004010036e4aa60b808012e9084110039059d057e,
  0x5535f441800a99536a754f81d0500080200640217b8e86510007aef020ae6be80e86305c0400986105a09d62ac25a20840f43495626108b0b12c1297789512557372430015e23ba1962b4c28c2486d3eb3cc097f2fa5ed78,
  0x89a0aa2721889f14e28883001532a6d4ea9e0048890771d10d2bc4001e026be88356e03220cdd8855e00054ca9b53aa780100400dc756288003c0825700c0240257d1071555c80c9ba86811c4d0551390c44f8a714577800,
  0x22003c08024ac2aa55d2b78200301181a81f5fd0d1e7054e11ba061b0c002a754f00200801b8743e7acee809708a3d4606e0ac8aebf800a99536a754f00200801b9c71c08811c4002020ebe80caf8ae48825700c0122aa1a,
  0x6e818441800a99536a754f81d050008020070720e8df1b83747142faf0e397788386403c084170100260b25782761ab0c5901d0c60843081e86a2c4578acb1812034054b115757f1c16180054ca9b53a0700100400d5cc13,
  0xac30c20843181f1690d458b0e002a654da9d53e0741400200801c170100261980c86403c0842f82d0c209c5b8635862d41081e86a2c01586915dd2c358ac4461b2b9444b1c150052115fd2f8833d61d0ec232af000000b84,
  0x195e26ed7daf915a21457aad61d639071e8ae6c40048aa86a29c4d05513a28c4fb10002a654da9c00401003855376a9a5785710a201068595593200a85c86a168314456200054ca9b53aa7c0e00400e09c5b85f0c80800c,
  0x2190a60d556754988838f4ad15a52c3b3ad4619e0bc31b26dd2041b001532a6d4ea9f050010038ab058058108a75490d4dd89b13a27d548a314c000e1b0d6180000e01804d54d78001532a6d4ea9e00801c4388003c082b1,
  0xa9d53e070020066a8d5c116aef3a0816c81e91c5c8d27f867d90927286bb5fe000a9e0052024147831e0c8000047ac3a1d84650680054ca9b53aa7c140020080180782d06221d53af754a0cc4002114e6ed7c00906c05442,
  0x6a84ad4216c33a91d940d216449c4119d001532a6d4ea9f0380100301002402c114a667dfe4102f66a8d592b81ed5de725f2d8401248d216420893b2864cca44a418000bc97688a104ca041000a9eeccc03af33e002a654d,
  0xa9f038008020070bebc0deaa70cac4010562e9a19c1b86159e09d878635862bc108ad03d0fa1a0100240ac3486b0d963a2221041c02a5875497ebf9008343e1c20830de1841519f45d574b41ab3ba16de728f3006a9fe418,
  0x164d42c30002f620ddc88300153c0100370e7754628e0c81a02b228830002a654da9d03801c131075860840f834e50be180490f48dd083001532a6d4e81c00401b841065f0c04130c3586aec1035703d24083001532a6d4e,
  0xac82c85d34e836002a654da9d53e0700100400e0e41d1b83747158685f5e06f19daa70c8085885630ce0dc3082761e18d618af0422b40f4428680400902b0d21ac36444ae20c00521041c7a3aa4beae87c0838335905d0db,
  0x104002a654da9d53e0700100400d54ab182706d2bd61223042c440f2ea2dc5c0ba43491c1498219aab9b48e0200e1d2a9eb2115f8f503d4568c50c58100af111c1a9104001a7b5017f6200054ca9b53a074198275860840f,
  0x15c30d07a1848a08c1e8af4435f9b50093ce7452055d6e66b0f51a54f95fc0054da9e004010b149e83c0297b430ff00035f6c22c4cf800a99536a740e00200801c1383695d58882ac2444880ae1642ce0840f48e3005c361,
  0x434ee8802b0068381c39eb3d4dd1189ceaf8002a654da9d53e0700100400d2b8bd8263f88856182103d0d02941eff0bd2b0200956bf90800af11dd182afe002a654da9d53e0700100400e098fc2115860840f434ef814982,
  0x25652a5f2f297a4cd78bfc00000801b877101b03928eb12002a654da9d53e0700100400d27c131fd5860840f4340a4c120faf8954802b00480d0703877007ac3637446273abe000a99536a740e00400c844131fd5860840f,
  0x137d762f39bc4d448b325e4002a654da9d53e0741400200801ab182e02554c164af166098828364448856182103d0d0298b083d573fc8af15abfd7c6c2016602187a20941ed893ce38116834aceac159900210ef997cbf,
  0x53160b3a0f55d15cbb9d11c115911d5d6e60d2b39ab0b66a5582474704025a9824ab2d9e49ea5e64aca53e05d4bc48d93840280a6f08726aba4ba20c2449f1f42de3368ec003de7c0831f0000a9b5deb39295e6cd09aaf3,
  0x8ad2edfe57f9a62bc581779a89165c80596e8edc3b803d61b0d4a2b476002a654da9d53e0741400200801c170130720e8dc1ba38ac3416af002c6f0128268ed58aa9ac22f8708df8b304122a5710503c0291022279d0d361,
  0x153c360723d4a392a824200ac25d800a9e0051322a456189fe000a99536a754f81d0500080200735a0e41d1b83747158682e026bc00b1bc04a0b2b155304c708df8b35852b8828370426ac0f4352f014c5841eaba2b968,
  0x9622d5244b29695565a000a99536a754f81c0090c3d18275860840f77d2d259cb2962915790b99660013ba780ac4e00054ca9b53aa7c0e00400dc3c131fc7aeb0bfc82103d0d02941f2edc423107b6050c005af9610d4cbb,
  0x55204a0b40f434ac4148e11beab907a1883695c410fe2d05ec1183d2216225dcc03ce744703fc45adcc1a1ab0b759d582b3200420f53be7152fd97cbe25652a5ebe023680572922416b99738d816a91573000a99536a7803,
  0x3ce744702237f8dcc1a5672706ac2dab0968400a52552107aa59af3714f24ba182490b980054e25652975cde10e2e45b3125f8670a5000a99536a754f81d0500080200601608c1c83a3706e8e2b0c8ee0b8098215e0058de,
  0xaad624f39d1718a18370720d08d659800a99536a754f81d0500080200705c04c1c83a3706e8e2b0c8ed73416af002c6f2a902504e2cab1ac23846fc1083695c4140f2224410d588053160b3a0f55d15e2b57c9762f4bb8be,
  0x6a051c0054f002ec5d8182160000d5967355621af36016059c0054da9c00801c2a2ce5c6b3c2b00c0112742c85c2e616a4b17a2fa5a3d11264a8a3aea2ce002a6d67aee4a175af425e24d99893001532a780100495d0ac40,
  0xa9b53aa780100400e1525601710ebc0de02444554ab14431661b9103cf0ea2b01d03d10a1c55b55c74659a8600c0121721a8b115d07a858570b216a612002c0d51ab28e59dd42234a0f30c58b000000801d7049c2c85d0db,
  0x52af955a0f1fc74615a3b8590b5309055e659dd898247a8f85c8d21a8d7979800a9e009b7b703d46d80054f002009d405c476bcc2b3b130463d24bcc3726d91aaf30006a9e636c17cbcc000024f0a18268494648ec0054c,
  0xab6ab87f4b300886e2c457720422bf1b65e62c0b39ab48e938c0ae600153c008027628f4c11670002c85d0db6a02c00054ca9b53aa780100400e15443af03780900b4422c02e257562aa40e81e884018022c88830b90dc40,
  0x400e0e41d1b8374715865cd5e06f01201602003d8255304e1d4568b30deb0c3882156e07a0f43515e2c41c001532a6d4ea9e00801c1c83a3706e8e2b0cb9a21d781bc04805a21562aa61d45603a07a210e11bf1661bc38,
  0x153c008020063c41222121c435308ddad0904db98e754eb8e5d6c83a002a7801004388788dd47e8f4c10dc001070b41762f4d246e800a9f070b397a4aa5a0bb0ff6923880054d004862b18058c96180054ca9b53aa7c0e,
  0xb04002a78018389012096918e359a241d001532a6d4ea9e00401c2a83910c6f01405360a1702388515818d868ae01e15c5885916616aa921c435550dc161595279693049186a8c683a9552b8ff1ba904c73aa966441a20dc,
  0xa211d9e54760020e34468644070800a9e0040157b1b89592a1015cc000008021e23dd31ac11f83700054ca9b53aa780383837ac10dc0160a411c56b0d15c03c588b2aa48710d202aa92aa5f1e23dc7e0dd83a2c2b8574,
  0x1532a6d4ea9e0040100385510007c2e01688414c438ac0c6210238af55ac345800f0ae2cc2c5530b57310e21b6092aaaa00c3fc808e21ba98458565762eceb416930431cc70d648cea8db8e13a28ec2e074452a18f28e1,
  0x88408e2bd56b0d16215c59858aa616ae61c56080323b74214dc486f0b88a4710003ca77547a810a614c00002006e1dc01e50949e871000a9e004011cb47618427a293caa053a04a476002a78010048ec37874452a18f2a3b,
  0x34a300c735947600001c1c30c6bd240a9180d2c6f800a9e006c13c03026191f58600153cc118e47d6080028350e13d1d800a9e009b79ca0b8a214184f510002a654da9d53c008020070aa2000f88602c70c2e0528862b031,
  0xb0caa13123b1e8e1eb69dd45e37de0bc01aa2a46034c476002a6d4ea9e00401003855072bd8de0160a418c2e07a074788f521c83d4425f85679480c2c47761a1686f0b81d1312861e877427b354e61a5140df39d5d1e0bc0,
  0x637d05d65496918c0a0100000801a4749c605058000062f85e0c14966700041c692d305e4de001070608a9180d306f800a9b53aa780100400e1541caf6378058e2052886172b141e438868078575cd5942c2023fc0ec2d,
  0xa9e0091f23d9623605c8d271ee40871086bd5540054f00400e591bc70edbce5cb100153c01b886e072e59000a9b53aa78010050a81b03505c0761701441eaa55442b1b83d47bc2c21d0b500d8247f5952518130c8f9f0000,
  0x4170b258c2d490670c0a4b17ad31b08a75e6002a6d4ea9e0040100385438510a3b85c05014b8f062aa155a0f5bc0747e007856e421610e2115f8db42d4c2bcc828b041659c6f9670003d8878fe578b780057e36c72d79000,
  0xa9e0040100385507110c2e064050148e22ce8ec18a0f1ee3d803c2b7c0856162f300d0b6aa9813049291f8af1a3595a83565e429c78bab4c0d31571003163ed642f3001536a754f00400e1541c0528847b8f685c83c6fc2b,
  0x2f69592ba18af8014cd8000028307f90155eac12b97a22137901000a9e0092a25521c8300054ca9b53aa7c5606115e2c4595528edf02aa1ba3c4820ff4aa3880054f0044087a90d4a88ec0056483306c7a8b07c0002a6d4e,
  0x50706f00b05259e0b80801305a0da0f2d0389012b1552ab87e2564ae2088819b97637da61d11c079cbd0bfafe2f5b9a26560d3ebe05b27040002b474aa861168c32107a81ed67294e299794a001536a78010042f9078fc,
  0x1802f419014052ac55720f1ee5e958529a5149aa8524af8d28580cd48f5f00054da9e0040141c0640515882941e2fc5e90055cd79a28fc30430c66bc4486016b3a1807a094bdd8948afc0700b99bf5f00054da9d53e0a001,
  0x2d038878aaf5603dcbd4deafe0020cd641608b40054ca9b53aa7c1400200801c1c0523780594a5e6ab958c170100247e0f782c37d079681c55f26f34ca522f8bdd2843149802d5048d490c13c4afe002a654ea9e00801c1c,
  0x6b27a826a284ee1953b800a99536a754f00200801c1c06405014ab1552ab9078f71ed1647e22d8b037e2bc56af9379a652917c5ee94218a4c016a8246a48609e257c00153aa7c1400402ca52f305305c0400982c8b507d7f,
  0x304015e4266336e1dc01eb352ff13b80039679dfe19b001532a6d4ea9e004010030535f019014562aa55720f9303dc7b4591f88b62c49b1be2a22bb5e8ac29e4d247932609e23c800a8601e8252f7625229d13962d5b9bfc,
  0xaf80c80a277930ab958d441f63cc7a0fca8a8b6a349b1be59ea435fa93269b4c9916cd64b380000400cc10a548e922c40b92ce002a6d4f00200801829af80c80a277562ab9078f71ec3f1168df1505dc5f36014f2d123a45,
  0x29495c4141b8b04422bc56976744f38e06e6ff01a05b08aa981eab34e07aa5d800a9e00801c1c0535f0b383202883d572b11fc3debfa2d1be2a05e97a54c0f41297bb12acdb019b1f629db624719a59c0054ca9b53aa7829,
  0x2ec5e9ab3496d22953b800838a9951823af80000100379af38ca16700064cb73506b22e60d80000400d1ba300ca208001d13ce72d42a85001532a6d4ea9f0500080283905c048290640520b20f55caa5589671f83fa2ca56,
  0xa9d0500080200705aa922106e07818a1a56c0287fa64856002a654da9d53e074148550460b42b82154a1640f85b0ba160002d05ea6f58b0010714f29c0476280019f6a067c000a714cd4174800838d59a4b6914abc40041c,
  0x43386b0b682d0aa175521d63f531a566c03c6150001de439b042e001532a6d4ea9f0500100316d05a160ce1ad549109867543f07f0ea6c10add742a42b1062042a0000040100344261ac49e7702e30361b83668d615000,
  0xaa710011d56afabc2c48314350b40558c214405d52c31dc714f136270472cf2a2a5061d2c6000002009d18f021ad89320f1b18002a741400200801a1a82d0b2a980aaa4bc2b922103cad8810ff20299216800a9d53e0a001,
  0xa9f0500080200754e21c2a82d0b22055244310aab2f00630b4750eb742ea6b40f04b03c5e09b76fee08eec2d0000040101202154e15000a9953aa7c1400200801c431bd0652024182d0b0670d618f54910c4230d0a9b241d,
  0x9668d61c8680a30e141c37b1c002a78010055ec7e0ea4c6959b00f1b1e002a654ea9f0500080200754e218de85505a1642d881549b04dd1d5109d4d56afab1ec700000400d25a4e1a563400001004dfdc11ddafa002a654e,
  0x75c855109b73cf5b011c3a884e311c1cb0b81b259a358721a21c28386e6980054ca9b53aa7c1400200801c431bd0aa0b42c1ac352a958d44363cdbc3a8850bac718e7543f0750fe6c10add72153cf5b011b8c47072c2e06c,
  0x1a075d0baa2100340054f0460dc1b215b20002a654da9d53c010031f90dc06a2188637a1c43a8840740f55b96672eb63ae5903ec06800a99536a754f8280040100385a434870fc1d510c6f42a82d0b2c718e85754ac69a6,
  0x637a1541685963ac8d521735ed10d8dab4f087e0eab206dce58f17468a95d18e3ce079d72c81f76440054e82800e1541685954ac69b7b220361690e34c639d559100000c750eb742eaabe98eb22000018de85487ac82ba,
  0x83310c6f42a18e35a0b42cb1954ac6a211576422134401b102ab591b126380ec2d5743a9d4ba1ad00340054ea9f0500080200684e0b18eaa4856c722106e07818ab657440880c2b01a000018ea1d6eaac7000a9d05000802,
  0x3748a82d9c846d6440000100400dc39c23d27193d2730ac8d91a5810b29fec8800a9953aa780100400e0e0c7b1b10e152211b4364c70d41562e22134caa6d12c78fe20f101d0d56b1e002a654ea9f0500080200707120a40,
  0x3c4e08e29b5500698003d07863b2c60000075ee153a11ca42083b5985a002a654da9d53c00802007070750eb766f3920c431bd0a9d48d515636510b4bb20076211071f2975313a168f1041644042683c05982014ac6c89b7,
  0x1b0b51098730d642c8ac00580b97842d001532a6d4ea9f038008020070706f42a01a886c7d9003b646ba2c016436c1602e85a8887703143503e0856182602ac60f64ae96077ac31c6d446324b34ce1dc01b585a00000802,
  0x5cb007557b742ac472d93001532a6d4e81c004010039babc0189874349360780a82104eb0d92001532a6d4ea9f0380080200601608c2c8550410c22181e0b0174610391590e460aa715ec3c588bb16ac880000400c6f42a,
  0x1b62eac982c882b02200ea1d684d07ba6af602c782b11ca9987c25f014934c30ca2bad189192424a2b17b593001536cad94132498982f7600228aeb412ba0020e318632576ca800838c759015db28000018de855646c900b,
  0x18e3586a0f16c96580054ca9b53aa7c0e00200801c1c4260b414a15b1c8850d187ae903c6dc10ac304c0524d2d25f9a13441da3b06b258754d2c7b42d001532a6d4ea9e00401003838036218de854886c8442b230b51f8b2,
  0xb36002a7801005072cca2a4536603ad7446c6d2cd00000216c2e23650615acc800a9e0040122a4526f6cc00018e3586a364b2e002a654da9d53e0700100400dd5221b1c3b92c3ae1ec0c4c3a1a81f042b0c13014936c63c3,
  0x1532a754f00400c06d9388637a1558e443642212c085b102ab589b36eaacb0ee1b236dd724e30f64c0054ca9b53aa780100400c760ef88637a1526373c966bdc423c50ea161c58730e21bd9a01486818829aa6bc220441,
  0xa99536a754f00400e17c431bd0aac9a21875642212ba86e0740f43842b56e194405810c6ab59cb3b0c163d7b562396c9800a9953c008fc96685620556b1279ce89cb718a191506eb3a00000c1c75c3f47dba5590a9008d9c,
  0x710c6f42ab3c8862158e1f83fa1d5908576761cc3886eaec1521a56d03c7fc104c958405413b3a000010034423f2cecb3b20eb86e10eb3a002a654da9d038010030630ad0d41381f5860842b00000ebdc2a21ceaacf000,
  0x4430eac84398710decf8eeb36eba1c80000200801a21b212cc851e2202eb95b1e7052e12cf800a9e004014b321a3d92b4b3001532a6d4e81c004010035760a90d2b681e3fe08264ac202a09cb3001532a6d4ea9f03800802,
  0x21b0add70e81615d06557047a4047fc0f4c9040055618276740042b03c0c480ab68560000100383967a1cc2ab3a886c801e06261eba0dbb372cd5b101b3600001003854886cb590b3766c0054ca9b53aa78020070aacf59d,
  0x4421b039054b2110a20c404268540581e0629e941a1a09a1c207a38821046cb00000400ecec2a01b64ec7221b3767ac80ee58243acb3ae1b236cc3a4eb2c002a654da9d53e0700100400e0e42a01b64d10d9bb3b6416090e,
  0x580b91159b00153c0080221a3d6bda5621e4292c58f001532a6d4e81c00401003855645109870630aecea1a81f042b0c1301563126d8fb18000010031b236d2759d001532a6d4ea9f0380080200765a218de854e1ec4b88,
  0x200aa9af0881106d0800a99536a754f81c004010f01d02c11fd9f1955c11e90181e9920800aac304ed0000839675a4b5614b67c0054f4b0ecc78186b1b6745c0da6c32cc0054f00200abdd91b36b046e0fc4ad0e400001,
  0x21d2cc058f1825682d123f16436ed1b597a0394052667449891f4411951012528836a794e11bdb089e8f159300000801b87510a200000130c928695a300000401003838638b4b4b1b236c66a4768c02880a64b44002a654d,
  0x8270aad056170e0ba0838281e1bd0d389062016cdcb3001532a6d4ea9f0380100382683d0c44385510ab0c4000b042ab40f74486818da0001532a6d4ea9e0040100301a37a1522188765ac9d9003b10ac8d8fb190e6cdda1,
  0x6436c842a16436e09c52ac36820840f4351362744f966d64581861e0d592c0f1966002a7d548a36800054ca9b53a07002006394740de85504ed04b303b584f29c28209d2079c6434aec154b3001532a6d4e81c00401003,
  0x1a4ac151bba1bd632cc1c13c27893d59600000ce49cb7016300054ca9b53aa7c0e82800801d9001b64e15443b1f05e214168275860840f435590188db1752cebdbab00b66ed0ac1b043f07535f966002a654da9d53e07002,
  0x1fe832d2000a99536a754f81d05000802006eaebdc2ab1e8840680582f05a09d6182103d0d564b2c36c5d2c11f83a9d1b5fb04b040054ea9f050008020070701602e4348eecda217460a8c281582e3f08090a82c949de8f1,
  0x26b6a40054ca9b5389192424abdad40003c472ecc5a7001532a6d4ea9e0060e2b06aca8e1980b02a3286843477d0d402c36445698000020540d1c9b941e03a0585a500000401553746b1812034588e94728f0160b10000f1,
  0x82800e0e1e537b05dc28b21b62ea0b4137f95860840fb49698728e83849e80ab9405966d470050d6164dad751a0369a40acb5050ed53d071665ed5000a9b0709394363050c0054e8396a2d492b5f8c557e894b540017b2f7,
  0x82f6aa0b413ac304207da4ac88686d8ba58802c1703db0486160b5f00a3c1330e555eab4755aa001532a6d4ea9f03a0a0020064060bc168275860840f41897eb221a1f969ed2b87b54e4d2e59600b6a80054ca9b53aa7c0e,
  0x826e4eb0d8e820d7db0c0f1ac6086aa48582002a654da9d53e0741400200801d8f854036c9daa82e43885416af6e8e0982eac2e4e080ea81f5910d5821b62e9afdaa001532a6d4ea9f03a0a00100400c06d93b1e37a59c2a
]

private def stream_1 : List Nat := [
  0x20080181202202ec7c1341e36c5d59eac304207da44352cd608f01d43bd2c3aeb4a0c5580e54cc0150c025b1272ecc3fcb026f6c0011001071afb611a05a5a4cb3001532a6d4ea9f03a0a00100400dd1a638540a60bc16,
  0xa9b53a0700100400ec7c2a827148088db175586d041081f6910d44d052b04152c421c0c6273a589e3a159811001532a6d4ea9f0380100388763e154130235860840fb48869625908840c50c5a100a0440054ca9b53aa7c0e,
  0xd886a1ad8445f0d0244334f56a80054ca9b53aa7c0e8280080180db2763c6f42ab5505ecf4168275860840f435592418b21b6044808fc214832d2da770f625c4482378d65de98542aeb8128ee1d0aedc9c819000440054c,
  0xa9f038010038263f16056190104207a1a906ef6d3a531dc3a0583bd001536a7002006e1ec4b889046f4390540d9206c22830e0ef40054ca9b53aa7c0e00400ebd8de8543f209a524b9586d3805820e1ec4b8881e6f61b072,
  0xb1c3bd29baa75d69cc2b877108f8de3bd001532a6d4ea9f03801003160aea09bbd1ca3a2b080582086207c8043520641c82b12b1c7e5a74a6ef40054ca9b53a07003826ef6b0baa8203bc8440f16097471bbd001532a6d4e,
  0x8280080180d02237a1559382f05a09d6182103d0d564b54ef5608f0b1c3bd29baa75d69cc2b877108f8de2c100153e0e0b01b62e8728e86c26610a825590a9007ac1001532a6d4ea9f038010038275860840f435591de8f0,
  0xb2c000580db174d84728e8b540b00e2b8588001602bf3316a80054ca9b53a0700200704eb0c1081e869de8b01ca38d63a5d0580e802a1877a000018f01de2c86da5f1f038dacab11b0055aa2bf300ef40054ca9b53aa7c0e,
  0x81c00801c13ac304207a1aac82c86dbbd1f9695620f01de94ed3b8738d659ac8d86a86015faae02ab100054ea9e008018e570e868de9c2b2cb015f83602a8853ca7a0121583422bb2c00001003058071c3ac802a9e93a871,
  0x8275860840f4340a5c98ea6c2d7c6b0d530492160800a99536a754f81d0500100301a0446f42ab26b060bc16826b12b0d7b8203f207a524b8e4d0d564b4e01416387b36e00de83102a129fe2794f415962000a99536a754f,
  0x8275860840f435590593bd1e03a92bba5b4b6980a98570e8f8e30d8378e22cb2ae6a8602cb000a9e008e5d980c2899129bdb4c0000080316036c5d0e86c2d7c6d0d6490614c13a577a002a654da9d038008020075edd1c2a,
  0x562395332c700a0b01d21801a00000815028e9560800a99536a754f81d05000802006034088de854b12c9c1782d04eb0c1081e86ab20db174b06cb3bd0523c07520f58095c1e825b4d626cb000a99536a754f81c00401003,
  0xac299963c1000b65a07bbd75486a248291df132a9c4b04b1295d2c400153c0120f430095de8000040b01d218b2c002a654da9d53e07414002008018de854b12c980d02365a0bd7b82d04eb0c1081e86ab23bd1e03bd60baa,
  0x81d0500080200637a15011b260360bc1682769562561af704083c0f58e86a1b48386b20a1a43356238d2fa5d1de015dec80053206a9aba04ab100054f1fc3d887a53b4a002a654da9d53e0700100400ebd8de85504c88907,
  0x400ebdc431bd0a910a1a8840c626c4e01b0b229d73563454718e41ca98564516aad45e20518426afc14d930000040100b8a754e29800a99538008028a55ec6f42ab4113d588e558eef6ab02988154c06800a99536a754f,
  0x302609254b100153c00802b048fed1d6547c928c0d86001532a754f00200801d7b88637a155934348848759eb4910818a5f06c07480d91b0c98aa9dab88155ac8800a9e004015680a6e243785c4536ac0054ca9b53aa7801,
  0x4012604c6406d6800a99536a754f00400c7290820f10c6f42ab2286979a2188008e2b0318851062bdab8b1166d6000a9e004012134230a97980b0523a955cb147e8f4c12f300153c008020075950d22142761a58a3e,
  0x1a23487434bb642b2d8d63000efddd181b660020e0b917429da6db2001532a6d4eb6248c922f65eebd446db1001536d85af250bd97baf511b6c40041c62cc818e892b60002a741c25a4a98b5af00153c0080247e8f4c15ae,
  0x707008c2a00c024022214356911dd91b5a43ad62612023f2d9af3ac62bc68d651a408da58e847c29c56181b62ed50c17c76a002a78028388f6ba1815e6002a6d4ea9e0040141c4271900300900802eb1a11b236b9798af,
  0x51022bbab8831622caba1dc3a9642c0ad00a4151c5afa1bd41a847121c408800a99536a754f00400e21c2a44286a2b442ac710011c57b0f1050c4588c31662d4608bb6b00054f00200909a0f05358c0054da9d53c00802,
  0x494ec468af26bf6cac880055cafc745b5001532a6d4ea9e0040100388637a152c400c0240221c756886d65918ac0c62142c76a04509829b5cb016f0fc1d55fd5d0e803b554c0982494ec468af26bf6cada000a99536a754f,
  0xaf6886d621aa2a0c411c2c8a684eac3b50523dadb5181f83a931d7fa2d45edb00055cafc725b6001536a754f002008018de854b12da00601201110dacb22868188360470b229a1376a0a6d75b55bc3f07557faaa3a0c0982,
  0x1d75ed2fab11ca3a07c266b6e002a654da9d53e2c81d03d15a2c2158aeb100054ca9b53a0700200602003c2a44304e2b56182103ed621a00a01ab1c128af61ec3800a99536a754f00200801db41bd0a96259100c02402260,
  0x400edbc431bd0aac3a3b76b6910d221b20b106f83188482ed0814052b98778f040296072a6174498880d56b67100692887a4708f2da74f4ed40054ea9e0040100388637a15587434886c82c40631095d5a10280a5600ea,
  0x76b6848723bb48aeebf8df1ca3a105a61b64405b0b5c308ed40054da9d53c008020060140344385561edbbb5434886c82c4b6c8eed22bb063108ce0df05568505ae6afe438728e8b64985b09011a36cd73000a9953aa7801,
  0x7c8002dca037c8f989edb9000f85f113db72002a654da9c46c8e3e1238002d85af5104dd7bdb8001532a69232516c144000a9e008f29ca6df6dc0054ea9e004010035cd10e15587b5886910d905896da16031884eacce5b7,
  0x1a4394744a8426d85e72610525a4752bc5116e2db924b50501c2b06238bd8e29cb3c44bc501376de708da9a34e8cd40eae5b732c90191e0d2fa1c31bd2b4f91f40007c24f5032e55ca002a6d4e23cb5501a040f8f917111f,
  0x40600001a4b48c6048f00000400d1dae67d10aac3dac434886db42c1be919259817d0002a654da9d53c008020070711d8de85561d733b5434886d25b6b596b418ca617c2f46fc2c8a643a53bd169882d00ca92d0298538ac,
  0x1cab940054ea9e0040100383910c6f42ab0eb99f421a4436dad659306310a16011406671098bd052b786fb4c41629db08ea1dcafd01800a9808e2b03102204400001005070ce03123c37c548fe21ed115f8c605292aa9976,
  0x9bceb9d29014be3a9a10c3300921f4000a9d53e0a00100400d01c4385561e0b80988486adb41658964018d63b425a00a0295ca8eed20df9bc2f52318219a93d72800a99536a754f88637a15440884b015d4411d4b1ebdab1,
  0x5bb5648ebe75c8818912e15ca001f1a06412b756e800838fa4a795463253c000bf7c85f066b637c80000100349091cc00db6c6f900054ea9f050008020070711dbe885561eda10e1bf05c04a1ab490581482aac6aecb40f0,
  0xa9e00801c1c5cb10c6f42ab0e80edb0058591090d009ac713418ac4b21100b417689c861d5c417d00a9d400d5743a8775a5a863bd29bae59037dd68e57c8d326f34b1a7500c05417715085994f2464909293f7eefcc99894,
  0x7070608ef1e08685f02a1d5696d534d770d28c00e55676a80054ca9b53aa7802007070598ea1dd6950d5431de96ab198533094d2424754d6c86d8d8b4c37adb1689bd6a1c3daaa806f2a0b88a84600a7daa001532a6d4e,
  0x490ac0c001575d6a80054f002008018ef1e086ad52580520a9d2bae0380b16441838a72cf13fc5041ced5000a99536a754f00400e0e51f1de3c10d0eab4a9601883402a0a46fdaaaead328f3e4a3aace8e0e358d6a800002,
  0x30abc069800a9a00801c1c1d43bad2a1ab5437c02be76993785f5a41d89196017c770615d759bb5400001c1c17a918668c3686f9c000020070710c21a7576a8750eeb4a0a4150efb4837e6f2c617a406ba8bc684d20be0e5,
  0xa99536a754f828004010031bd0aac3a03b6cb950d41701305ad2d632d16a8698fc4cc95ea2524a8b542a3526a8f5fe943a5a520d1630d3001532a6d4ea9e00e0e2531bf20df3b4c9bc2f878a46574b024017c053205dc482,
  0x1846086b250746d2c74108acefb2703ed2b8245d22ea26a4ac993342640000080200707127bc46bf0a85d175434f2072908afed2d11174048acd048008382f85eb4c7c600000803b165a06fac69bc2f52318219a93df4000,
  0x8611b09946a17e5e8668c349e2b4c13a31d14a1aa562a4c66e92b87a487ae703fc8d0720d64694f2a342558145f5880054da9d53e0a00100400e0e42ab0e014032e6b6cb950d4171bf05ab19687d0d31f1da4178919048cb,
  0x8385e861c322d10bd5db4486f1c2188bc8711be183428d90f6d246a58156e34c3b8d10f099000a99536a754f8280040100300a019730de85561e17db65ca34e0ba1a21e3ba0b0dfac70c8b43e87c769294a465751c218c6f,
  0x7d2d78b8146000394842b3264002a654da9d53e0a002006015735621bd0aac3a1a85f6d9728d382e3f24190f1dd0586fd638645a21fbe387c918994deb48ae9604378632021c43090356e1ec828770f173000a99536a754f,
  0x2e1690800e85676161f80000200801c1c694e952bda630a91cb80008383f1f1946b48405a45751785180054ca9b53aa7c1c57520c153ad751201f19469023a071c82694d156418528c002a6c1cacefb093933aeefb4a30bf,
  0x1bd0aac3d7bb3cea877908574b1e40c82b3c002a654da9d53e0a0020070bd730de85561d0d3ab5ca80eda48382e0260b5a5ac68606fc322d1200150297c76a95dc370390c640c3886120aad932b130ee1e43d87d0fca32c6,
  0x2eef186fa3b1f2b021e800a99536a754f00200801c801bd0aac3db443480e1fae59060a814809af767aa981c0585a21f10721037d5da5fa863c2875424b155ea0d0ca8142e6f2c67c8406cf00058eb16d243e001536a7003,
  0x6990f1d525f2f402e1801702b4fe18805a7c20e9e0f8a7aae6c8800a99536a754f82800401003b3c37a15587b6886901c3f5cb05c04d7b82d58d0c00587a3961e4330160561a22286b0dada00055eac6d243c00000e1f25d,
  0xa9e00c0c43002e054600bf2f50c8bdda58620161ebb9186921df0b5106eb8772b96c0404418001d43f15cc3d001532a6d4ea9f050010038395ee17ae5b6837a1558743480ec8c1701305ab1c322d05ec12c3e83041c72908,
  0xa8d5fea3d9e001532a6d4ea9f0500100383837a1558743480ec8ae5b696da17d4420e3948441701237e0b5632f6094b434c8305e8419325600f6d2549b3d520750fca8abbea32ef00000e0e34455c30cc0248b3c002a6d4e,
  0x49091c5f97a1b62e5a50ee1c8401b057f58c40577800a99536a754f82800801c1ca88bbe1558743564501db4b6d05c04c16ac7694bd968b3c37da63e36889706180548d6780054da9d53c008020063a87e5454ad0a90d3a3,
  0x1305ab1da58645ec12968698f8c5f97a19a30da53444863b87e57f58cae5d24e074769080431acf0c1f63f0b0a4cc4eb1eb0a002a754f82800801c1c85561d0d591b3c80d72db4b6d05c04c16ac7694bd9681bed31a3be3,
  0xa9d53e0a00100400e0e0de85561d0d591b3cbbec2a03b696da0b80982d58ed297b04a5a1a63e319a30da53441c83a07e25474666c1ed89b0a002a654da9d53e0a00100400e0e0de85561d0d59185f67977a035cb6d2db417,
  0x5750ad0ac3921d6d0740e54b099878901b2261ab83d2b6800000c1cb2037cce00b5de075540f14c964480986ae0ad9e818117ad1d27969b6800001003496939e18d1b22002a781d03c856cf0000065a0bb0df7c692d77800,
  0x400c7722120242acf2134b1641b78dc3ca71941a7409c1282658409c001618dc0523700054f00400db7b87396dbc0054ca9b53aa7c0e828004010031bd0aac3d85b6c012078df82158608c1382c02aa9221b20bbecf213,
  0x6de0a4172c37592c8e302b0d81c940c2d001532a6d4ea9f03a0a00100400eda0deb0f616155b61d401207ca61bf042b0c1182705805552b229911099c2ec2eec82130161396036405c5fa16a4f7c729e54ca885a002a7801,
  0x1df562201682ed105a204eae8318bf24b34ce1dc01b587400000a4d4942f427000a99536a754f81d050008020076d06f587b0b0aadb42da863b87500481f500764104b1586088f1a8304ea141601554910d905deb0109d9e,
  0x4436422155688084ecf00b2d2ae9588ef1c6ea9a398e15a32de73d21802e2d415d870002a654da9d53e0a00100400e0e4431bd61ec2c2ab6d0b4025a51fc3d887d8f82d0b0052584af548ce221875642212c0ab70e21baba,
  0xaf763e0810722358608c3882699a0b00aaa4138ce2212ed64109d9e016ae9588ef1c6ea8c33ce7a42a465347870002a654da9d53e0741400200801c1c88637ac3d858556da1d00481f5ed63ba682158608c134cd05aa919c,
  0x1532a6d4ea9f03a0a0020070e2c3d858550eada5b681f5ec778df820ea9e756182304e0b552443634c35b6001532a6d4ea9f299f1ca79525a65404e86e002a654da9d53e0741400200801c1c1bd61ec2c2ab6d0e80240f,
  0x884414831578b7a8c0ea29439a8ba61a2c4168aa55b26002a6d4f00200801d7bb0f0aadb21344202e1c26282a018025a4b2764c0054ca9b53aa780100400c840e54263d1d502e5560769e2a8a7a3c29f258a7e0112ac38,
  0x85510edb42982b042c9a218844247a56188096209c4122002abdbaa20f5a2b4bb330cf05e18d9480638dbd6a870002a654da9d53e070058230b2085ac81e5280054ca9b53aa780100400d09d878556dac9a212163dc88257,
  0x7136ad548ea38aafd4182a0e2a10f4000a99536a754f00400ebd8078590aa21db61bd0e2c9a2188486a29c40ae515818c418aee862c1091e839a2cab1b5601ad0a581c23c070800a99536a754f81c0040100300903ca5587,
  0x43514ad622189b6800344e82513e09000a99536a754f002008018078583861c42a8876d86f5932164410d45344310a20572063104f426159169229800a99536a754f0020087a0e621644018c564ac95e2bd6800d160f4459,
  0x1d239d33452001532a6d4ea9f03a0a00200710edb0deb0f04a1544282e0260b59082714ab0da082103d0d44dac713a2044f8827a2bdba12123d0732581c43c0f400000242c882663d07a00054ca9b538010032950e229c2a,
  0x8690d61b2c58304247a0e64aa9607841a33aff1c20530b818517433001532a6d4ea9f03a0a0020076dac3c123d10aa0b80982c38a29429826abeb0c3301704207a1a02b0d17843586c7a0000012163dc882571c4000008e6,
  0x853042bdaaf81e39873a1a87d58dded9604809414baa58d5f9c49c23d47a53e433000004013827121bdc4800a99536a754f81c0040100386602e1542fb6c37ac3c123d154e1800900b046164321c50a608431af703d0d015,
  0x854002a654da9d53e0700100400e21db6b0f048f442a86602402c11859642210e2820862bdc0f43513418ac40520aa2700db1e4392f901572e9478587001532a6d4ea9f03801003b6c37ac3c123d10ce1500900b046160e2,
  0x550fbc9412d7eac84a6d7b001071a534d1a50480041c0160500c2a13d00020e347866002a754f82905c04009483058715a57c71800054ca9b53aa7c408af55a2c4608b51762e800a9f0711f34d69633406800006f39e0986,
  0x7120000c8215535ec000b49692d0000028380641084232ad28694603122bebdd8f1de3b075259b1e00000802838aaa0fc1e026ae08710a20898ec7800a9b53aa78028388ec7b0feb4a948031071de96d5c01332107a0fd67,
  0xac707c04009562abd2fc291d83f430bca8325e1e5b6cace2f45f3be6c030856cc048b2fc53cbe7defc25e95610c26d8c2ea5fa24430800006615ddbbe1b418400003324615ddc3200000c7d0f91fc9746f000838a714f429,
  0xa9c00801c1c4763f87d0f91bd61c30a5eae60160f01f0824450e21802a0c61956305b07e6ec210100261125f832aa47e97856edb0bb861001532a6d4ea9e004010038388691d8feb0e3e87c8de02a0c52f57383c01510911,
  0x20c3c151a62a2705c044168325e5e33cdacb450001872de649aad1300153aa7802007072290e24be9752f5730103d2ab8f0a1f44689513a28a8cab564760ed06d8b2194d5a8a0002f2f04bb15600107d554218450c80054d,
  0x7610d80054ea9e00401d110215f0860f8ae69752f8f4010559d824047830a888005e34495c96d31ad5688800a9e0052024f17b4480054ca9b53aa7c1400200801c1c1d707a858ea08007c20aa6a1945219452a1c3e286a66,
  0x49d59688800a9d53e0a0018390782001fa295f151c321c514a89d112ec9021b2b931a5b61a80782c906a918682aa9484c3600153aa78010070651e2401c5148040c74c4d6084c3500153c008032163e1205734ba8f07a0c2,
  0xad14500054ca9b53aa7801006962a3545a88999d08fc86c002a6d4ea9e0040141cb0e1842001f0830795343202a8450e00500d14a8a43620d0a4828f201001e1a51143e85816c3400153eb23b41610d0000020065e4bb24b,
  0x7e137c660007eafdc9ac2f0000085ebe36c2ba65a245862002a754f8280040100383961d0d417010026d241e82d07eb1825a283ac7e8fb976e828a000a9e004010035660f6a4af0a910d8800ed4be955550fc336085d03a3,
  0xac6e8dd249b2f6015df0cc8632605442e79926853d67932914610c385e49e023181023300054ea9f0500100383961d0d03183c0541a2a344307c8310020905c0400954c9820b22dac65eda634718633066a4448b0bab38b9,
  0x680c60fc325468848290482e02004aa682c8b5335632f60161897517e2a1a6175000d79b61752ea002a654da9d53e0a00100400e0e0eb1fa3eec38618690790d0150680c60faa34424188010482e02004aa682d2ed16d14,
  0xa9d53c0080200608e4d8df2f60f41008143f260540086c1268ba0a7932d65242451862040041c6982fdb03cc2e959df83ee2ca2040054f8463b613258198002a6d4ea9f05000802007070758fd1f761c30c341990790d015,
  0x37137c001c83a89f60b800a9e0040124047e2c0ba80000400c1b8414430d00054da9d53e0a0020070721a175b0e1850d41e0620541a22183f086192b356105c040090396920b42941f0a1530cca288b402881a28002a654d,
  0x200801c1cb0f46285d1483c01207c10ac30460980782d0a6a943454c1001a22154207a875151fe4007c5164cc95e8b8fba1b4315d02606b095d54b2848dbe1086c0a905d19cdf1605bcc3d9d6a09385c054000005e53d2,
  0x4ac960ec9db6faa1d419d03a414115238714dbcc718d79c1840054f00293d201a96de00001992ae1635e716f00153c34857456df40054d00400dbeb7eb0e8591d8753a41ad34c2c009610232340d6002a654da9d53e07414,
  0x9baa8e0f10d03e0ca0faa9843088ec8000023e07ca640a0002a654da9d53e0741400200801c1c0a8186c38fe1f201207c1e82158608c1300f05805429aa50d15083102a0d110cdd83e07c168328430895d1041e24343596f,
  0x400e0e04003e105325873b2a8d530e28a5054862651e8eb12c0358543c15a5692eaeccc6d6a3c86dcdc56d3a48acf58655145bc0054ca9b53aa785691d61d41c8f9232414526c088748000020070701881506961dcf221,
  0x66b61035584001532a6d4ea9f03a0a00100400e0e5140c361c0240f82158608c1300f05805552868764282a11c514a0aa652123d07d2a04b0990b78f04420781ac2a5695a4babb331d5a8e81e436e9aab402ca28002a7801,
  0xa80000081602888835800a9e004012574ac444b78002184295d06100153c00802007070bb027044040bc83158907925d8d2ee8880a41f865086112a921a3d52b10a79c96087c1100000401584ad874919a353bacd4001e0,
  0x7660522791120643d78554764994690d81730a5ad29e3025b07d58d4955e46a8ab28848c922f65ea1f5ad000838fc1f61442982757c31925c5100054f00200a0fc328430895490d1ea409d9256214ecc5cb4e6b42c856a40,
  0x4943d85c0daaf22ac6a3472d96a0a23470000080191121e3b532c17001536a74140080c01180782d0b1ad2c4aa43d479aba82ad680054ca9b53aa7c1400200801c1c83d1341883004601003c16859138b7ac4aa41842a258,
  0x582002a6d4ea9f050008020080c403c16858029a3ba24835486c8b81b5054b64331568fc590ac2bb6a0ae800002604b615d49b6a06596c001536a754f8280060e00406208cc300782d0b035ba24b154ac3824315055533c7,
  0x8543c2b51862ea790630ab4d4d08e8411001532a6d4ea9f05000803838d6811c4d0631581800483c01e0b42c89d15d625528b01520bc5a02913d60c5c5e15522fa9d8c63e87c8fd1fd1953125875d19878c672baf19e718a,
  0x5fb1980054ea9e00621030063559113a20523cc7d16f4b0afc85467001532a6d4ea9f05000802007070138280200101844d06201e0b42c01507a272c4aa50456085454c05035c4f1c514a0ac29749550848f44caa952c3b3,
  0xa9d53e0a41c00f05a1600a89a0c4022c488154a2742282f19e21c1e5825d8274661d6a762844f83f08632800a9e00e0e25875c670798f51ed66d524154cea74bb8f978cf1c558c0170d14570cbb50fc1f6595b282104b099,
  0x82d0b005411583548ce17609d1988890f206995d4baa8520e4b3a2215660a19c66001532a7c400625da33c668871980054ca9b53aa7802006b062000400f0b208c43b0f10a33d5622243dd0baa1e6ecdd9194582002a654d,
  0x21e40e0bba9754994b3ba10410a479ab6582670bb04e15260a19c6500153c013b376465160800a9e961d10f38ca002a6d4e82808c03c1685919402466060b12a90612de3cc7ac155751980054da9d050008020060c402007,
  0x698574001821aa2ae19c650010720aba254d6d81cdb6001532a6d4e82800c024400460c41800782d0b0054118ccb12a902a04917e3290f82ee84308f32df17c0054f83919c18c43744a747d45f0000040100304688a32911,
  0x153aa7c1400200a0e00782d0b018031b0e0312c552b360e47a2ef4445755fc1d1e368a1523f1b2368b5b4c2ba002a654da9d53c008028394f21b0305890892c53da8e3d29f4215634fe0f0f1b0f0aa32a4047e3646d16b,
  0xad2996152aa4c8eccba8140d631cc30abb0f5a9a11e43a09a8b600000400c780ee1da995ad000a9d53e0a0010050701180782d0b0183ac03a0c52c552b6d66c7a2a657761d7795d0723a9112bf83a3c6d123fb4636de85b6,
  0x82a425a3800a9d53c00c1c060b1018b471f6425532bb8863b221264aac429112c0052d1c0054da9d53e0e415744a9a20c43884d1c0054ea9f050008020070701103100f05a165b6046eb2cdac4aa4d695d8e28a5056148f4,
  0x53b0861442484c5b00054ea9f0500080283801e0b42c044b101882a048961d7552844889d10f40290860f5875de574752bf83a3c6d123fb465ac6db4b2ba0020fc21842002a654e82801e0b42c5891001196caa4d1dad2bb,
  0x54091d10fb57e41085264288002a754f82800403c168596d8118225880c52c3aeaa40a81215d444e880a0f42d8ae9778f14c8404a241db455c126d9d288002a7801062889d14364b0eb87e0f4a8f0a8bac652880020e41e,
  0x7420526f8f11feeccaec1f1d10792b3b2b0e3f0b599383ad32b80dab1b37c000018389920a8fc202a7a0ed70b3af0e6f8002ec37cbd58d7a16d80054f2eaece329821ad635ae0b62ba002a741400305a1602268e51018d52,
  0x83c95ac38fc582ea8ae8002001420d000002b101901484cae878a642026747e41dae1675e199d00000801baa4cb0a872c652ea6740041c83ca7a10c2884909a13000a9e0040100383905411822b6c0d0152c4048d695d222,
  0xa9e00401b5a86137c188241c514a148f4444eaab497576663a6f800a9e0060e0239be0c2db0315880901535a574888cebb32baa7a0ec3020240132430000006b859db1a93632c3000153c00802007071ad0148345760f8e8,
  0xc798f51ec988660cc0000050ecdd4400e0a2000007072b90290280c9604281990860f587024879d503919800066422198002a6d4e8280041800782d0b20880a0460122fac4aa4511a3b5a9be18532429208aea6f800
]

private def stream_2 : List Nat := [
  0x200801d728be010a225868e0a40a0321e63d47b26782a999600cc1f0aeacaa21754082ca800a9b0700801f83ca9d5241facf656ca126260c899508ab2a0000182704887a2f800007071d639f2890a5535870240e50f347,
  0xb2a002a6926260c8995148198002a6d728be512ca804052050190cc82305484c11001070452a657761c0741100153c00802b28b007a90e214958450000023e87ea66b28000008021d63b077aad4c639c852c0198002a6d4f,
  0xaf4000010032baf19e68d215ebe4ce800a9e004c6a40ae03652695d001536a780100400eb945f288011ad34721e44481a658610a4083891f5654c69794815c06ca4db2a00001003442879d50398600000100379cf19e68d2,
  0x9be02aa945f2895ca088296b5656bd39f852a995dd8701d5e80054d00400e0e41721e444818140640a6b90044cb0a4822ba5815e87d41e4cf07d58d67198c618d084118274ce97978cf34690af5fed5ca40a3150fc57a0ba,
  0xb2b5cad62a67420922980083809c082a6b58002a654da9d53c01c1c1ec3d479d7282a98acad405435047cd4253d50e08c302880b6088000060895d01b038eaa0880000761c083aa7420e6ca800a9b53a0a41c00801e0b42c,
  0x656cb04a0e1001532a6d4ea9e00e0e5271cb5e6923aa4b1498b3d251aa2ada214a00153c008024808fccac38001532a6d4e00200801c1c83d5c950c21a3d6b15351d049471112644ca066b457d08c1bceaa6c0de00001c1c,
  0xb26000c39967866580041c18c35455b440de002a654da9e00401c1ca3f5c81125882314ed63aa03b08837d875de0301ca2287010abc94a75ae91588f12030a86a8ab6990cc6c8ad7a461870923252fc0708007e852cac2f8,
  0xa794fa9e8e1001532a754f00200801c40a3e3852c0ea1ed64e21d875df10aab22287410a1c3ac0de650c324eb26002a7bd0483674c3c3a001532a6d4ea9e0060e5904b0a8608d1e54d474125b6a3888932196202f4920597,
  0x75514c170e1b0ebbc1cdb4432394a500a2ce9011fda37a0366da000a9d53e0a00100400ec380c00f05a163aa56354ad124047f68c6d8b26b36d00054ea9f05003c164b063aa90f17a568ad1000a99536a754f838a854f53f,
  0x4b154a08d93b683a8a55875df076c282e5816891fda31b6f40a500075ceb021585001532a6d4ea9e0060e0234b0a854f411a3c0b95351d75d6da8e43a32c99120101b2e5280054ea9f0500080200601e0b42c04408ed6552,
  0x20881180782d0b12c5528236d0a5593b0e0395d2b61e24053259300153e0e02204696208db4b58a9950824856a9d7801d05cae94f0f10a164c0001e084aea15c2b0010547a5b400153aa7c1400200a8f80782d0b011023,
  0x838d6ab914a5436b1531001c906a2f8260496da15a642eaa79781010de5facbd91482341a23641556d800002007071ad10f22240d32c2956ca856180e294002a754f82801e0b42cb26962a95728bf045a3c1100153aa7c14,
  0x5e10b40054ca9b53a0700200717c138241c5149782654c40c4211072115f50d56e81f042b0c1300e02ac9baaad2d6a1517536f64c00514b36cd4f21d04d50b4000016b55cadb14ab0e04c072ba56c3fc80a64ab6002a7801,
  0xb6c002b945f68f6d80054f0476da16b5a29438a29106b695a42a17576663a1680000707152baa04e1500054f00200801c1c83d6dab90226b438a2910682b6d0a52654c964eb4bac2eaecc0ec2a18e6182a0ab6850b41c819,
  0xa9e00801bb2768654c3a4b34d5a43528a3a4756cc1d200000801a3446e6d6b48006fa1a8350005149fd36044514002a754f82800c03c16859046a95726b556ca50e28a441ada5b6ad30b4babb3b0e03806010554eaac998e,
  0x3126d125c2d000004010031d83bd2b9a603a0780db8870e78dc1b840eb044000013c4799c1d5b001532a6d4e00200801c1c4cb5c945022845079d186a8431ae354698d0bc0e917649c92cd356934c000009d53aee0ec9800,
  0xab70b437c11764ed06d8b249ad44c397fb36a24f1b837081d4da237706000bb04e82200000c1c83d04477a5785b08a1081902c88a168000020080181d03c06dc42223c6e0dc207546f0b4bb1774970b40054f00400dd93b4,
  0xa9e00801c1c82e3b075b83ae43bd50a9e4ca09c120f65e0109c106f822ec9da0dbb256480000100400d32a63ae40897801e34c748ea976704dfd2724b36ae080054f00200801c1c82e3b075d721dea854f2654c764c7b0e3,
  0x8fd5723ec6e8f91c63dc748f51d63cc768f11de3f80000400d1a2370d90b4001e23cd6602285c4e2a2400003700e20ef9d200153aa7801005070bf263706948ce007688960528aa214d50d3000a9e009d93b46a22c9c1800,
  0x4ca98c6dba749b1fc122a43a4788f359846c114da26f4e477e3f800a99536a7414002008018220471980200a05a0b803c168596daa90ef1d905d32a63512e22169c73c61a8341b4b30a0d1c0583bee2dd146802d1a63fc6a,
  0x5a0b87b0e334d0463fa4047ee1c6d9e23cca2526d9846c090c3845368a9137a723be9c80000100400dc43873c66f43623870e002a6d4ea9f050008020070701682e05201e0b42c00802811552b6d05e088ef1d89011fc38,
  0x20e3405bd67744d3852b447e05f5f60841185419247f0002e85934e70e00001c1c339044bb06f4965dd7817e688d9055417001536a754f828004010038380100500782d0b26f823b6d549508ef1d63b2c9417204a7932a63,
  0x298665f6199001532a6d4e82800401c1c04408c03c16858010052729bf54adb2a12944087c88a5740780dc178fe3d879ba14cd1a071c695631aa35cdf00153c00802838ed12b82204694c810e3858ae9c381eab48feba3a7,
  0xb09a138b8b63a9e8c85a8298fc893129602c5c9531d001532a6d4ea9f0380141c33201207b4e821586098074b03bdd90acb50531f919a24cc6d8eb02112c740041c2986798d94c001532a6c1c332fc89199a7d86640041c,
  0x768e1d1fd742fc341a235114a5300054da9d53e0a00100400e0e0ea1dd37c0200782d0b00557a76895d2c552ae4a84718ef2143b0a245f53cec9cf1a605a0b86d8ba164a2526b7c43ce20651b40d0df4c48163c68a91c1df,
  0x16ed82170ec84499410b7c3686a1c622a3c6a24000036fcdf0f337c00000c3797e33892db20bb512002a6d4e82800801c1c9be0100500782d0b2bd16fb6d54ab92a11c63f4a514453c530778ec63a9958e800a9e0040141c,
  0x2f05ddb23606d62d1bf00063a5f8c63646a82c5bf000a9e0040124047e6405d0b269ec740054da9d050008020070720f4df00802803c168595e98e96fb6d548a25723384287ec5f53c0b41722143c058bbc21512929278bb,
  0xae45bc308ec73adf035289714e20f319900000c7a8f61e6ae9310ec9be000e3868506a240054da9d050008020070700200a9be01e0b42caf4a26db5522895c87a8f61e652950a624cd650760e353c0b510a1e02cac5bf19c,
  0xae8d1037c171d85f8613c149610aadc33ad2e02c986a5126a53fa2b0a46640000200687ab922107337ccc999001532a754f00400eb9440b2822a6f96f768184778ec764994cad9b33310aab3a23a4788e2d9a33400001c5f,
  0x4d88d832b8c70277dc600083917eb919a73ea9876104b0e04c072ba6fc0020a909334002a654da9d53e0a0038380100537eaf401e0b42c8816da21d8702603808552ae4664a54df8856504519a2df558ce1762d104485061,
  0x838669c62a65430adc0af04c8140850e35805d437d972fd64520b511a0295a238100153c00802208401da25759038c84387764e040054f00200801c1c6b43bc760eb4ae6694f2a6768ec932996b36e88e91e2b301142e05b,
  0x1a11fc00001838990280e31604294f175ae85f8683446c82aa0b800a9e00401003838d68778ec1d76d1532634caa78855a7482902cbda700153c0080283865871264b36e88e958c3c569d14a2aae86d03aa36b4e002a7801,
  0x8ff07c71a722fc5b6c90db174d846814b2471f8a9b1662e21a3f000a99536a741c7fa48c9531f62c21a3f000838d96ba0d0b24002a714b5f0bd49514b00052ca72fd296002a78010048fde48db4e40020e1751605faba365,
  0x153aa7c14003072db00782d0b2a9572296df8cd2a654208ad602470369e3f2ba8569052001db2f06ace59c0000048210a4c852c0054ca9b53a0a41c00f05a1641eaa4dfab919a044a9ad642b048bc20b9005483ec8429e,
  0xaac3b075a64b350e2cb86f483644c3d9a00000801af0b0e0387e90c574b020eb5a1de3b0173a24ca748f159a38b6680054e82800801c1cb6c01e0b42cb3954ab919c296df8cd2a62ed0446f97a49cf0da60ec14e2a9b059c,
  0xa9e0060e590b3d079532ba07c0c01aaa142b452ce24148165dbf000003070c3996ae84005841f84038e1225784b6700054ca9b53aa7c1400310003c168580100557aaa55cadb19a333670a5b7eb5910ec381301cbbe212ba,
  0xb383b07599653d66d0adb600153e0e590b3d079532ba07c0c01aab642b452ce59c00153ca5d90b3d69ec38135743b075ac03330e2cb86f483644c3b8c001070a5d906fca9875a9e05e0ac155a771969c0054fb36854cc800,
  0x29769edb4111bf67ac819c54c6315d0ec1d708ac8a9e8422eccc8196c884cbf5b600153c008028380f81a99cb2084d0a98ca28d914f17e318002a654da9d53c00c1ca2413927ca6338d3253ca99510440054f839640a5aa6,
  0x32635dad0eb1d8d0dd6bcb5809906122b3330ced38e324ac9e04c0813628d94b1312369c0041c7de5658ab1c1224b976da7001532a6c1c2464a5f822b00153c008020068adb71d53c49f42905546e9f40054f00200a0e41e,
  0x224f5dec0793e27f14b1fc0015348a9177b64480054ca9c44c8a112524a480042d0d4a2589800a9e004e29e2b32dbacc800a99536a74140030700200782d0b2cd00ab2154acf14b7196d8ce0dfb0e04cb5b4c574f8c6dd12,
  0x2b2c599300025c550a930f0f2002a6d4e8280040100300801e0b42cb3402ad3d90aa567adb38c29761c0980c33837d5d24e1d63bc762c06ca995e7a643320c4211878225f8615996ccc4d3e9a846e8d02c84a0b09e91b066,
  0x33837ec38130249395d21417661dad0eb1de3b208b65580f3d320c7184c3987000a99536a741c00801e1659a61cf2db31991c6c989192962ec380054da9e0049715205a012cd30f61c85050964810c380054c838c9d93125,
  0x7c6ba5ae000a99536a754f9462f2514336b9286504a300153c1082042b6d8005870260395d5a7000009ad0eb1de3b0a5b9e73e1081f19957e7f00054da9d53e0a00100400c025a73f801e0b42cb3402ac8552b3ce30a5db6,
  0x4825740054ca9b53aa7c1400329814834af40cc6f80400f05a1600a078b010ad52338999ae41a1775c1b04112e860a19ca914b2a253a51ace588931307ea5880041c634c604eb0f2c45204f3332c4000010031be939258d1,
  0x82800801b0e00801e0b42cb34028aed522967f0a22ba5760f81da2142a100ae800a9b53aa7c1400200801c1c00801e0b42cb34029875b6aa452d0fd874427f016c1e54c07d4f2151f63f53341a5427a20f9622ea574c7147,
  0x68895d330c41e6bb4921407fccccb315e6044b84c3385da0020e3f02cc5798b2ed25cbb40054ca9d53c018df3390dd25cbd1772f9b02509802de5fc112d30cc8030f2484959a4082cd0dc0041c7de599f830f001536a754f,
  0x698bb47d8fd4cc4007443319a30865a41188d805c924284502053312bc3100041c7e0598af2eb6304b862000a99536a754f82800401c1c00801e0b42cb3402ac38ecaa45100903d83a8790a8cd3316761c0b7ae05a4800e3,
  0xde354558d43283a82822b796f09314331ca2b5fa3f52b04944ab19b3a000c39867a4bb40054ca9b53aa7c1400200801c1c61c01e0b42cb34028ae804aa452c0b9fc2880f01ea1e442856db038adf0c9cfc1e86f0e0b498f,
  0x124c610511b2724e9f12e34104f890ae85d0002a73dea280781baea1f43d10413e084aec952e840a82890adf414002a7c3656351e1b00000400ec6a4e7a4f406db9f00153001003838086c2d9006aae976d91787676893d2,
  0x8c3aa180782d0b005587026032a90426b5675d6258a800e576d4173f5086f86f18c35455c331d50d9a622b19a2b465ae8796508929415f6ca89733a676394493415d0002a654da9f07002514768fbcac9642c6ba897319,
  0x1cafd0ac32c6562384a2f8874002a6d4ea9f05000804b34c3803c16858ba2c3813019548cca1442ad69600120723aa1b2e8001536a7414008c3ac380782d0b005042aa4eb5d635a5d0bb61c04e5d0002a654da9d53e0a41c,
  0x6b4962c28f107299080c3a428e88095a237c9011f9941b6f417400000237cce04e82299215186195631e83711b66d0df366ada8d8f11be000008018426b4eb1d6aedb22f0c6f8c88750e06b1940de2ae19bc21d48ac56a62,
  0x8280040158701c012cd0c400f05a1600a5d169d5dd5237c1095b21442b0e9d123f4806506dbd087400027411ae0e880041c31c5a4c1346874000008ff202990df000a9b53aa7c1400200ac3b0e00f05a1600a00966974552,
  0x1071bf59c54d67a0898c5750440054f83947dad59e83d08a108e1062659509be32c002a78018386650a01453a384f40f84cc3840054ca9b53aa780183896018aa654210a8f514a3b470cb3d2b2e90208996001536a754f,
  0xa76e7c0054d24c4c19159c001071ad0e183ce4610c2584508c7080000400c210404430e800003b0e0490f03832c002a6d4ea9f05000c1c0083100500782d0b21d59aaa465a0f59e8226f95b0314287a20fc2155109212c11,
  0xa0ae9d3a66a2d6da96d174434ba97d30a634ca99d3473ef28babc9338d705f8b76c14b80054d00400e0e18e0080eeb398d7a4f415d39f79c3345b8d0a6ad829b0bb1554ddf73f0a705244fd39b38cce9d30111ac8894bab,
  0x1401e0b42cb3504697258aa4511a3c3a32c7a10a8e183d07e10d714434bcbaba2a5e000c718d28ef4a97800a99536a754f82800401003839454020c401401e0b42cb350452c552288d1e1d52c32c6650a8e153c0ee8c0f8,
  0x8580290ad5231d069a33d079c51c550a51f8905a7a6417a589ae19c14e945b356765ca16b69db350dc4b1000a9b07297126634c644e89f292c3599b2e11ccb8003f57f052591b2111b4b80054da9d53e0a002007070020c4,
  0x7f052591b212aa22c4730d2aa002a6d4ea9f0500100383801e0b42cb3402a97c11008312a935a288d1ed3c3a83c6650aa9e0770695d2a13d00820fa212c45d5d141a001536a754f82800401c1c31a6081557a00831003c16,
  0x82d0b2cd00418906805552288d1cdf1963d10e950c1e83e6650a8e1712cb4baba2744002a654da9e00401c1c8ca608c700402851de83ce68c9047e0a517a99078aa82aa48c9332d65a0020e3196345244eb2d61a23d96800,
  0x153c01003b3c38a2942982b6d0848314ca961c80f006b5ed5a32d66a754f228a66a002c380c55003996800a9b53aa7c1400400c020c401401e0b42cb34e8aa95902880f41e215758884213a2001536a754f82907208807,
  0x9ccb4c33891f038410155ad9610d426a46673de80003c874135155000aa15a0141c2002a780379cecde80c07a00000198e31af399a800a9e004010031c50a60adb42129953225868e3c2cf03166aad0df347000d1e1d347,
  0x400c0227dab764dc005935216125b8b3504491b84a7aef60ff912001536a754f82801e0b42cb34e8805004aa4669e85b4b20e40a203db68002a780100400c7119a82ad1e29429b68f40cca1442ae453226531c0edad175,
  0x195e01b01d07201e0b42cb34e88052ae1ece4437d520840c6ccd934fa449ec24b49c6a45796bad29f9a98520ac3091d07964c48c933eb5dc5611d000a995360e18617661c0206f6c6f2c6107964c48d8ab162b2f600054d,
  0x30ed8c614336cc5ad1d000a9e009da55a32b5680054da9d0500183506c0740252f00f05a1659a0148eabc0f672354827031b3261d3eb6f3508d2cc800a995360e326246c558b15964c002a654da9d0500100383965c02035,
  0x858012cd3a201554ac82655803d8ccd5a94c6711d04e97a2ecc3cbe6c6f2d27d129a729e6a4a89ab2a66b43397f302d43ef7e0564b208662a4a8972f65eecdc46b3700000801c1c0de8e8ce24e2d70cda10c24740005e0bb,
  0xb32e29c40580b46b11a2390d46a19324dae84a8a906f32a5ad25beb3122bc919255f8fd4cf3dc5ae455edbda0ec8e4001ed3dcf71ee0005aea50f9ad7001071f7beb2b2fac0054ca9b53aa7c1400200801c1cb0e04c03c16,
  0x1256387b0ef1d89492b31b82c74aa91e238a7991b2847141a48a800a99536a754f82800401003838012cd3a201401e0b42cb3c3ac778ecb20852a9d528440c40c8424c6995ad421ab64287b41eab404d9bac062638ec9a7d,
  0xb1c3bc765524c6995ad10a1ecf2db19a664c93c951519a729cbe8c59a92a26aca99acb80919257eb6380054d00707018bef7e03b10d95914621802115a24bfd800b41224718dbdf41a83903ae05c0002a754f8280040141c,
  0x714002a6d4ea9f0500080200707187004b340291c8eb1de3b003c16859642cf55284498d32b5a2143d9c7b9103210aad42183c04d9b81258038ec71a609cc380054ca9b53aa7c14002008018bc30e01e0b42cb200ba530bb,
  0xa9b53a0a00100400e0e00782d0b0758ef1d8012cd3a2014c3aa914473c98d32b5ab6c3da11391ab50e80cc2183c04c0921e6f80e5c51e338e1a13a38f35013aba06f31292dc5000a9e00401229454135c7800006e29c41e6,
  0x53c0d58721336c5bcc60e32996500054f002008018f31ec84c16ba17520acdb57e3981142e27136c002a7801005070b7d584276401d8f82026d94f02dafc1142d85c4d89c4ea98c46c138d418c00006610c1fae2aa187000,
  0x9d5d03798978c5300054ca9d53e5e8bc1772f9b23609473025fca3001532a754f2de671968fd21418471ab436c13a5e8bb97cd91b04a39812fcc60002d2608c7c3336c002a7801005072c859e0625295b59420569d5d41e,
  0x83c672ca013288048c621e1e63d87acdf4ceac59914c4cc44481b6609c5a5f84332bc308658ad6304989812e5f65300054ca9c49092b3466457999000a9953aa7cbd1782ee5f3609812fe19b662d6d98000038383f471ca3,
  0x265100918c2d2878798f61eb37d33ab131ecc99a3f04cc57881b188664989812e18432c56afb31e0020e0fd1c70cda20c2668000b7b2d1c61855a1b6318002a6d4e82800401c1c00801e0b42c7140286259a04206587552,
  0x801c1c30463600bea79a52053bf97f2002a6d4ea9f0500080200707003c16858e28050c4b34010c7d52b0e84e8a434b28a791082db28002a6d4e82800401c1c03201003c16858e28050c4b3453010b0eaa50e20f594,
  0xb4eae96041eb3d6d87dc1f44299eb38cc630c684208c13a67462000a99536a740e00200801c1c3380120788a82044481d614ca7a20990400f69d5d2c0b6c52a0f0fd1f6ea60fa6719959dfcbc809cf10578bb6aed80b914a,
  0x15aced7d92eb2800001c367540e61b000007635e708a0015320e13024ac658d31813a4c000003b2e1bde719d001536a754f8280040100383801e0b42c7140286259ab28012a9199428b790a83b07a228a5111206994f4104,
  0xb28962a90f31ec3d44519c4cf5e4ce8c01524c21b43332432c56c09810564518865fabe9a0891b28002a654da9d53c018bc1760101b98782329803c2cb28f492c0c71e63d87aa676d84c253c098112a051886952d061989d,
  0x97d389e936ca244c0628b61a529e04c0895028c434a968301e1989d97f38d9dcc19ca4b97dcc39cd31a744c99d532a764cb9db332774cd9df33a784cf9e3342794d19e734a7a594001536a754f82800c0218f00f05a163a2,
  0xa9d53c0198700863c03c2c744f49da43819c33c798f61eb5e533b6c26034a04c08146591a088c13ac259d92e768002a654da9d53e0a00100400e53037822010c780782d0b0055944b1548270f31ec3d4ce4bd9c22ecc3a67,
  0x1ed3d9314f5768049d0baa072ed00054da9d53e0a0010070700200782d0b00559a7443110a258aa4510798f61ea0dc18d944cea861c3b42615e4ce88a86c5a86a99286704865c0881256451964616d0497092676ed00054d,
  0x768002a654da9d53e0a00383950dc500400f05a1600ab34e8aa935a4b1094798f64c5502a0d4276907a7b1e884308e114f600153c00c1c4285101b8315433d80054da9d53e0a003b0e04c0600400f05a163a2188962a90f3,
  0x5a0b9d52b400161ebc04e00153c00802838512a9a14b21679875a783ced00054f0050712c39022240c87d58acd6d960967550ad05499c83f0ce0f4437691940904e860606ac000a99536a754f0025122103142888a20441,
  0x1536a741400707003c1685802acd3a21893d802552ab1094798f61ea99dda2b49eae2a0f1e883f086b3c24b3d0c06631a632c604e8f500000ed381207aeaa7a800003070818f94cc38c2741e53ca761a02161ce2800003,
  0xde331c5000002008018df19961c060425613d52724a2d6f8dc5000a99536a754f0030705e187a2529927b4c94f2a6544f500000ecba4818432c56b54198002a6d4e8280080180400f05a165b41eb5487142982a994838f5,
  0x56893925189ab000001bb43c478ce0a764f86a02c234468002a78016dcdecd43b400000ecba4818432cc2b63568002a780387165c37a48482308cad92474000008020060dc18ac31be8ea7aa4e4945adf1cf5000e2ac3c38,
  0xab0002a780100400d31d877148e8718df9ea8781ca12b34ad127cf63129386200000400cca98548f6680054ca9b53aa780194c93e53be39512a67b000a9e00401003aa6850062654c61088538a47438c6fcf543a0e509234,
  0x2156492023f2d636da4b4c1a16480054f007072cb86f48361d240c2195649a116bb240006f9689bcf9c050008395620f267332a75d1000a9e00acf2113b299c0001904210a1959e0000040158702756131812214310ccabf,
  0x1bf6695a3d29ed635d1000a9e849cb0399ea002a780100498ec3b8a474310718df9ea0490e8394256695a3d29ed63462000006d68758ef1d8e8ac9572b155f2d602a056866c9000a9e0040141cb0ed68758ef1d95613180a,
  0x744e28ce3659ec65465247744002a754f83801eda5a2b0e84acd3d218ed0db296b6ca002a741400201e0b42cb0f68976d52072876d100000400de10dfb0e5ad25be374400000d8771431072a661c73d5d14380dead1c5000,
  0xa99536a754f00f0b2da4a61bf61c065a20848489959a78f29df1ca8952e880054ea9f0500158700f05a165b47455491d4380ded95e158d32a905b2800a9c01c37b651a0359e936500153a0a00200637c03c168596d2c3d52,
  0x6cae89c52588701bed12122640c6cd262736f1de941d3126e123b703968c4d81af6f6d94000013706cdbd9b800153a0a00200637ec3b6500f05a165b4aa4f09c53a29ec6546524774400001c1cae837ec396b496f8de1000,
  0x630863a48b44002a654da9d53e0a00382d0b2da365aa542c7550c4c55ceabd0e6ca002a741483801e0b42cb68d96c3d52b255d1e135a2d66561c34301a31db2800a9d53e0a00100400ec380c00f05a165b408554ac935a,
  0x43287976dae2d665006b6500037c8f20bb0ef8cb5aed001532a6d4ea9f05003c168596d1b2d43b0f54aa00ecb483b52c541a855cc7538a4750e037ab41993d472b65000008018df338f0ac38bb6c968a7b19519491dc5000,
  0x1532a6d4ea9f05000d0b1d505a160f5a195cea950e1f0d6a86a66ab00020e267332a7462000a9e0040141c83d67933a134234521a429b480c814ac04ce002a754f82800401d8700f05a165b46cb5490a2156b564809039,
  0xaa50d9ad075b24eb81ca1e5debccb599401a1d40054f002008018106b5652c958701803a1c2580850d837ab406366ad243043cf4a0eac6073634dc388396714f1229454e3d3a8750ea00001a194360e61b00071402ad2594,
  0x43c961d10398712c837d9a7a5076c69b837000000802214439318c4000e2ad3d870830da1c06f5681d40054e82800e0e00782d0b07ad580eb549ad0c4ae4a9ad629e0560a90c82b00153a0a003b0ed9403c168583d6ac010,
  0x1c83a10f436ae6951c50391e32c931ba20eb0e0379b6b34ded209b3b1a1d4000df78561ecd3b49ec6d83a8003c4704f0a7a744001c5587474e280054ea9f0500180782d0b07a82bb0e03aa9075084aeed2041b20311cec36,
  0x2d636da63491a10ac0054ea9f0500080383961c0980e00f05a160f50561d6a921442a0481c83d86c8795d2bb5dabced21932d66506234b0ea002a754f8280040100300f05a160f50566e2c381301803aa9042576aa820d90
]

private def stream_3 : List Nat := [
  0x8583d615d524cf6d2b92a6b58a781202a4330ac0054f0030710aa143320f54f5b400000801c1c83c99ecf43454d6b01a21a4ce002a741483961c0980eb6801e0b42c0561d6a9572020ae95dc36b480e22fc2bb16bc179c1d,
  0x2d636cca34b714002a654ea9f0500080200761c0600e00f05a160f50570ac212aaaa54615dd170836421b21e0eb45a8ad7387a6da1c0dfb353d927a4e3130740000100400d5839d1f898d308e50ea002a741400707003c16,
  0x2f49e518e83a0020fc215515c6b8800a9d0520e58701c01e0b42c1ea0ae0ed527155c8082bbb4f0d81245fb48311782edb5c5acc9b49698d2c67b8a00153c008038388550a5870720481ea1943d69d76da41896bac1240,
  0x287a1532ba1f1690622634c23960dd9f83ad951fa4131cd940054f00400dad0e86b8d94dc0dfad73d923d6d3606a1b6b650000040156c3508cd1a9dd6ca002a78010046e11fa3db3e32acf80000400c6fa4749c328dc000,
  0x6c26105ea462e8002a754f007390ba4e34905d00054f0030720f2676cb5cad62a686c0f81c02a8be1ad7829e58909a0faba419690620f8402ec6d73b3326ba46b34c6ca002a78010050720f267b6c8550a199b695c41f83d,
  0x4348841982a048b11782ba0296906241f84c80506258b0c3e1595894c6984e8853ad679d352356fb5c40054f00200a0e2154288460f03d028a9a10c1fae25d15442484b5c400175b055c40054ca9a00cce0df6b938671174,
  0x7d6fac0054ca9afac919417e8bfcac3eb001532a6d4ea9e004018bb00f0b07a98694c61db1a4f95c5fe53a489512b254caa95c000378cc198002a754f8280040100383801e0b42c1ea0adc542baa5079b2a67ae35cad62a6,
  0xab08eea92196b4fac0921d95d2b1e50e3ae6e347b3eb00000c37d97b44921b18cb9580020e18732b5d257000a9d05000c1c082e281c83f00f05a160f50255611dd52198b00ce35a43b2baba24ab466545796b7a4d107617f,
  0x153c008038380650923b1bc0c5570cc43a79ccad9aae8649da2b11ec5bd2c1e23c6e20b7800003071279892fb5d1b18bb3ce002a741400200c1cc16858faea903143c874093eb00153aa7c1400200c1cb8a00f05a160f5,
  0x82d0b07ad717d6066ac013aa48491db5a4ce8d014aae1c75cc7b2584a83bd1a000a9d53e0a00183801e0b42c1eb5c421019aa499d0923b1bc5bc18ab41c6876b98f64b08d2ba24a3128d0000014cc95c79a670001bd5a2b4,
  0x86c0a418ab443b0e01c9773385a0f3a4a30b0cc71ab11ec960f1b7b3506d1151b400000cf11e371078c0010321e3d6b9a3400153a0a00782d0b07ad71469562a923b8708e9ad2b4198395338e39ea8e80054ea9f05001007,
  0x79c3d9c1000a9e0b40d9799bab0cbb2581143d845000a99536a7002007070778ecb0f376112655870787b4217051ae3446a8d2b0c0054ea9f05000c1c05756003c168583d4108194695491dc224cf0860f0134755c8082c0,
  0x836421b21e5690e251d74494624da000a9d0520e02b00f05a160f53695611a55247761e1a26753c8e9c12a119838dc10000020081882943e8e80054f00200801c1cb0f0d28a21a422a781681b1153752018732563561bb3,
  0xa9d53e0a00200707003c168583d6b8b82aa48ec6f23487161e1a29e4748690882d0373755d02287000000c1c0320851d8de3690798741f5523321c19c2f0d91b04b449e9285bc3800000401c1c0260391d8de4ce1395d0e3,
  0x84488aa8c4b512002a654f00200801c430260391d26757f66c15029332eb91144004a3bc764674ca964f18f56f6e10352890ca1494238845016d448000030711d29d83c0b40da2284405a109b400153c008100248511d000,
  0x894ae98e99c2f05dcf3b604942dccc80002769d5fd72332664000018390d91d8de51299d1d29db680b40d828444ae95b0e3198c74ce1782ee79db024a16e1a80054ca9d53c00c1c476378da4368981ad44c1e53b08624829,
  0x705562a923451361d4edb489166e203ae1de3b04539e8cf11a2239e000008018eb1de3b1cc21a4cf5c9328e305a06c452c31ece0cbf88a001532a6d4ea9e0060e289476378351998981ae0f29db6907e24829ae43311144b,
  0x7842ecc33644912e25a8c396cd325b96b6b2f3c77d7100153a0a00200707003c168583d6b8c3873c8d2a923b1bc666c3a9db695c84521a442b10112ba3320001681b9baae81108a001532a754f82800a0e00782d0b07ad71,
  0x46ee600054ca9b53aa780100400c37c9138c0e64821d8547151bc8e91e8a4d824848e91869398000a0541a7409612c0054f6dadd8e4ac3001532a6d4f00200871ce071c3968ea63a396d00054ca9b53aa7802007070ce0df,
  0x734790edb495ce61604ac7515c51f96b328d0c06a3e97030c764b5692c9a5b12f2a92dd803ed2470e00054f00200801c1cb48312d6c3673404dad0100244050938e7389841cac33ac12ce3398780619a696a854920e29af,
  0x7072cf2b483cc011f9952d6625a1a4a2f89191f0c819ed31930000066706fbc2176d90be17d48cc00002b35603b257000a99536a754f00200a0e51f87006410842b3c01e160f500c0260f4366b404c08012082849d6b9a,
  0x768106c0a6771ce72a00eca82eaaa14b24c01c0370624649e0e106e00153c00802838dedb743a43a066cf03983ced11f9952d6625a51324c038dc739c390ed0003c2768ed0001c11ea38eb99e24f49ec3726700153c00802,
  0x97030e5a4b7b516e035000a99536a754f00200871d1f0c5479c851da3898d308e5706000008021de3b131862001532a6d4ea9f050008020070700c842b3c01e0b42c1ea666a1c3883d54803031026d690eab4072c9a572c0,
  0xa9b53aa780100507037019085679c143800f0b07a82906507803009580ab9ad03d568e0d3006a1de4c91f9952d704835000a99536a754f82800803c168583d4ccd5200cd68ce3c24c0ef85d8ef2652d465364798db1d64b6,
  0x153c00802007072d20c40320842135a43b6b5ce2b05460e4728e3026849c825d382dedb73b43961bed159a6865aeba24735e8c51822f0d8ed00054ca9b53aa7802006704f11e14e9244e323746123828c906e123ce0800,
  0x400e0e00782d0b07a9990d50e00c82108567818d5200d6906241e6b56b5da2b002639409262736985d10391c6e425927385a1a028a743848c0f0dae32a5ae093b4000671e11af77c7840054f002008e29cb4529cce1273,
  0xb3c01e0b42c1ea6661c3b483d54803031ae404009b5a43c0e5934aeb496b47286a4c299d14a350dcc980054ca9b53aa780291c15c2b48f464a0e484910dc000e31c23ca9d035000838c996029e026c980054da9d53e0a001,
  0x79095931d0132a6267fd5f6d4da80054ca9b53aa7c1400200e0e54300f05a160f50336799355283d462858eb1d404e86573a1d456a10f8aae98acad40b4945aa0d1771cac409326001536a754f8280040100383806410842,
  0x1536a754f8280040100383806410842b3cc9803c168583d4ccabb55507aa90060820de8226043d0d8740e55688fcca96b312d2a8200078528e82000a99536a754f8280040141c00f0587a999aa4019300e4a0838d5a502,
  0x9812f65fcbea080007e8fc8610e00054c002009300f8a2a98e8b3b4001536a741400200801c1c64c0641084200f05a160f5333412b7abbaa4018720e3a141041bd0943d0da83b6a568395e218b312926c1d741932d1b2504,
  0x96d2fe6036117af9c61a509752e65bda8b616bcb33fe704002a654da9d53e0a00100400e0e01904210acf32600f05a160f53334115daaa83d548035180820dc3ad1743d0da1c516768ae68a8e536cf10c598949360d1fa4c,
  0xae0e0a591e7b5d048b5b8200153c00802007072a9b7b6dc8747b0680a26cce41cb02c0e151a3e026038d7a744608bc251e7001072ba3bf312efc0054ca9b53aa7c1400637e0b42c1ea666a94bc00c671e13be97a2ee5acbe,
  0xa9d0520e4161ea665c155200d61e1a26754d0ea1a0000040dc18a1c4ce002a6d4ea9f0500080383801e0b42c1ea665935040420642159eaa40195dda41896b55541e06f5c8208e81ca04e1821e86c1d53083977e99c71b90,
  0xae20d91fba875a5acca23e01a0ac7624a69234587000a99536a754f8392d4650c996cd0e5c0c396f0bc919287de0ac00001838bb4662f32d6c75255651a23b1a4b0e00153e0e1815e68f8670d219ed908f34c190c740054d,
  0x200490903906ce6a8f5b47d6002a7c1c5dabcdad16b63b5c51f00d2f83b1a13eb000004695974955c400001018c381581205e8765703961c00001c3643c0a81ccae056002a6d4f00200a0e0cc61c04c0335a86c04017a12,
  0x2e8000008038390d9f582943ac00ba5743129292586fb28002a654da9d53c00d436b40e0b796b312df6a10e358c18aa000da8365dd897400000a0e2601cad29a28ca6fa002a78010048f46523f9585bc0054ea9efae8fc36,
  0x600002a780100400c0980eb4e1381b5727d68495f82a052bb55caf31c65ad3031d1cab20c4a4a4961bd870000043a0722607d6002a6d4f00200a0e35a026afc0330e7d76500801243a0e509383600980ba0efae95c4b580d,
  0x200801c1c00c5d00980e61d69c27300ae4faeca2bf0540a50eab91c69807296fae86252524b0de5bc0041cae05bcb59896945bc0054f0030d909012072876ca000a9953aa78031be671e10bb97ad91b04be9812d25fa46,
  0x788624c5a4c4928fec1cbd97d3025fc3800107176dae2d6625a511e1b6369a630e0003d61eab9ae63e180000a99536a754f00350e858eaab03ac03c2c1ea04e865730134387c5426b555d30ac8b2b5001cabea835600054d,
  0xc6f99c23c82df18d2150921b217cb06002a7c1c86c0bd5302806c848db000a99536a754f8280040101301803803c168583d5c5434aa4018b7d18ab169c275727d745dda0e55900e01cb004240498707587145a8a9b6,
  0x7071ad41e53a1d6ac43643c0a80b03995d07c3a80000206c1682f43b0c80b558001532a6d4ea9e0060e35a36d07a2848089b20c150300531395344fae40da1941f54a06e40ab10c5208f1aa46fedb8ef9d20b09c022875,
  0xacad59a81002e69815c108b06002a7d7206c84979b1d61c29d8e80000637dae11e416604692482de002a654da9d53c00c1c8a1078db44d05560e272a65e713e1941f2e63318724a1a22bda85830006218eb605e62b187000,
  0x401a1d43c0f1870006b928e51800a99536a754f003124150298988740b44b86512a25000a9e0060e43683d5614f5720788490e83963a002a78010050703ad8353ca76b90367d6848660302de8fd5731d02c5b9250d1,
  0x47cd806c1300000fc100365744b80054ca9b53aa7c148390587ad0b1d43aea950cae6d6a872a7aae0e55217400153c0080283960c3ab1d83d1294f29d538c39f590002c0e01c8cc946982192b355c8fc84173320625af075,
  0x1fa3ed5201607107d552a604a8481816f260674b998933ed786b93000153c008020070711fa3dae893a0f41f1fa3ec658ab1aa985b03cf6985ca1b2b1b5c611d02a604ae3a591ea3b48d6169b733a002a7802310604b8a3d,
  0x6c05c40054d0070715312e6ca1081f30b00d60d5d17131e64cb999f1f83f47c25f6ca002a780100400e0e23f47a938c20ab1aad30c7800a9e008c0a3e2e28f467b613265c40054f86c84ab95ac616002a7c1c0ea4ba0f2a7,
  0xeafac7e8fb4c2402b9b092e667c6b8d16bcc24002aa87a06184800a9b53aa7c1400200801c1c47e01e0b42c1eb0d0ccc38aa48f40324eae8c2c6a97430463de7aa56004207e99d9c0058ce800a9e008c098847a8f86c0b9,
  0x9802da5fa486ca002a6d4e82800a0e00782d0b07ac343330e2a9006b065d097130616fac1816f6ca5c4ceb093260e174b49200982b98fc33e5cc5cab8696420ce800a9b53a0a00183801e0b42c1eb0d0ccc3854b5480335a,
  0x4d2688d1000003604d7b7b9e6000010034628c0f54f40000060e2a607c0e15d21db5c64cb9ae933ed847e8cf6973c00003907e081872bab06000010031be671b2a4e4962f5f1b6114e4c00054ca9d53c01cbd1782ee5f360,
  0x200982b9a859e86bcd837b50a002a6d4ea9f0500080283801e0b42c1ea6647e8fbaa44c10e944ae4019b623e47e62c613cf798296b38937de4b449800a9e004558a5344d5c7eb7071c720e5b7b9e86c052800002768e9b7b,
  0x83801e0b42c1eb0d0cc99d8715480341e0ea5d09858361712a7830e02c0e2b7aa55603f47da851605cd8498933edb06ba85001536a754f8280040100782d0b07ac343323f6a9130ae56b80338e47e8f4658ad194d3c5b093,
  0x31307d52b0950a3eda524a4962ad84800a9b53aa7c1400200801c1c82d0b07a999aa4019ae24e49863d1edae156354630cb54a511e634c1fb3c2b38d95d6fc09792a666c8c4292a001536a712826e4b591cf0001536a7414,
  0x1cb45dda504001536a741450a01e0b42c1ea6661a19d871548030751265d2c1b0b2542c18483e07064d8719f5745cd848001f83e07ad73126002a6d4e82800401c1c00f05a160f5868664cec38aa401a0f2a60eac380b039,
  0x731691768c45e65ac068d223c1bd250cf698d106439800153aa7c1c86cc2c1b00c01c040095a473147c1cb9a18947ada59f2d66506db4b730002a6d4ea9f0520e50400f05a160f53330e184d5200d07a0fbeb0ea05952518,
  0x400c0980c01ce62d25ad0561a872a624c2e6c7183977e83006d723829cd1aa303c26bd1ebba3127840054f002008068e70d4436d63a24528d43700d00153c008020d470514a350dc034002b055a0bc1582b0000060e35a,
  0x5546590e8387300020e39801b6900600e554c2c6216f5e65acc9b4c692d2c67b9800107010036b48784622bb3825bd7996b326651a580d00153c00c3673404c0600e07009c0902f202cb55bac3b02db9bf9c9382002a7801,
  0xa9b53aa78031be2f05dc2c1eb0ae5ecbc00d2f9df4bf96b3025b3617ce2f461cba4a12e65bda8b5eff9fd15e7fc0020e2b6732bb6d9af31a4344b5b4b56c0020e02006cad95daed5e65acc9994696ad8000013c2e600600e,
  0x200c03c168583d61580e871548035a4730784625ad7d6395312612028315b39b77e0e01cd70576c2c12bfe3ce5ae093bf00153c008020068f51fdae978db8f3b7b3968c4d79e7000008019b03c48c517a300d92f00054c,
  0x7fc705552b66167040041c2d664da634b69233dcc0008380801b00c7fcaaad21c1188ad8b5993328d2ce0800a9e0091e98f302ad8002ed0180395530b3820d9ff000a99536a754f1eb42c7550cae7436871e7001536a7414,
  0x838c2cdb03653c5d00054e0030719339e00f0b07ad04382026d21746b43114eaa705c0b10e9b606c0a953326001536a74140020300700782d0b07ab8a77e24e1c55200d690625ad4c2394f3aaa730705ce1963820000600e,
  0x6d6b2d6b9a848738eb28750c1943a56d36c002a7b766f2db42cc24001085544258490940041c2e8a8d8ea9c054c740041c7d63960f2a483e059df800a9e0060e1742debceb291e0de928c0a3e17265067aa56c264cba000,
  0x9c338a7224748d59672000a9d53cc24e333f39272000848e68eb1ce50ea1832874ada1d000001839690625ad4c2394ba1b6402c2d52ab6326ba4cfb4b1726d80041c0400d95dab632864d74b4b616000db30b86d6901c83f,
  0x5361d53213ae46d80054f0048450e572b5a002a6d4e82800401c1c00f05a160f5704666821c164d692a900683c312d6bbf63a24d309b654717dce03e070879875580e93900a5ae84a64cb999f704002a654d00400c6fb5c,
  0xae4faea98320280f41e2ae556886d216f1896b9d54b136c002a654da9d53c00802007072a1b9e00f0b07ac3464c01804d87b5a6d9ad41e53a3a8759e78515ce29a62a8554ea0014a8308613c2284708c0054f00200a0e02a,
  0x5e5555d89825e4002a7801005071935870615c81b17154b54dc818f0280f258ab131e002a654da9d53c01c1cb0f158182a6574ada2c81dacb1608f4578a6e41d54b164c000c897233f14c0000100400e0e5ad36d61d4f29d,
  0x1532a6d4ea9f0500080283906a8243400f05a164238ac666c3d5200ca98985ad36ceac19ab6126ea15d0b064d59e2c81d8b115ea9af28a6478690af1a28f9a82e93046065a3ed49a4bc9baeb64c002a780100554c0a2b1,
  0x200a0e01d06aeaec3dad21ca9ac3213b58092d5b26001536a754f8280040141ca090d003c168583d611b2633361ea957206c018985534226d8b88320296b81e09356263eaa8fb5e460930a6049440068aa45d262da618b,
  0xc312d69b640224dd5d7206d54dc85ae0792c5d53ab001532a6d4ea9e0040141c75761ed6c56061690872a62de9855b326aca479795ac8ae0922c5ab8b2eac0054f00200801c1caa761dc801483d09629baa962bc80054f,
  0x5d667d748fb172d2d75800a9e00d1f2461a52c40054da9d05000c1c00f05a160f570508ccc8b0869548031b6126f10578d16a0ba5e4cb47db3c17592f5d6002a6d4ea9f0500080200662e1a00782d0b07ab82846666d2552,
  0x86954ac3806b488850fc1eb5a6d8622a302824e7245fb5d096b2c5348c610cfae9172d2d75800a9b53a0a00100400e0e5043170d003c168583d611999b0f5480313044287ed69b60656b81e093750ae9535678a72c4c1184,
  0x7df6bc945a9846002a78019c0e38799b6001536a754f8280040141c86801e0b42c1eae0a119995d754ac38067d707ad69b683e24c0a2137475c872aa65480921a000a9b53a0a00100400e0e00782d0b07ab82846665d5aeb,
  0x97030e5bda87df6bc945a9846002a654da9d53e0a00100400e0e03603a0d60b42c1ea6661a03905c0bc080f920640aa90063ae6d9d419c3ab64db737f5046a5250bb350d911acb82fe719233cf96a3286196b34f2da5bda8,
  0x886a11b9c1001532a6d4ea9e0040141cb0e04c0600e382e7803c2c1eb0d91d8de46801804812020ab8665944240b01783636ce69d44243ab64cebc236dcdfd4123f92368cb5c9047d23e5ac8e46a6d4d3a4a1943265b363,
  0x3708a1081902ca910e9072ecf3d2506d3aadfcd49b54521b40054f6ecde4d486d4501b40054f00200801c1c42507ad6a3b1bc0e61b03f04108a10819590a74838f305c0bd2a21d06d090eb9d56dcdfd410593529c525045,
  0x6f277c2ca28704002a654da9d53c008020070710921183c3781c82086d08a1081953aa901682f20e3cd0ea5406d090eb9d56fea09b74910b324138c8f08a11247237382002a7801005070ce5ad83c7046f436ae4a795082d,
  0x1943260f00601201216234466a0a110ea38a8d6d6a3b8435a42504434edb00c8162dc9c2d429db5f6a49431625e5518308559f579ea2d6234b3c002983f2b656787659e0014c2975321e94c0003e67e8fea983f4002a7b76,
  0x1e6089a8ba82ff2c461acf54eb0567800a9b53aa780100400e0e0ef1d908a0f00601201003c2c46870532c21b5b5c80c81686ca90fd21d04ee08111d73ab64d4137f38e71567a4a36b5a51486e59e002a6d4e00200a0e1af,
  0xb5a3321b3c47053801c9894248fcbbacf0010701e02d53ce080054f002008838f34ac1b40054da9d53c0080283824dcf2eb84601e160f546801804c1e3828eed6d721990d9cd29e0da0b40da3f8450840c8162dca910e907,
  0x53b1400dc4f84508567800a9b53aa7c1400f05a160f58688d0ccacfaa4378035ad86d080090104256501c83636ce6871c200010720f41f8400661129d0370800054da9d53c008025d708dcf0078583d5678060123791d86d,
  0x53aa92280290541b627c1f842ac61145903916153c573c6749bfb6e08a798efa70ad2002a654da9d0700b48283d08611021902a764039e0000060e38283cb3d0e8168430880f81b53b08c0054ca9b53aa7c1c89a0c60f44e,
  0x2fe33da2571001070c097c6842140054f00200801c1c4a49592a2d68684087199c198f3ed196b6885fcbe248204002a7c1c5e6b04b59941d88f8c097c684b580054ca9b53aa78010070720f44d90708dcf21e8ac0c41844e,
  0x312d10bf97c48cbcc0054f00200a0e23f10a624b5b43494d10681020005fcbe4b110a00000802007070168de47687611831060041641071e64095f0ecae2671e796b10ad10bf91e49034ab8800a9f0717996b10a8fa58d71,
  0x3528a5139d5234002a6d4f002008018623f477cef006462756c9a822348a51a86e0c40002a844596b288d11a000714f31e250508c000037106ce16d7100000a0e0deae28ee11902338bceba2491925f1b22f300000e0e16b,
  0x828004010038380fc1000782d0b07ac34468666105521bc8ec0356919803157029054bcd0ea235620c41b2921ecb208386d4a8b5a1199c700f3c8d0623285ad255b269a2ec595a8b5efc1f709d13ec12d7800a9e004011b5,
  0x8475c5c43b347d0b4f19c7194324d7a826d88bcef3cf001536a741400200c03c168583d61a234333082d7d521bc8ec0356919804c0600e55c0a4152f343aac4188f65901b611b883a50b55f0680a35c825daf001536a754f,
  0x333082d7d524763780303907005ab48cc026039570295e6ac5e799c0a25f5a23641516bc0000149414436bc40a2002a780100708c7b38885a1a028869350a0eb93906dc78c28800a9e0040100347ed687b0393128edd8a4a,
  0x83965e5606f49032aba24b3121bc0000343cb201886900153c011071e61b52a0e3846002a78038388ec6f56995965d5a06f027689240ca1975d125b642d6624ce3425903b079bb385a002a6d4e82907003c168583d61a234,
  0xad341c09ac057f5c81884143c0e5b53831df5cd2a8f66d4002a6d4ea9f0500080283801e0b42c1eb0d11a1998416bea94234763780342dad2bcc098696fa8feba19c176925b217c85a0000096b312f112537d1c6df400003,
  0x200801c1c82d0b07ac344686661036aaa48ec6f00689b61dc1c1e4420c41844e53b1422402989f11aa9c1f888ac621011706000008021bd61d67b8243ee0c0054ea9f0500180782d0b07ac34469082d7c2daa48ec6f508,
  0x88c000019772f292db294d001532a6d4ea9e004010038388fc03c2c1ea6400498970e929b1cb82ff2c5284b5acf2da5bb4e14efbc943f27ea53658800a9f072bdc3653a06d5d2a9ae40590930e25d1180054ca9b53aa7c14,
  0x82d0b07ac200228eea94360216510912e0220020e41e8683d62323484707c0c8165480440054ea9f0500080283801e0b42c1ea6661043486d5491d8de4691186638207e8481402253c874a6a3f962624c80f3494d79b60b7,
  0x838a754f04110a002a754f8280040101b86801e0b42c1eada80881684a8ec6f234aa43315494d47e214c49906c8d8d250d029a00154aae0370b40054ca9b53aa7c1c0631341829d89d1400dc4f5530800054ea9f0521a007,
  0x332da808c345d75480323b1bc8d00980eaf169e11841570afc379026fa672ba2491765f1b22eb0010720f0f5868bad1a42383e0640b2a45d6002a741400307175c4683d05a160f56d48ec6f23484154842b8243a53575800,
  0x8971251fd51312e1d54a4a6c4640be23e16c33db0270001532a6d4ea9e00401c1c09c87a26c560624b81844e57ea9153c500540a4369d289eaa558c593c679a2c37f8ae77db727008a78c0054da9d0500141c00f05a160f5,
  0x8388ec6f04e3c70780b1e653aa7810d7284a7980054ca9d53c008028391240b44c47637a2584e0df5460f2a984a7991fa7031264079a4a6bcdb05b9e6000004ce1782eed81b224a168d94f3000a9953aa780100513066016,
  0x89f54e0fc575531622cc3400000401587704216a9d721142280054da9d53e0a00100507003c168583d4ccb6a0230d175a34aa40191d8de3cd08cf18160df07e0f37d47f5d0ce0bb6cad81b20b43cc00001a1e0d20c0f1800,
  0x4922c944800839078e082103308a109c10015360e2895483d08480620e1b5539c1216b04b3979382002a654da9d53e0a00100400e0e4168583d4ccb838688d0f355200c8ec6f5871156b60f22189b1581883089cafe28029,
  0x20e3cc368fa2124052c00c0200495590b00cab2ca2c12ce0d8ce17f153091a1a893aadfdb71a93c0928d52491962b9aa1aa001532a699416404c0635455c6a8ccb8624650492b2a3540020e3ee7d2550cc8000042ec65354,
  0x84406c0fa9d36c002a6d4ea9f0500080200707003c168583d5c1a34aa48ec6f1c102603007010024ab90959436c0bc1b10b2195ccd52c84c50547900684875cea9d45048d4e32c12ce5fc549926866d80054da9e0040141c,
  0x1bc6a90e831060b3d5f9b4590040031071e61b484abe58242cce1672fe2a5a1a89332931248cb15cd50e0800a99534ca0b233248df9bf82a8664000140640a5571aa00153aa7c1c00f0b07aa3436c3781c8164240420f421
]

private def stream_4 : List Nat := [
  0x21296085aa700c59d608c12fe2a5a1a89332931248cb15cd5144800a9d53e0a00100f05a160f57068d0db55247637a419c13540e40b39e0215cd75b8e720430e08000063dc792625d6000799095595cc0054d00200a0e23b,
  0x96cd8db64b89692dda7b7a0016c9a7b5e15e0440054f002009d99b647e8f4610ad6a2e0c005b21a4361af1b6000de9bb1d46f4000008020da778f03795089c4ea9d40888d560800a9b53c008028388ec6f2a453a41c7986d,
  0x96f2e144800a9d53c0141c03601c1c816020961d93b354eaa46c195962d8ebccb1001532a6d4ea9e004010038383791d84e83ca2420021032106bdc250440fd0e82d712ab4031051e4a81bd2c17065e0bc81148e93a5a8ca,
  0xda8ec1c03909c42485a544ca9600b21254e01a16828042a2560bb37643486c3876c75e5253783a875519b78000004013786f26ccde07046ade0001d73a8755469d7001532a6d4ea9e00cbc1792eed5d2324b15d2d65b363,
  0x1a4361c3a2f6c75aebcb7b4946ccee22808a16d38bb2000008ef1e05089c5190443bc002a78036f43791db78072b040b2eb70684a169782f25dd2324b6d8329bc00000243082a61582002a6d4f00200801c1c1f441c79b7a,
  0x6f0139c19aa8408740b03985ae41539782f25decd36c764002a6d4ea9f050008020070707d1071e61b403c168583d51a1e63829508610b4b15491d8066f0994271aa8408740b0380730b4ebd7354e0a144821766eca589de,
  0xa9d53c0186d21313485baa8600fc18c4e57eac627c50860002a741483905a160f5468799d95521cf08d75b7883d07c0c81654816c0054f0020400938e6f0002a754f8280060e1c100f05a160f5468799d955247637975ac1,
  0x3bc924568cb6a87780000348c92c65289001532a741400f05a164341742c86dd52583055445b82484fd7bb2425e7780054da9e009d9a3b1bc0581c03986c96159483354019cf00e79e31c6b3626a22b85924979e002a654d,
  0x82a78dc1806072671c82a72ef5ecbc0116d8924c29de001532a6d4ea9f0500141c38201e0b42c1ea8d21a436aa48ec6f4309066a8f1aeb583055cf0160700e5e780688604c07390564670bb968880145a544151310863144,
  0x153aa780200f0b07ac34012bad60c30766ec91e8ca19b636d88b8764002a70ba1b662616434012f1560da8b70ec80054f0042b85923d860002a6d4ea9f0500141c00f05a160f54690d1d91deaa48ec6f43609d0c175ac1,
  0x170cd9248ad196609e2944b516e0ef000a99538591958590d00980957eb0414a882896e09213f5ee4bc9bb3666c002a654da9d53c00bb1012010f344302601e16039582ecdc80d418f101b1441765108a2029b5cafccabb2,
  0x84641c7986d21361d1da5221601dd4a5800d6b4d521f840b3e11800a99536a754f8280040141c3cc01e0b42c1ea8d02d9deaa48ec6f4361cf08e292c15d678c0301607307dc841e88110dd94413385dcb4442788d29448c0,
  0xb0a093884446a1ba6e800a9e004013b3300651a8a3f47a2b4ef000a9b53a0a41c00f05a160f54690d0ef55247637ac3c2382b07960806b5ab3e6e81435507e118008380c4182a7548afc162cf001536a754f002008018fa,
  0x729555735a3aa77817b7f6dc6702c28292324247c8e46a718b38c01525fda5b4333261924a4c15a32daa578001536a78010050720f4361cc3d084d9e4aa96153a9d00c0fc0e02e05877aac02f06d4461238e3aadfdb71e0,
  0x8385acca34d69636ccc800a99536a754f83907a26d9e54ea740e45005512a1944e89f1280054da9f0da6e8e61e8424060106f09552c59455842c8080606c0e6bc4249ba002a654da9d53c0080283804c0600eaf004009378,
  0xda002a6d4f00200a0e25807e6640600655c82cef0c0152305a5a49300619a1a4c15c351aa1de001536a78010050712c25589401806010024de1562ab2020e4cc9de43a82cce0c01525fd24b4b6863285724c6a83511a000,
  0x200a0e3902d7596d20130180392b5725660d22f8243263748f34b5e2ec6b89b70a68d51486e0a6002a6d4f00400d1a0394b11292aa1e00c664ef20bb48404368c1180925789813bc002a7801004ecd1fa3d30c2b463b53,
  0x39c19032a86ada00000802adb5ad1aa333ba8cc0054f00308c49b0071c09eb8800a9b53c018e61e937484a588947791a006026031c83aa56642c1a02a8beafed20531bad451a000a9e0040123f47aecc638ad6a2d440054f,
  0x47a82d2c0ad3082ada83ed170539ffbf2250ffc0057102908d542aa04e16c0054da9d53e0a00100507003c168583d61a42386d5487a1099ba9552c0f83ce019bc25683d6795383f0400e6b883c05a8ceb6b796ec7826e800,
  0xa9b53aa7c1400200801c1c83c01e0b42c1eb0d211cddb3d5487a0e6212a9d1a2584aa0fc100393ce24c0305b55295911a1e02959c1b2bd6000aa0dbff46682cbb277ada771262323ba8bdbf9b77fe002a6d4f00200a0e23f,
  0x7fe01e0b42c1eb0d211cddb3d692a90f41cc42553a340400e4f38930b687911d86028aa1552777fe002a754f8280040141c00f0587ac2304024ea930071c6dd3ba0b766ec51e8ab30c611a4a23001070ca1935d2d2cdb800,
  0x153dd9b51328d440041c85430054b496966191a000a9b53aa7c1400401e0b42c1eb0d211cdd7ff5487a0e6212030072344b079c4980609ccb55505bb4917d3bd867668f4ca0539ba000c21815e36180054e82800e0e41e,
  0x66a16dbc233781079519a8b3d17eb6b6d446002a754f8280044980782d0b07a820072ec5d9d5231c87511d7186c88c000030a60300732d55409e2f8dd754d4429800a9e14dc80540a600001c1c83cd441ca3443d5614e053,
  0xb4814c0054ea9f0500180782d0b07ac3484688c7a0e69bb54884b90220419ad0530a8ea849b78446002a754f828004010038380fc1003900f05a160f586908c7a0e69bb54884a55220419ad0534ca88c49a3443ac390f02e,
  0xb0e4408306db46e402a06d0000040100383887d10d8705aa7036800a9f0711a42a7661b4c35a318e2ada15a3001532a6d4ea9f0712c58700d07ad6c4d0a60c6272a753a0762802a89f0c82980000200a0e58743e0a4d529c,
  0x1eb0d211a231e839884d52b0e96036c1e00c79c49d14b5a9595383003a0d98005b028aa555425b56092d5800a9d53e0a00100401e0b42c1eb0d211a231e839884d52b0e84c369e7126c012b0240555babed6b600002a7853,
  0x292585fdc06b642dd263fb001532a754f00200ad199c492608c224c6bf2f6604be97f68c00003839594585a369aba45498448d68c0054f002639251a83668a2d1800a9e005d8d82b04002a6d4ea9f0500080283801e0b42c,
  0x6015c50d571001536a754f8280040100383801e0b42c1eb0d211a23b563d073109aa561d10a1f4b09543682d078018f3893a296b52b2a70296082d8324675b6d1ab01fe7713523239e8bc319d17169c59acf008ee1ab3b20,
  0x1e839884d87220419ad21f442a8d2a86d4ca0f41703b66b0ea2f893466ec5e0211ada6a02da28366f38c89726be16c0054ea9f050008020060741b00782d0b07ac3484688ed5d521e83988491020cd6836a34126ec5d998e,
  0x4aa1a4718f820242cef2c874365420d948495e0ef00000204dbc26186d690348690010720f2a4b3c88c0054ea9e01e1a423446fec2d8f421361c883900a8fec0054ea9f0500080200707003c168583d61a423446feeb8d52,
  0xa9b53a0a0010050722b01d00f05a160f586908dfdd525d75e20a9de00d61ed6a6783ca922e55302907e10c258456b40054da9d53e2b8f58471781245886516a2e45c00000c881064c55e00054da9e00c1c83f82ab0511806,
  0x314002a6d4e8280040100383816c03c168583d61a423b5b54960d785d677a0ad8743e8840341e07a8700a41f0da24e8a582548628c718231a92049800a99536a754f00200a0e3c494c2f65398aacad2d264a99506280054c,
  0xa9f0500080283801e0b42c1eb0d211bfb12754960d785d662a0aa5572110c0659502001a8ac402170d930869b494581c441566eb221517a30ec8ce1682eed29e22891703659b34b492350573c5b516e2dc00083907acf2a7,
  0x4a43e80054f005054798fa20e94883800a9b03a0840f81e002a654e8270420800082758609800a9d05609c13001536a754f82907003c168583d61a4237f624edc5525835e175d8782ae4152aa700d17d33c15001532a6d4e,
  0x400e0e41581e949298200720fe0f1071f43940359e894a750c82e05f562190366a54455ec0e71b090eac4a00153c0080281edfdb71dd46a1ba0700082b03eb216e328d49a9000a9e0055cb8e04e3cc0054f005054840fb,
  0x1532a6d4f0070720ac0fa1c0e41f83683d42c6f0e5aaf6795350c36e4bab20ff4029dd0c87405e1d000002007072078fc0400d87d0f81bd0792f2a11ca80585b528450860700081e47905d658c200230c638c6002a6d4f,
  0x5420020ac0fac8d4810421865088db874001532a6d4f00200801c0fa1c866858f81bd55d2b257a180187982e4675b5bcb763c03cc0054da9e0040141c81f07a250fa81c41c100364ac95c728060e8a8500b526170861130b,
  0x8435b40054ca9b53c0080283905607d0e1f142c7d8de54c842aba5600d43119ce4adb092b6800a9e00e0e40f6160da0f44a1f441c730200720fecf0745431850c8f3a22e358580000200a0e4151802a5a599430c909260c7,
  0x6ec000ca16e6b03cc0054ca9b53c0080383903e870e683c8790eb0ea1637aab8f3a180515542504f55c0054da9d53e0e41581f07a8c0deb3d6b10856d00d45c72bb4ada0020e40f83c0ec100391f437acf074ada384f4422,
  0xaaee340a421865088138e171a002a6d4f00200801c1c82b03d2a0200720fc7d38d43c8758741e1bc39413dac05d6783a4325468ccbc9dc6ec388033796ea190329cf51ee340054f00400e07bbb0723cd271a835e89dbb1dd,
  0x43c87409557001532a6d4ea9e0040100383905607d6448e938ce4bd9c232a5f4e297f38e604c19cb30a73cc498b31e74cc89d49167580669a93cc318e43a638000010070722541e6160801c83f20f6790f21d61d562b68e6,
  0x7241e95d2a1e8a9a9580006cc3a95000a99536a754f8390560783871a10ab6d44a4841c7a29d1f751692d46a4d51ea4528a934aa959b7ac86386fd2b00000e0782a05e866b680000200e0ac0f1f441dc683933263ab22a1,
  0xb008c02e580001070ca193696d645338d001532a6d4ea9e00801c1c82b03eba0df17891d22cb597060061cb696ed64c70000050569583920f55e950f431c4207da591d83c6d3d2b00105607839333590c70df31c0020e38d,
  0xa2eed1da000a99536a754f00200a0e4151f51292925320e3941041e00a1d2cf29d05c638ca5b271b0c95316e06cd65100d761648c923f85ec5503eb246160020e23226ec7d8f1656160020e32062c5511900000400e07a32,
  0xe837cc738d48e93a5acbd1792da5f24597f2e2644c09832de624c598e3840054ca9b53aa78020070720ac0f54c37c1041e07b0f6190f348e93a5acbd1792da5f24597f2e2644c09832de624c598e6380054ea9f03e8c0e5,
  0x278001031205a8b9c9dad400000801c0f21641cf02b9500714e308246ea3c321c5000a0540066500002a654da9d53c014153ba78246a2e9192282e85f916a08f0000a99536a754f00400e0e41581e3eaabb0b83c41c02bb4,
  0x4a60801f83920f6c873005b3d0c83a29d2dd1401735989e35c600db1e6d34859c5572e3ac01c63466eceea814fc7943944d7c913951a6e3b89c4bd93c81a8ca041542461f592072001536a712825afe08e1655a8f85f293c,
  0x82a94c7d30b83c41c030e6b3c1d14e9bb71a1c8390000050720a9bb18230054a45696600dd800a99536a754f00400e0ac0f48e93a5a8bc96c9165c0c33012ddac9bb001532a6d4ea9e0040141c82b03cca0fa61694a2541e,
  0x97c9165f8c3980d849e000a99536a754f00200a0e40f83c41d530e10400fc1cd9e06c0f6952a300a4012a22cb0015c2e85e452ded4148e92323e4830b000774f5a8f4de11d16000a9e00a0aa2c45c8942b857001536a7c1c,
  0x1792da5f24597f2e2644c09832de624c598ec2c0054da9e0040100383905607c1e6163e8838391c24f2cf35a00a01ab6d2a420a7a2fdac81c8652b0e50e93909e000a9953aa780200705607beb71ad683a0df48e93a5e8bc,
  0x2dcd35a78ac81c000014152103ed2e0e100153c0140f1f44f083b0b6b5390740e44a9390000020070720ac0f65a080062aa71b5906f9682f4939a60bc9c8002a654da9d53c0100382b03e95907332016b20df48e93a5acbd,
  0x1be6ed2724753b2f45e54597c916a34bf18752260361a9352ea540e001532a754f83905607aa60400fc1cc1e06c88ecf432547492948f1a034a281526a0754282abfa0f422071bbb645bac440e0010720ac0fac8652d90b0,
  0x48b2fc61cc06c352c0054f00200a0e40f20ea981b03d5464013022cb0015c2ea296f6722a5800a995340141c82b03e0f54420f4ac9e59e00b3fc70d5f81cefdda25c81c002a654da9d53c0100383905607c1e81d679c6d64,
  0x84cbbdcc5649c8002a654ea9e00801c1581e386a590704003185b5a7d6aa9c6d641be93923cbd1792f922cbf187301b0d4b001532a754f00400e0e41581f0787090707e0e60713cb3d52dad3eb71b5906fa4e48f2f45e4be,
  0x4b0a8d0a4ff1e357e80d02a07415305061caafe9597b772ef8619806b2f485752b00105607d64832650b70db6b34ac0054da9e00401c1581f392a59070400fc1c80500d4ae9535a576ae82156d1e2889080c404f17d0c814,
  0x4bf4368730b001532a6d4ea9e0040100382b03dca56405494c6fd0605c91c570cd194851acb5630147122d1d2f7479cd2ef001055e93b83014180054ca9d53c0080283905607c1e20f3901003f1c3679530080130c81b03d,
  0xaa15400054ca9b53aa780100400e0e41581f07a95c0ea8948c838e1b3ce3404009a4559185a581bf48123aef279515d2d4683b520668caa92bc60e80000703c7e0f84be4f00054ca9b53aa780381f47c709075df42c7550c,
  0xa9b53aa7801839056078080128e86fd4372894c1759ba0c850570cd1945a1acb567c6d30c05401e25eea0ba7562eb6a139a29e48c9212527efddf9933128b76ac91d5c8814912e1ab2002a654ea9e00a0ad271cb4929325c,
  0x4b1592a80df55491e875595c8e55570361e2ab572000a99536a754f00400e0ac0f039418210194a7591550dfa8691ecd0ae19a329acb5630150122d4132f509cd2e4001532a6d4ea9e00e07d0b1d54312fd0da1d4380054c,
  0x1002402d9b444a750803d1f743ad62584325b00a40e00153aa780182b03c70d2320f52d720080121092c55083b489c6d64617480272ef1e24f2c5ba54200ba0e800a9d53c0100382b03c7082007e41ea5d2b01002406199,
  0xa9b53aa780182b03d27cf69a73de5a4d49f13f26acf99f735a7d4f900000401c1581e5acb630b7c66546fbb849e918612ef00105607d648326558580082b66dca16c001536a754f00200e0e41581f07a0702007307483d9e,
  0x79a91de44fe18642a6f25a9faa4a7c8aeb34329ab21938e10560292001532a6d4ea9e0060ac0f1f40241717c5867e8d71b244c724e59a15008e2489c709124165c8f3df2394a9f10eeb39649f038e0014c2953eaa540054c,
  0x200801c1581e3ec840e19c80801cc0e52441c02806010bbcb656476e1086fda257691c20cfe4326167ca4f9faf8d77800a9b5380080200705607ce420e0801f83981d0747d8ef1d80200480c00a5b177b0b76e37c055a2,
  0x59a7c169000a99536a754f00400e0e41581ed5aa1b59a803c8788eda835d1605420126012fd0676ed50f89b23e46c5fe04b396720e32d35a6002a6a9852a7d54b2910f445d4d2950000060abb8184f49278c5524002a6d4e,
  0xa9210ab6d8b4210380054ca9b53aa780100400e0ac0f5de41e7241d0400fc1cc0e332020048050195912c16c1be10923a9215c3346559a4320480804152ab0d5d918364b4dfe0e539259d402383e272e4884892123e472d2,
  0x5a5591e43b71bf689690000070720799407a0baa3a9e1be5ad244de30436e892d200153e0ac0f8328f8c10db194da6a3800a99536a754f82b03ea21079c907577820073038ccad20100240280cac951687258a8d51ea42aa,
  0xa9e0040100383903cca02007241e722ef1c23ec7d10801002402ad20856798599583c37cb5a487c693ed1344178d08769005769781e8412f6ae6c64bc6dd2440054f00200801c1581f66d0803f0728881eac0b583c485219,
  0x328081169b783ca986faaab3c0f5240172dc85002b592f630ddcad2001536a700100400e0ac0f1f63e88402007e0e6489079c8bbc70d6476e020048051bf6896924779af227f0ee0c21050c9859f293e7ebe3922002a6d4e,
  0x3e0002a654da9d53e0ac0f9375f2c517a055379cd4982f6ee5b0980934d664c9f00010541e82e72ab340054f00200a0ac0f2003910a1074583c116d7cb005e8ec4de7f8e10d085d4de8b82caef001536a78010070720ac0f,
  0x81e971669f020f03a720201ca3c00604e01002516aaab48852c59f0001532a6d4ea9e004010038390560790781c3867202007e0e52e2cd7d6020048f045abbd6921493637d239f0b48ae8bdbb9186d31b0c989342d64cb59,
  0x968d85618001e03b8b384800153c00c1c82b03ecd96c0400fc1ca104440f54f2c05a56906fd8b5763c0771675a40020e41581f5920c9942d636da5ad200000a0aa5c20f038101f01ca3c0210195547c00054ea9e00401415,
  0xa9d53e0ac0fa5240294255a4d4a40054da9d53c0100382b03c83c0e923390f802007e0e40400900ab482101961637c242bb5540d8208e54a459ccdd8c700ff0e02794f4194342283800000080282b03ddb8dfb4493e890be,
  0x54293a0e800a99536a754f00400e0ac0fa4841e074919c8080e00080124f292d0e09059e94a2d71a1086fa47a505e8cfaf19812f65fcbe922002a754f81f49c725264aa120002bb5720f4b3800a9e0060aa104280ba94000,
  0x48e92460a3400153c01c1c328ecde70c0152d2e0e800a9b53801c1c82b03c0300920f3901041d2123987a35a220419a8a34724e7417aaa5460327200000400e0ac0f07f074839091cc3d039351018664ddaae557691c9176,
  0x45c165c2000a9e00a0e41581e0801f83920e702721091cc3d0714294a69552935183a3c11a2aa0320329422c376a8cbb58007a0b8ec3747f8178d734248a684d6a710bc00000a2c2063c2c02b93b0755c21bb00000801c0f,
  0x4a48b1c258007a0b8ec29c6e85d82eaf16935b0809a135557aaf000a99536a754f003056469d8454dd1378589152302cc8b5a3579eabd6401578003d93f67f94ba995a21ed68800a9e00401415459600ec3840cc17547a25,
  0x83903c100395540300a2a34325d8bcb3548ed564e0ae93a93e8949f69327aaf000a9e00a0ac0f20e0801f8393813902f4292123987a253084949a8a55a503c0bd027abc030271681ba80901000a9e00a0e415a5041c720f4,
  0x982f040041581f590103526b4e3555352001536a780282b03e721079223d101020852424730e24a4d452ac1d4a60147805e0840655505e00000401c0fa500fc1ca22abc09d0c8143550f080a770bc002a654da9c00401003,
  0x97f2e061cb69812dda81c0000758e705750c7742aa816a2002a7c1581f591d999476600001c1c81e0801caaaa540640606b5774a151a191c455a72000a9953aa7c1c82a0815500c546a85e08f397a6191a4be6b12fe614c0,
  0x200a0e40f81c0801f83940441c848e61e84f2872584aaecd2b009ad86505838db64665a6aaa5722a05301905c051a7b51b00774d1a6b3460000080282a8d0e024249830ab6000a99536a754f0050565e8bc4692f922cb5,
  0x81e68c101070bc3ee874911e84189e0e6220955d9a5683a8d0e056c5e2024600c379c914cb83b0840655503b00000a0a8c017b4a05e1002f459d552b91c402c1d82e6d07390c5800728b01d80082a738ec37439c002a754f,
  0x96f31262cc798a002a754f00200a0e40f81c68cca02007e0e4838e62123d00419971b6ca0f072b3d0c83a16e6b22fc600f32170f47525607ad3c2ad800ae17514a350dc1c8001dd3caa3d408550aa002a754f00200801c15,
  0x71a418883526b4f041d800a99536a754f00200a0e41581f5911a4c596a304600a948ad2e5c0c29902d062a4c98f2f65b4be96f2fe624c1346002a654da9d53c0100382b03eb223449d2d65e8bc96d2f922cbf971322604c1,
  0xa9b0560782020f2460703b0bc424730f420c4400280627943916c1dabc1080caaaabc0000080381f4a01ca22abc09d3ba1955e052af000a9b53aa7c0e0764247a00500d55d2c00881c002a71079220ec848e61e8020d1872,
  0x82b03d0e5874300a95340e0015340141c82a4247d9082ac41c70d877260140341e058072b6d9b864a980d55e001536a700381e0e6af1079230381d8082123987a106220014033526b5391c6842a5117cab2a1416864ab000,
  0x3ea45966228001531e9ad0228f4c0054e2307c4f929b3e4002a700100400e0ac0f35d61d0fa1a2f8025b9d5d3ba9a54628b08c118004150ca722aed5d0010720ac0fac9064590db6b2650cbd8777d5d4c2a9d0760000141c,
  0x4263960f036af80a10fda44340252da589ff57e80d02a0697c1d97b772efaba8c308ca75a6580034614eec32524204f91c645011cd08435a07d48b2cc102002a62d0228465482d0001536a7c1581e9b4e43fc450134343d3,
  0x4308720f45089a0aa2743289f1400054e00200883d5e2ac2060713ca280d81eba543e02440800a9e0040100383903d6695610361d098274340a81a29d102002a654da9d53c008020070720ac0f5c897166d5eb2c41ec3c0e,
  0xb0e972070f00508b50d49b2f687ddc90077c30da63619312685ac996b28580041cb14a8c1521f00153aa7907abc55a2822101002440a581e82040000100400e0aa2142c87c16a21001532a6d4ea9e00a0e41581e0741b587,
  0x746e11c200000400e0782a05e8690b000a99536a754f00200801c1c82b03c70956b2d49083881b0f142073eb4420f4040094268581413ca4b4510d3a3a52a8c1302a830bbc7025f830002a654da9d53c0100383905607beb,
  0x4440520fc21844aea13256adc156b5b7345273c27a810ac8cc0413c45b6913baef00153c0080281e9592a0f84ac002a754f00200a0e41581e41eaf0812ad65a0c5878a03d08322154602004a164aa83d0c29c1f00981ed14,
  0x833fd09c1f43557d0f834a036921950219807281b934bf5a2bed8c3c4ff1e55a630a6e9239ba001072c3aa653c85972000a9b53aa780100400e0e41581e0741a83620f578ab384b0e0140341e54c85907a9e04e0928a21a,
  0x400e0e41581e41eaf156708bbcdd5875c80140322183c0f41d01701084d780284340d10fc322000712fa5572666eb4568001532a6d4ea9e004010038390560788120f578ab2ef00a01ac3ae44425b129c1e07a0e80b808,
  0x8b516c0054da9d06083d5e2acbbeb400500c8868a008a504f2871ba07a0e978568001532a754f00200801c1c82b03ed658701086a0f2a60488880a41f45b2ec6f97ab49378cfaf15d33025ea4797f2f8dd000a9b53aa7801,
  0x4eecd40054ca9b53aa780100400e0e40f422868bcb356ab16e4e24793a2b927d1293ed264f45b000006b28b049f16c0054da9e0040121320761c7856a8af16d0b56ead75a80054ea9f0720ad87573078f21d5864a2a2dc58,
  0x9e8a6c22830accd40054f00400e0ac0f42286929253a223c2b217575f594630c248c84c0054ca9b53c0141c82b03c83d681cc3d1c245603a0d8ab55e4a495402806b0e38a14a5383d5a87802e45a83cbb45b0286aa19101,
  0x8b6002a6d4f83905483d681e8e10ab33500d61d29906538a8d0b373001532a6d4ea9e0040141c82a0d99a907ad03987a3842ad5780e83501094802806b0e84d29c1e88b58c18c4488166e21233aad685160146e70cab756b,
  0x4d51512b1cfb408cd1c0520caa0d3fa2f0ad13431a2989ca10f2c4f04eac519800a99536a780183905607956abcdce92107ad03987a3848ac0d80ed87a284f292d0e4ac9540280683d4a12bd2945a38ab51768b69dc0a432,
  0xa9b538008020070720ac0f06ccd40e83520f5a0730f470855aaf45ba2895802806b0e0229459b83c8ccaad6b4af5b8830f0864ae40a21aa23590bab8731a5b61a98d001532a6d4ea9e0040100382b03ec24551c561e290f4,
  0x2a6ce19c0003ba7193f280500000061a331506c7838400107159aa5018dcc0041c20e634992a50184c80054da9c0040100383903cab37331a41eb40e670961e8a22100a01a940081c50a55182604e0921e21a444050c6800
]

private def stream_5 : List Nat := [
  0x696d305c8cf33ed247e54956552013d465595240054ca9c0060e009327596d916b696d32cb8d819e9359c0b22ad44492125280c9d82b061234440041c7defb49bd11001532a6c1c2464a1f79560015360e5a885efb494135,
  0x2f6ebdd85480aaa012daaea22750005800ae6baa400000200a0a90731a386a825c3466281f0381cae600600e1fe96d575115016002b9d40ba8d4ea0000050548398d1c2dcc995504b895aa8000a9d53e0e4156e664e0dae9,
  0xaa0970ea1073140f81c0421ca0a8d180c01ce555f96b73064c7f8551e2d315617b75eec2a41d4001532a6d4ea9e00a0e41581f422b40e120f5412e1a33147528399307c0e0210e52d6e600600ea0ae69a6502a034027faac,
  0x1c36d478aac0465ed10baf7615202aa2c01c8b00054f00200a0e41581f5a070907aa0970ea18a3460f81c0421ca2c02700c01c5adcc1936863fc2a8f1699522c0057558ec02e97b4528d4371d400153c0141c82b03eb40e1,
  0x326ec1539d473094e8e4ffa3a3c6af84ea0347e84502a3d41e82bb000153c0141c82b03dad3eb20e6352e0e1346ba5a634b19ed248022c42c0a95039a01c1382a8f15585edd7bb0a90ec00054f00505607b9531a970803eb,
  0x4f441563b0001532a6d4ea9e00801c1c82b03d2e10731a386a83b01ca1080400942aeb8138f04368b41549b2f4e54bdbb9698d864c49a16b265ac8e5001532a6d4ea9e00a0e41581e972b40e120f540729a307c0e021384,
  0x946002a654da9d53e0ac0f7615129210731a386a80e501002421545a4a4f28721575cfae94d4945a700bd2f11ca002a654da9d53e0e415a8841cc68e1761540d1d3ca17515da042a92d687553da18a9e9f50d0194fd5950f,
  0x82b03dd810731b28c02b732654292ca529ff57e80d02a0741683d08a12ec00054ca9b53aa78010050720ac0f1f4421d81079fe96402806abe3b082501a0540eb3505a0f426854a309d5beb217554c084585724788410a17e,
  0xb2542abe44002110c0600e8c886e574568840c62ed568c4889ca5081dd591e68dfb2400001c1581e5ae848d11b744a0c9821be91a84000839055a64de6930646850900153e07a1542406418ab0a14002a654da9d53c0141c,
  0x9f200207d7c0154200500000400e078ee1c897a8380082b03eb24192d636e84d0800153c008020070720ac0f4a564a570f109d0795359e42a094142224366aa31000a155f00600e5552b80054ca9d53c00802007056078ec,
  0x6170786fd9a5873f4b5d9200000e0e40f9bcf8c6fd1248c309a23421793f40041caf8028075081c8aecb417ba12d12198c39fc002a754f00200e0ac0f1d8022c95070148550930b1bf669dc5a29f344927d0918b3f5244fe,
  0x965668ef9da5865adf1a4f48cad0c119b5729e65e1c347070c0054d0070560781004b578838e51f486c028063a4f9ccdbe700107207825a0ac2c6f97b2d0d31f3be70000060ab944440a682800a9f07207cae9fc8550959e,
  0x770f49490c548d2b00000100703c0830b01486c6f9681e3669f1cac49f2b00054ca9b53aa780100400e0e41581f578838e51f44225180500d3fc044f9abf18ac95011e340a81d664bd07e0f00eb4f641f3a15424c2c208df,
  0x30565d5cb4b978db8d61c851aec00054d0070720781004a41cc68e54360140358c44e5a0bdb446990cc61c3300153c0080282b03eb2419616ff2cc013018888de82944f60513800a9e00e0e41581ea95d74ac6168486fd9a,
  0xa9953aa780383905607d728be0e013d6d53d1590cc4301d192214638ba6b00054da9d53c008020070720ac0f76041cc68e538602004b7300aa949900e4a52b0725074bce655dd92b210cc78a1561637ecd2c32d6f8d2324f,
  0x42009d0c86b35802146baab17690805b558095219db5001536a754f00400e0ac0fabc4207d1071ca70c0280607c0e02156d72884013a190d66b00428d3a562ccd9004bd57800508b1762c0041c81f07ac541fb48ab946800,
  0x42110a2b45d8ba002a654da9d53e9210731a3ee92b7326549d2b526264002a780383905607c1e314d6952d9e0715b5080278be86435c1f403526b2549001536a754f00400e0ac0f7615788398d1ca0f81c04200a01ab6b94,
  0x82b03eda932a894908398d1f6396a283e07010a9280500d5b62ea1001009d0dbaaa1c4f1d706b1c0121c0388a528b43006c4eedd112a3027012472800a9953aa7801007056078380855263223aada88a2180c01c65a31a19,
  0x5c8a94128280464207d0e1434885c9ba900a02014817b18749d1bfc3c41cd14b7f71e1b13e07300153c0141581e846b1d63001536a754f0050720a80601241cc68e51c361d10c0e54a08d0b20f41e002a654da9d53c01003,
  0xa869114580291660fab284c3812b56e84c002a754f00400e0e41581f6d43990731a83ec3d6342c09c132e4b14095c9a1a0464201a22154e020803aab12954cd908001536a754f00200801c1c82b03eda90731a83ec3d63,
  0x54ae10028064321ac35800a9d0720a90731a3950790884d61eb18fba2802152aa70a885813826048382c4d89001532a6d4ea9e004010038390560790731a39507908b0f58d108fba2907a2b02354aa9e2bc0eb588581235a,
  0x4528d43706e001532a6d4e003071322772f45a0032f169668dd8b9c16c2ec691232484fca032464a248a9b0567c269ce000838fb49b95362cec40054f0030720ac0fac8ec4b5baf32631da5baf00153401c1c81e06406016,
  0x8390560790731a394848e61e8dcd2902704c090212190d6015591a3220388c9db2acaa9c0716b0dcd2cee8551b0139401c60969f8330640e28d9d89232484fca032464a2498230518e495db04b00153c0080281e15ec005d,
  0x346d2c730f43896cab28d84a6948ee85538ca0140a7e0cc19038a3676248c9213f280c9192892608c146392576c1980054ca9b53aa78010050542bd800ba8a51ac8e0c871247a7492124e491c4001532a6d4ea9e00401003,
  0x4eeab507800a9b53c0141520e6347284b04a424730f40515c9b9a520d6014132b23464407110b326628073af2d0e71400660960020e1a36976c85835f68631d40000a99536a754f00200a0e4156b43b2b6d8720e39402842,
  0x1f6002a654e2484fd9093f001536a780282a41cc69082123987a3734a409c130240841ad591101c442cc500675e038bd16850083c1504b216002a78028390555fb9420e63507a9d2123987a587020acd59252216155d79c4,
  0x7543940054da9e00801c151f641cc6c262123987a3735581095f35a22041a0da653461ac0302f4203ec0054d2163948398d1f64c8730f404e098120424ac1ad591101c43a8c500609c0382a857b001b8e79d1046a3147064,
  0x1cc0020aa1742e0020e10914c2c857b4a31a002a654da9c00801c1c82b03c8398db12394848e6b0f58d52c5504f1510d5a089a0d1539100a8ac80444f44313884800a9d53c018e51f641cc69091cc3d0040096e6e4071027,
  0xb40002079099eb6240040f1bc9480041c212c618c000a9e00a0aa564a495800109672ce40054ca9b53a0e1098d60555246a8d11a635800838425521070010552d8e500107084aa459161c09ac800000c84ba17420020ab94,
  0x42e41548f42f01aec7d744692f45e4be6c12fe6058f0002a6628a714cd3c3580082b03c84d64b1e63453b4e1e8000010032125dcbc35e6d82e05b8ba49c3ec001090400fc1cab807e000014151d63b077a5972000084a23,
  0xaf61aeb2574469314bc0bc194d8db00b46c6000ca98daf6641b1b4f6ae2d035800a99536a741c82b03c84a3b1ec43dc858f590a763402502d1a63555c8db1be382ba1f7591c3989320db2c7800a9953aa7c1c82b03c84819,
  0xb1e0020e109548a7c10d7b064add520000050720ac0f6c70792e41f77e065b1800a99536a7002839056079097208eec7a5c222d8d6429d8d00940b4698d557236c6f8e0ae87dd6431a640c4b4f6aedb05c3630010720ac0f,
  0xb4eae012b6300000801c1c81f079c823b6c63f47f0f94bc4447a41f77e065df80082b03d520f41f709ab20f4000424c49906d8d785d42600153401c1581e4240b25d562aa402d8fac9314bc8f4000424c49736b6d79ae8cb,
  0xc841d53839ae40000c82184508432000a99536a70010070720ac0f2128edc836377e014035724a56954f25d4c4401330e30c91a00b4698d557236c6f8e0aea130fbac8efc00001590d8dd0d7b7040890e8640004240980e,
  0x3200440054ca9b53aa7c1581e8ee203bf6b55ca21813018038084735631cad28fe00cab9a68575911a220c698851aa37d5c0aa0020e41581e426b25744693145e0bb1942a5b236c69a315a68002125accac120ae0020e41e,
  0x5710780780f00103d1d9032231c0270168da3f87c8f48da0020aaae72408a36800a99536a741581e446340168d31aaae46d8df1c154c261f7592380008384256404eaf6a881111100000801c0f22243c81a5e20600084811,
  0x4c01b8f49c238c9d5a6800a9b0560790977e8ec81813020b2163857b4a3f80334d69a002a680100507207909720efd1d90307e4156090c8da0153180f07005812c1f83c04c0706e3d27a8e127c8da0020e10959006410c1f,
  0x153c0080282b03eb223498a5a2558c19549142a8c6498efc0054ca9b538848bb95032a534a76d81540054ca9b53aa780282b03ddfb5a0aa8ee2057288604c0600e8e6d363946807009620c428df1b2354695803787c805,
  0x1e8002a680200703c6f0f91d40152f39d3887a4e31c24ea3d00054d212b20098100aeb1ddf8e200d1c00054ca9b53aa7c1581e8ec81c6d88110c0980c01c04239ab18e56947f00655cefc2bac88d110634c428d51beae27c,
  0x7243ed1a24700a5e50f0110000040141581f2aeb234d0aa931210c2724002a7ca9954d340054ca9b53aa7c1581ed69c823b880d36b9443026030070108e69f2384728d00e220c421e91be3646a8d2afdc90571e4efd29806,
  0x231cd1d9031e910236a7c6c710c0600e8e11ca208e78d110a37c6c8d51a50f3bf00a0193321e00103c8498947640c09857b64afdaf35d1f232dada1e0015340100383905607c1e8da3d11d90307ea9c0cc1faf604411564,
  0x26030082b12d8002a700100707207c1eae4191c82c853ae940403905a6a90d96c0000048496c4cc04c0659502042958d9500153c0080383903c84c1e4cc192b910a5905b0da39e43720cb6000a99536a754f00305607909,
  0x200801c1c82b03c84b901d63bc7623b20602004da54bc5b071d954cc04c0800558e0e50db946165a0bbb486942f0651954929240000182ae51d28297280020e41e83e1900b107b2a002a680282a3ac77d9500a9708616c,
  0x2120451d9032d8026bdda5590e9c0b567562aa6168de1f23f402d8f74b5911a1772f2dac540bb196fb1a51272b62b9fb1482c0c8988931644002a700382b03c84a3b206879248080135cad2813020ea9638392d8002a6d4e,
  0x47640e0f80f02c4440054e82b03d9116c0224451d90301309ad2d642f05dd8891100153a0ac0f2d80451d90364444404009590416d2b0b2f0c445f360968d907c8fd548444001096bcdb1b58b8622002a6d4e0030720ac0f,
  0x79d07cdb57b48e5e188b5718a2b9dc16c00153801c1c82b03c84c6d4928ec8183f2220200481309c041b1a1bb4ab1e148e702359185c192d6625ca0ba6903e46535b4920020e1092ee5a188b481760440041c81f07924911,
  0xd6ac5573cd76e5fc35800a9c00e0e40f2125acc69950d606409857694d0dc82b155c3480417f490d55ab8c90d6002a7d2842a8780054e00400e0e41581e4251d90343c5b01fa49010025d75a5032c2dd525f0205e47cc1e,
  0x7f05fdf98881245497aaf7682234490006aed50bfc6d0015380080200707207a3b206924758ef1d8e412b0080123d90f25e0c9078358e3af65accab4379431ad106b0000040100382af35dbbc818d5ec000020070540c813,
  0x212fb0af3f02a4001abb581b02480054da9c42403009510248442347242200041c2125acc6857072058c4813824afd5946d1b02edac3481b45fc793441100020e41581e426b201301862558aaeb645acc6b4a8da36c6c358,
  0x656cac0041581f5911a392098002a654da9c00801c1c81e4241c8163120e1c835a31a3d91dab2ae56c84925e4be0480980e2d7049a28db1b4329a40f23887a4e327550413142152246490a0af7654cac4c134672cac0041c,
  0xac8a22d941231a36d9c9245eebd44688e116d0542000a9d07084bec5116c096af75ea22d9c80083905484a44b50fb1f49501100020e1097d8fb89a3ee001536a740f00c0251d9032d81ac265720aeb201cabe1ec2206f0f9,
  0xa36b215f806012a114404cb6504a8d1b931a36e8cb6ba2e3684417f18ce99d55a87d96c0a812d5eebdad48a21324d926b3b19545581d16136c559d8000050720a909176d20791c44b8718dc9c24e86e40054ca9d05607909,
  0x11c0020e1097d96c0a831512c2244db03112002a6d4e00400e0e40f21201804b5a4761acb632bb2a1300980c01c5ac2bc125906241c83857c3d99d8f968a978653483887a4e31c24eb6540054ca9b5380080383905607909,
  0x176e49a4008a3897e8ed1e584000848a9150dada0800a99536a754f0030720ac0f21204cb5a3b2065b2d298d0af6ca092c8474e45d3a144214a06d989052b087cd1ea3b471a40d01942249192424b6a17b8bb5ea23845b41,
  0x606002a654da9c00e079090980152ea62a3d4728ed28001536a700100400e0ac0f2125aa4fa3b207696b224793c2a05f39293a022b03ce4bed5c628e348a9980296a001532a6d4e00400e0e41581e426b2341694649b5a47,
  0x754b1c1cb03001536a700381e3e51d9034a497c028080985a80054ca9b53aa780383905607a3b20769529d28584020b525fa3d4768e303324d0de90c5606002a654da9c00801c1c82b03d23bceac92ac62ca669ad0a53ca8,
  0xb1e4440054da9d0720790921e3f87b23b2d8c0c03009578130c698969ed38560bb69041472d677d85418b12d250fc47f0000320860fc2511c002a754f00705607909a3e8ec81d952d81aed2d72026238b5253a500210f303,
  0x1cacc98b12d00107084bec2bc5418bb16001536a741c21363df615062c4b4942f75ea22c96800a99536a71092464917aaf77f422ec7800a9b53a0e40f83c4451d9030d60180488e098b221301683f094b98fe5630b47c8fd,
  0xb1efb1f49502fc0020e109590084472b883c04c7f000a9b53a0e40f21201804d9547640c8884c026038b5ab8312d285d1956bc4b47c8fd6b6d7465911001536a741c212afd64006012d28260db174635af12d176d2082aba,
  0x100a416b91098e49cb80548e3e57599c1535d1a20bb2fac45cb800a9953aa78010070720ac0f2128ec81da52d8c0cc68fe84c058c4b1115835da50ba32a851c8a100520b68dab172f46a8a8f91c7465aed172fd459a40bb,
  0x81e4253325d1c60b40054da9c0040100382b03e4fd6493c2a4540be48f66a4ebb8ac030a5a34f794d8073a100015320e109622d05a5185176d15a4515a2c8540054da9d53c008020070720ac0f2128550a210ac88ec81da5,
  0x72f5904741e026138168054681300421261e6168c0fda2ef290a8c217c91524800a9b53aa7801839056079094b494e90821ac80b68dd2000b46a94234a32020c2d17770854610c517c841e53d21ce1859930f61e00000803,
  0xb640fcc68fe313099af0d7158d28caaa757c0387b2841f2949ada5f196325f724d2464917bbfa2663d80054d83842403284622afc5db481e43955d33262ca100054da9d53c008028390560786b4928ec81911b4a3f81f97e,
  0x83905607a3b2065b181a491ec3f81f9b672f6944716a83c94c0984ea42c3e90212a50020b6000a9b538030090986d80054da9d03d1d903ac63f9cb806012131cb800a99536a7001007072079092fcc0d24a3b2065b0049b6,
  0x884e747925638c7093a2750e21c40054ca9b53804b90590afe354688d31bd5f33b1ef1a80054da9c0060e10900c024db412696d30728d2b2e342d424a49afb1f69338d4002a654da9d0562046a8835722146f8de002a754f,
  0x12635c8303ae56ca2181301803a3996b0ae6663941259036cc4838696acc6c46a1d4dac6d34c1ce1c55f0f25d6991ce923248bdd7b1372661fda034000107084bec7da4cdce800a99536a754f007100128108863aa2086e,
  0x1ce4cd322fc001071a63ed1443686809162e26c422fc5f8002a700381ee40760eb0114250d90c728e780054ea9e00e0e40f83cc0eb9064b40e40758160720e1cf0081cd0ca4181b4361900054ca9b53aa780183903c84806,
  0x1a2c2e6a3499ab3626bb4300153800c1c21263581b400c8b200980c2d68e81c838312e9da50db174e79a5bae566360045a87d8fb57e0ea05adac998da69839d2ba641e4e9c0054f0030720a9097d8fb6d834a4a6bf1758f2,
  0x1c4f20570551876692e35600a38e7aba700153801003839056079095901adc80ec74e0e404009ac8878321772d0041a534873c3286ca471b2002a654da9d53e0e41521263581b400c8e9cb585732ae40760eb694d0c044d3,
  0x9682f66a4d59ad35e6c4d969336854cdb79a91e6e0e200a971d3800a9a0060e41581e4240c8422d9590db3a7694d206518768a8d1580051c6999d3800a9b53c00802007056079099525b2b21b676e5a0548a868368923b6c,
  0x806002a6c0f212e5802b9a330599e8c098184d60600055cd51ac980300001643ae0723640000200705607b92a51590db2471c437e94000a99536a754f00400e0e41581e1adc80ef1d83ada18d9b3c02004d6476f079d3cd3,
  0x6ac8481cc032476a092c055fc5061b005804b35cd3ad1c64cdb3ac65fb65cac40bb2e002a680282a66002c0948af444e8b526702e0100000400e0ac0f2136c2c396b6d896ab240c1be38d23b671845a56315980700201091,
  0x2d9591a0968b2e6d8548a81c487a8e2534b491db651d15c334c2a1207e0e68fd1e72d03002da824ae6a02c02b2e00084db08190300054ca9b53c0100382b03c84d642d85a1a09b61522a10f0e24b491db604215c33465185,
  0x7a4315cc800a9d53c01c1c82a424b601336c94e94008b2e365a53991c4b0963baa07365c0054ca9b53801003839056079092d95906fa47b343366f34ca386628ed1e732e681c80572ce640054ca9b53aa780200705607909,
  0x8a461c0054ca9b53aa78020070720ac0f9525b2b21b6026030b44a61522a05f0bd4a6969cc8d994e91ecd51b9502b90951a0726028cd1781838a293ce00a31522c0c00153207b641852d2d440ca2a38e8b3698180020abb8,
  0x400e0ac0f21297eb21b62794792c266a3a0168e234956d342ac0c17c2f522b691841540041c212d21b40a9818002a6d4ea9e00a0e41581e5b2b21b601965c5f0bd4a74a00440c732365f1b4b0843c862b4948a61c02ab0,
  0x81e424778eb74ee4085008012998320057289707157b32aee1e55a218ce500000100703d1d0e674ae510d82e728002a6d4ea9e00401c0f21347d81ba76875c8db1871d41540404ca500152ba5d1f01540054ca9b53aa7801,
  0x21201804d95680e42b918d2d7048ccdb251004c0600e1b6d2c690d85ee3c4e225638c794352745661281c28138c002a654e0030720a909692340653452026f930b9d2496a17baf64884cc3f8c7608bdc0054da9c00401415,
  0xd4041592b3001532a6c1c21248c93bec50200001c0f2129892e8ff094002a654da9d53e0e4152125b0e318d686e52b9253b646642b96b1e2eba090081b6d2da48d21b03406534c68abacdf00573abdc919c6001536a741c,
  0x182000008020070552724c48431926000a9b53a0e10931ad0c7b1c67295c8755b233204c0600e0ae5ae090db6963486c2b375c8e8042b209401540af71e27112b06ab64002a6d4e83801804b4b1d412940af71e27112b2be,
  0x19529a5f4b669aee25fca8971322604c194f2de63cc4990002a68020070560790948f5906fa345d601521000a99536a754f005056078060135911a4c549929a5acab1832f65b34d48b2fa544b81693225fca796f31e60cc4,
  0x78e2d4638a91505a002bca48e878808424be3892e4c7082c6ac82b00d4e8ac02294e67293d3853496a1148002136c0b331a6340020ac0f72ae68be4c70010718fb1a132c680054ca9b53aa7c1581e931215641832f65acab,
  0x82b03c808ca30a3047386a1d4931cd580010106c8198364e89dcbfc4e619cd728e45c164d700000303c84a669ea4067a800a9b53aa780100400e0e41581e425818557295c8e301301803ab20c14a6ee078cc8010e65e934a,
  0x7295c8e32290260300756418294c710f199037c04247b442b4658ca76ed09a99682d21a90f04230a84a7a83900a6b922d8058c660d91b0734ff1399bf3ac6b53d3862c96c09194124abf8cc0002c858cacb122c8002a7002,
  0x8195e45f245330002a6d4ea9e00801c1c82b03cb61980aae52b91c645204c0600eac8305298e21e33206f80848e2b8650cd692d59b496843c108c2a129ea0e402a5c59a6b8cc000a99536a754f00400e0e41581e424b6055,
  0x4680209e229b4832866b698195e45f245b640000080381e4253325d1f0718000010050546093c7a4f28638d648a8a40054da9d53c00802007056079092d8155ca1c6452662b20c14a63c6640084be4053300546832866b69,
  0x25ad00001092d83d87f4122d7680c5039824000621041fc00084b431ecdb0c48fe44603c270f60010720ac0f212d29b60ac151591b60002125b2d92231fcd8c66800a9b5380141581ec0c2ab94b64662b20c11d4718029a3,
  0x72a39dafab73047080054ca9b1a01286e8de794de1c28d29d13da7809e708004156c25edcaabb054e540058f672ce40016c3156801c98a00153a0e109012305a016c8246546d8ba160b200b18984d07daf41e1583600734b,
  0x4c8d21ce8bbb1f4600054e83802460b402d9048e10fe1b6348c534b2d67080054da9d53e0e40f21266003009182d00c696c8243f8ca8db1742c0c528888604c0600e2d71ccccb4b6731c86c2f71e23fd2b2be68a040e12b5,
  0x21363c7f3ec7dad01a5891116d7c6b0c75f0bb0423950000060e1091f039c7e0fd7d8fb5b0d70094d2c998d649ad000054ca9d53c00c1c212d0c7b51831a5b0ca8db1742c28bac8312d78560d86963f5af8cb68b4568b261,
  0xa9d0720a90900c024609c22d96ca0951831a36c5d0b01fc628b5b4b1a4361a035f1ac31d225a87d8fb448aec13a211902f71323fd8c9c2001532a70018384247c0e71f83f5a0361ae0129a59241acfe9fea4d266d000041c,
  0x2ec87852123248494a02fb662ccc48b33001071f6bef2b22905133f148002a741c82b03c8498d6d8d28b64123845ac0441983c62ad05a415367887016070a8d0f25683f5f0bb0f76aa3dc0000381e318638c249031c0054d,
  0x21239c718613d107c7f361ae0c5a0f0b3b1ecc9e125b00af080054e2123d8c696cb65048e10f7010344c48d2446f480716b66718209000a99536a700183905607909695691a4c1921c4285f0bb794add330c7024015222c5,
  0xa8e04408800a99536a754f0030720ac0f212d0ce116ca303d8c6a531b62e858195a36b207351a8d0058c4c268d34660fb5ea2f078560d888603a39b4b8e51bd0a3c24ccd7c65b45a2b4593234973a2eec7d190015360e415,
  0x67ecf44f09e00107084d8f7dafb04888b5f022c0041c83c5b20fda002c3d80054ca9d53c01c1c81e425a183f1ec708b65191742c0ca8085903650f0163130981c44004b07daf55683c3622180e474d8e210614370a4712c6,
  0x72a002a754f003072079097285b20901132a708c68db1742c0850fe21c411d28f64cc022598122d6878713491a03284f1891a4b151f17658a002a6d4e83905484805502021a4b5f18e22c5da44b50fb5f609c122bed76131,
  0x83905607c1e3845b0ccd9eb41590bbb9143c021c9242722002a6d4e0030708498d3845b2d94120226556298a1b62e85816b332d2dd70d21b0021cab404cc95c02a811e2bdccc800a9f05473b409bc94c78b4000163dcaafc,
  0x2d8841b65647c6e445f10c09c999e539200a021228c7728002a754f00305607909728b14e116c6d80feb2391026038b404e570e481c00843c849080fd572f28b4a100015340100382b03dc904cac891c028df8a4e480054e,
  0x82b03c84c1e1ec6291d90a1fc410e15b233367ad02660115901c03900a87a571c02ee38a0618a001536a754f003054848116d8708b65b2728e4427521725480041872788a533005a42002a6d4e00200a0ac0f212e51629c2,
  0xb64665a5197384db2b23ca3145a407168428ae421169001532a6d4e0070720ac0f212d28e136c1ee5b2d918a78e42880d642d0014d1a340108789e3d24beee0714c716a30d8d36124865dfd3fdb0a4cccb800a9b53800c1c
]

private def stream_6 : List Nat := [
  0x1762ddaf214001536a700182b03c84c12a42708b6169ac93205f008428e651493c00a99914800a9a004014152124288726679001463a45428002a6d4f003054848fe3460153304a1f894e644c800153c00c1c82b03c8496c,
  0x72204c0704e570e48bb80843c848669858a48d00285500153a0ac0f2d2154089c2ac88512600819a38a14c0c32e002a7c1581e334e15b23328a4b603f825591b18df43c84acd0cd0010720f0382d96795321e04b04800109,
  0x32e628e15b233233407521ac8022d240c6903885496848e878c28424240e4b3ab52034840054d0030560790916e32ab235b46840402a66a420020ac0f499322b221419a002a6d4ea9f05607909a421540896c07e65ce1564,
  0x1c2f45f008347691a48a92d091d0f1854253d41c80556a914808c76d36c80054d00200e0ac0f2122dc655646c28d0710054cc974809a30015360ac0f2123fa645643466e002d78370002a754f00400e0e41581e424b496c,
  0x2183f69096c83ce4072bebb3d59c3acf547c2d8678ce6c01d4000018384246496cb64d682735e14e5ceb78162dcae1aa03e186a99a639d030621104f5001536a754f00400e0e41581e424e15b23328a4b6055315484dc564,
  0x61c0020e1091583606b8c97dafb1a2891200c5d8a89d136bd18b8008384241f96c54a0f81c1935705cdaf0ac1b0d2ccf80081e424cc96c7d6060b999f6bc35ccc800838424b604eade0595c2b707c0615301800153e0e40f,
  0x266cf80054ca9c425af0ac1aee74923fa7fa4cd8b80000707207909a425b1ad19f2183f43abeb1cb59d8bb5e16c29cb9becade058b72b86a80f85a2a661cd15231005024d1512f9310231f830e0010727a8c32d8d3187188,
  0x16359c539736915bc800162dc7a1a2ab55700c01f190440875aa39d186c3800001838425af0ac1aed41a60b14949358b8b10000060e1092d96c9ad19920d5e074a6462e29cb9a81ade058b72b856ea88c83f52be55d9e33e,
  0x68aad4f42b80600f8c82206a8e74618b1001532a754f0070720790997a5b05e0df6cb2f85db6098029cb98b997efb1f856f48c4d04216e5e8bfc5188400103c74beb7d600000c1c81e424b65b267cd698719f2183f5f58e5,
  0x2620580054d00200801c1581e4252e16c38433002bc649e37ccad0843d04abe027742cf80054da9c018049c22d8fadad0b116070800001838425b635a7d65b02730e67c67c7e90c1cb59c4235c16229cb9b48ade4000b16e,
  0x24a505953b600107084c1e2d96790f176544a8c1c01600153aa7801839056079092d8708044196162c86d8ba43cd586523e19cd51b58c7792f100b3a60260f8112a374c00001a1774c5fdd3000a9b07084c2fb5049e02b1b,
  0x180ac5a5a3a0206502150a76c00001c15832c2cb60b21b6879ac9947541511d32a001532a700182a424758ef2d96c8e10ed6b541c7700867c431d340c176d040b36b026030602ae5620bcbf812020ed9d250a07338140b9d,
  0x1d2391f5805acceea0fa4083c36d4496b69836944800a9e0060aa3c48030920000a9b53c01c1581e5b0e13b609c2c0bab0e478308028c648cc380054e83842581bb6b6470876b5a1e03b8045076550305db4102cdac0980c,
  0x1989187e8ad031620b9a4600041471016818a240054d0070714496cb6470858bb61d2390743eb1be01525d666cd07e0f24b001534019092d96c9db30e1602c402d786b837c420bbace94058800a9b072079092d96c8e130e,
  0x3328787e8e5acf31c539731735bd5c2482dc0f8c835454c30cbdb4c98e002a680383903c84b5e00ac5c6fb651583606bbd1690fb1f6a482f640048cc77d331c0054e00200e0ac0f76c2c4b61c209c2c00424f33f065448df,
  0x76d31c0403f1d2390743eb4bc016b33ba83f0780980e2d769db1ab843c8481c19561693c6f8c71966092843d664fa5f60912bcc7d85800a9b53801c1c82b03c8496cb64709230b176c0140404e1610660f19f5136786fc12,
  0x82a42578808012bd5e4c190fa3298d92b60ac084ab02001534999277ee1f400001006425e23c618c2aed38c6001532a6d4e2464917aaf60fabd40041c212fb5f63e912369c0054da9d53c00802007072079092d96c8e124b,
  0x103cbb43c020c080054da9d53c01003839056079096076c985b5a1e03b87680801297a83c19654404590db1743ad788ca1a08f8672f518c015810c748969c55cc724ec6c9593160b31c003f77ecfcc4a4c700153800c1c,
  0xac6d68780ee1da428040094bd41d5850a1a0f250f0370624cd83329610500ac159118a4cf99f43ecff1b69d8610002a680282a0156d0f01d69592e1f63ee728e6bdd3ec002a6a9822ca454987852600000909740e84090d0,
  0x6da760fa000a9d53c0080200705607909280202b19426b43c0770ed214e819f808012978ad09b43c0c5499f33e87d9fe36d3b0cfc0054ca9c0047710a1a0f2540b9d248c21823050fec200054ca9d53c0080200705607924,
  0x84ac2850370620e46830800a31d225a7b504949214215ac1d82a4813a2319fb3d136c30fa01205c8a8e51ab39aa39439a067e002a780181edb6c09d84548a80054ea9e00801c1581ea4dad0f01dc7ccfa008012978fb3fc,
  0x1fc4388233f1d63b8045078183005fcbd178f19244be00aa065f8c3982912613f3b50fd84a31c10e4c57b3f6001532a6d4e00400e0e41581e8ec7f10e2096ca6f0eb214d24040094ad41c772891782ed2f0130180398121e,
  0x100252b2b01a09790f243b207d0189250245001733d454564e51ab39ac31472873416400054ca9b538008051fc410853eb010025583a443d64099831652560acc963e92564a1f4001532a6d4ea9e00e0e41581e424b65b2,
  0x70720ac0f2123ac77b901d84291db487ed6ca838080132f45dcc01dc05a5f4bf026030072486043005a21eb4e90c211232844955850a0736418a15967aca04033d001532a754f00400e0ac0f92e37c7f10e208428770e9,
  0x838ba5a634b19e33c0000181e426d216cb643f930d78278c758e800a9cc2e6396cb64d68780ee1da02004d078180580980c2d6c090f04232b428ca33d100cf40054e007070b65b2696d68770c0010f3840000a99536a754f,
  0x4ca6f99e3730a864dc22e973b094921737fafe89985400000e0e40f2120801c9944bef3a0f16cb64cf4cf900202e35510ab56f0c94096e7f0560b0b296784cd9e00021229c55b5d1560020e16c19e64db9aa354c0d89e000,
  0x49a929ce9247fafe899bfd001070848392d9079c687454c3c41b2a20e8002a741c82b03c84b0b2d96c99ea2db480246231d0a84409e3485d264db9aa354c0d82a000a99536a70020070720790900ac2cb633d83c3fad225f,
  0x72650b65b20a8c2d9ec1e7fa02088106af03f95138d8645b879b590e8321f7281248fe1919586501f84a2f80e80020e10914e2ac80a9f6b66043a000a9953800c1c2125b185b3d0a80207f0746e664d748cf696d305c8d6,
  0x14c2b1748ab5ea64c80b735460801c994864a7ca1bf47f0561fa000a9953a0e1092d96c82a074616cf5fe80820d5e07f37307064d512e9696a81408b937ce74923237f44cc3a00083842550345302a800054ca9d07084820,
  0x3d6794de1a551ea193b27491274242044910dee42c8790c6f000001838425a60fe69635867a4a49ad2140b9d1e24fd96a4d00153a0ac0f01002516bfd00153a0e10983ccf5fe96cb641518587422041804368094311a40a7,
  0x7d6958028061e2eeab324083e32a0f3482d66f00054ca9b53aa780100400e0e41581e424b65b2616fd19ebfd0260300716b1fcaa81c04236e64d26b4b22041abc0b94caac9a40056a00480802f56e405adab5302ab679d80,
  0x77c63861bb919e002a654da9d070848742d96c985b3d1fc4f08857814c01540bc10706dcc9aa2540d2cdf0b973a49191bfa2666f80016c782dcde080014c5b1748a9326d61b999414c002a6c1c81e426d930b3783a4720e8,
  0xa9a42491943286002a73f87e24b1f88008384259e9be1623f8b65b2378d22062e922064d52aa65460d81b000a9d03c3a0cf61602004da402c1d00054d83905607bf437cc2d9e96cb642f08210020c33cc9aa554c0e695005,
  0xb65690801061e2d71a303836e64e0da9f558ba415027698d2d590d62f62e5afa9e1f8d180054e8384240430b2d8cf47f0366e6a9878820072651552b52dc50dacbf87e235c9616514ec8d90b3068c234480c35f6d180054c,
  0xa9d07084b499bd2f4884be5652fc0934556e4043a000a9c4287f1049bcbc404009220c090f10a00153a0e40f213079fa07468c5b2d933d61767804009b48879a440c5d2440c9d7c68c0020e40f2122c47f0367e833d9e96c,
  0x1d0fad2b25e00a01878bbaacd07e0f00e2d6d226f57032744a7eabb1f90f4b3a630786080421b326002a754f8390560796cb646f1a333d61604c0600e2d6aa81c042326429a59b7172d42614c10e96908300849a1d00054c,
  0x4784b2783f785efd52215f11a3558508d001532a6d4e21248c941455e8cc49612c001071a62a63106200054ea9f0560796cb64d6876808012d580b23e1950659e800a9b5380080200707207909616cf4b65b23781d0748e4,
  0x838424b65b2378626b28af1a23499eae9160ff5a80fe2e6ae2b783f07c6404690020ca7cf40180608807ea1d00a50c72c2f286002a6d4f0030720ac0f212d59513fd6a03f8c42b82215e086022060d5c02ab94c88485a07d,
  0x107084bed7d22444831b5dc56048800a9d53e078080128f9208ca482002a654da9d53e0ac0f2d96c83a1439a62bc688d294ccf653ae96a0f8e601066ad2f66c4a897d35e554bf9ab2b66a4af96002004816960002a6801,
  0x1c5ad2b25e6ac020048eb4833618150994c2ee6ba1e21929e6a84232a342544d456142921caa6a80c655a4812248ed414224b641fbafb120251941583e6a4c17012454728d59a951d4240054d3e67b16dad83f04596e1f3,
  0x7d741c02806acd07e0f01301c5ad5c34b7c63f882508010410001092d96c83a4b0a13594689890260300716b570aa87f0427fa42885000a99536a754f00400e0ac0f2d96c83a4b01e03b876b5a9a7594688d23122bc0980c,
  0x819260540fc2212660957cb152681535e53e4043a000a9c00801c1581f424b65b2ac8304780ee1dad69e6c0c0102a46f8160260318121e084ac2851861003ac8657ba12002a6d4e838424b65b2326428688d23123a4720e8,
  0xac8306cf0c002c879b417a2215f1b4000a99536a754f00400e0ac0f2125b2d9193a121d2b2008ad893002cbd1795e25f3611bf30123cbf0e8002a654da9d53e0e41581e4243a41e2d96ca84d6418367a4d81643cd25ab2f1,
  0x2425781aa3043f1e2368001532a6d4ea9e0040100382b03c8496cb6464c3a368a13590608081815b12624700b2f6708ca186986bc262a252fa710fc15b2fe71cfd98139675ce79d53a689000839056079092d96c8c9c1e,
  0x570ea14f2c4ace3807e38844ad646b3c90fac6202c0412eea00054f005054e99da3d48b9462250b28940054ca9b53aa780282b03c848056c35924c0a8153314e02457a2f324d80818f59e4d4990fac620289512ec4188000,
  0x58e85d4f2c46d159c700fc00ae75c4260792894568d66b2e200054ca9b53aa780100400e0e41581e4264c19383c5b2d9512a1359060d9e20041ad249b1be2a10f4126820fd23b5e53f269b449900ac413017b54d6b01f02a,
  0x2f6915c4000a9953aa78020070560796cb644128950971041ab20081be93123cbd1792f9b0cbf9803580054d00200801c1c82b03c8499383cea0b65b2a25426b20c1b3c400835a443cd160934c07ea7cbdaa6b580f8152b8,
  0x49851d2380597b3845e0c39ec9425f4e215b2fe71cc09cad7ad44e71fc3c674cea9d68adf83ec13a23192ceb001534010038390560790983d2c1c416cb6544acf5641823005f90020d6910f41248edacbd29f6d030d53005,
  0x18038042aaad80e021005474e6d0cd785dabb40041581e425c410a2d96ca8481301803ab20c15540e02121e47562c6e91087ce200054ca9b53aa78020070720ac0f2132c1c416cb6544a848d6ac83040410020c3005fd6c,
  0x3815e002816001532a6d4e00400e0e41581ed59a4d6493927854c9d48f2700054e839056079932d96ca84ceb5db5902700c01c41878da4554cb40417a2d0931a60bca12002a6d4e007056079092d96c882512a12e22b20c1,
  0x94d26c6fb4c6c329d23c989522a25049a9512864ca4c9492880424582569002b966aed91780fc064609e4a2485f59c94b1f8124d617800a99536a754f82b03c8496cb6441176d6418327c5eca693929c0b4a80112a5ad3e3,
  0x2d96c8822ed02d59060c9f17a04c0600e94d27253ca89532a9f1cab2208d002d78010c090f042a14aa95803930c3404010ca14002a654da9d53c008020070720ac0f21307a584eb2d96c80b59eac8306528be17a3b480106,
  0x1f8fa0c0800a9a0040100382b03cb65b220813ab20c11d2390743ebb6c8786fd0779aef002842b1366927ac33050f6cd0008390560790a2d96ca84c2fa155905f0bd1da4182734c1e25a19684e001532a6d4ea9f05607909,
  0xb3493004193001536a700100400e0ac0f213428b65b2208604748e87d7590040df79a01530a591f86040054d00400e0e41581e426cd50a3265b2d90e91c83a1f5d6418237e83bcd778016b341f83c5a2c58106913fa1b181,
  0x1823a4720e87d72945f0bd7c72986fd0779aef002b6195329eb34a095107e50a4c94907a5100801c5a1dba1eb123f0213c8572609db800a9b53a0e41581e64e84db2303590608e91c83a1f58ed4ac01478d6683f079b1b66,
  0x76f61c03009206e4110a6720ea9ecb45400153e2a5548a314400415b0f1562a45400103eb1c558aa002a65638811000041cb0f07a0f00076f58eb180076f61ec3800a99536a754f00200801c1c82b03cb65b2208138c9d64,
  0x207150c6b6cb4b552c525c00af186d17f434ea5d0c6b1de0b15925c0010723697f158d10bf80000703c7c8eb4bf550000020070720ac0f212edec3d63164972c50ef124369dc97f434ea967d965449700054da9d0720ac0f,
  0x153801c1c212edec3acf442a894e0080591b5d52cf00000801c0f76f58d0e21a0508700054da9d07207bb7b0e01804c547208862826754eac80054f83903c848ac1b08f9a40c9192002a68020070560790976f61eb1a3b,
  0x81e425dbd87ac71511d903b4adb2aa40c6829685e0bb16e328bb5a86d6a894e0892f23bdd4d5400000801c1c82b03ddbd871928ec8198d6d82e9a7ab24b9696aa35774686a3699253ae8c00001004edcd52cf1de431d1ba3,
  0x7d2fa40054da9d53e0ac0f76f61e205a521e01804a1c44311533c4420f10aab267001532a6d4ea9e00e0ac0fa87152a00ed1d96952c25fa8350a2a00083903c84a3b206e8cc6b6caa82e90a34f6902b10a00000400e0e415,
  0xac6871b62bf4420252d5677d2920bcac7878ef635a4800161eb1831840afd58c6b57e002a6d4f00400e0790976f61db638731a36c5d3111e563c560d847cfa50d21c10a015e30da2ff63c0041c21361cc2bec20ea74a817c,
  0xe0e40f2128ec81a67429151b63114902e8560f94bed147e8cb6ba3e40054d00400e0e40f212edec3d636d8c46c78ac1b05e12400500cf19344291b45e6b3bf0434b1d58bec2bd1ad6024800153801c1581e425dbd87,
  0xa0192ea662024040054d82aedec3b6c31a8506da48564d585dacfa287187590775c016cb0bb0002ec648bb00000801c0f76e32d0d3a959e3bd67800838426c3b6c6d71b4c929d196001dbd87ac63a9590e2af96290b248,
  0x428920780ee6b4ea4048275475f167a1c00af18bcc1919236c5d0b25ead592098654a3ac860c630c002c3d63428ac9240bb2028716782406841d24000a99536a741cb0f07a28aa389b1396244f864b3c0054d00200e07909,
  0x6d8962b2d411d55092f8ea001532a6d4ea9f055dbd87ac62c06d8ba165595ac8bb56550c6c54085294d2d5415c96a2a102563441eb2800a9a00801c0f76f58d0d21c05001ad60e21e0002a6d4e00400e0e415212edec3d63,
  0xa2841c1255654710a224454383c0809d900105607d633b24050e45059ef80bd1d9000edec3d631e1140712cfb14858ec800a9b53a0e3b7b0e01804a213b23fa282a78a0002a654da9d53c01c0fa863e4c35401da3b2d22b2,
  0x5055dbd6383d1440300989a40d10c4e8ac08e27c574311610b4598651400054d00400e0ac0f212edeb1a1a438014033c645a5e5a500076f61eb1d7cb1485880800a9d53e0e415212edec3d638803e4c30b06d8d29749d9,
  0x5445da061d9001532a6d4ea9f072c3d6383d14551c4d8ad13a2bc4f8b10ca2cd7c0010720ac0f21361eb18f01f84422857c45a0913baa24ee0020e41581eedec3d63202441a545059e8b50b40c5385d880800a99536a754f,
  0x7e15d89989d6e4c7ab3800a9b539dbd6300c026072210468500054d0030720ac0f76f58c751d91f22c2d236c8a04188022d5c8330bda4f00aef9dc8c35d2d30c300083905607909b0f58d0a1863b24053bb4aaf91401222d,
  0x30c766b38b01f9691b645020c8b6070230505ed10bd19765e9d23a400000a0e41581e425dbd63438764751861f23f2d20b0a28db2281062008b6072601be08c140252f6d9510bbe976da15bb1714ed306b8c348959d97bec,
  0x81e425dbd633b23e4753a4b482c1a536c8a04188022d4ba37da08056d70386b97b698e900054d82b03c84bb7ac699c781d97483a8c35a400a018585141f8db116c292004c0dd3ba04ada1d200000305607bb7ac6871338ea,
  0xa9d53c010038390560790976f61eb1a3b20699dd236c31a02110b4a046088028061bcf192ea624a636aa02eba82a7aa117fa868695f8de00153aa7c1581eedec3c404388ec81a2188a0c6222c8885559a5000a9a00e0e415,
  0xac63c110a1388a0c411c50221112072e48840147e5a14c2479e24652004780054d00400e0790976f58d10c410468690e0f0b58014032c15d7148e3213426002a6d4ea9f055dbd8788111510c4406310883c41882002a654d,
  0xaf1825000a99536a754f005055dbd6383d1446f3a4010886bc11e4271581182289ad6a2bc4e8b113e2cc325528582521800b0c80054d00400e0790976f58d0d21c4260a2d6005af15e00054da9d53c00c1581e425dbd87,
  0x8ce095c4c6b0590f157baa2f10a6173aa001532a754f0030720ac0f212edeb1a1c47640d33b4a1bd131b6009ac88d1a08ca30ad216445404b659dec4b622eba24829aa260c30ba5690002a680200703c84bb7ac68690e179,
  0x81eedec3d631e047ab20c10103886fa476d8b915351404841dd480083903c84d87ac608c12907544616d236c6d8002a6d4f00400e0ac0f212edec3d638808ec81a671bcd21b6564182014251c678d1146d179171111d4ba1,
  0x4a5ed51245b48400610c3976d31882f049e615a4000a9b53801c1581e426b1d64182ea50b213094014043c61be5e614ba1af80910b000a9c00a0ac0f76e87109d641820211a36c81c86214a16af88580054e00400e0e415,
  0x5c8095b451430a331279d900153800c1c81eedec3d631e0025722a6b59450124bb444b9000563046089622ba4ee000eca677523b880a773b2000008028390560790976f61eb1a1c864d208f564182ea51a0e21dd03811828,
  0x864766b20c142c12abe0ed20d690802771bed05a2a5d6d6014c1c0e818d140040f21358c1402587d0300041c21361eb1c0c0945dabe2a20495f00054da9c0060790976f58d338f023c765a443242c02614da4200014773ba,
  0x76f61eb1a1a43841ac5382036014034484c511e224225445dcbea416a70880054e82aedeb1c1e04608a212bab4308a10d138325d8bcb55844002a741581eedeb1b45864022b22214985d883000a9a00e0e41581e425dbbaa,
  0x8390560790976f61eb1ba41a48ec81a67434870578270500140325d4a4998c910c704a7a1101b8db1515d178045064eba8a6ee6f4dabfc45e1708600083961dd218d124e64c929db36eb8c9000a9b53c0100383905607909,
  0x62002a654da9c00801c1581eedec3d634348708623b20699dd502800a01ab225294c5e45f17794e91de690795607da6ca815d0a62a2ba2f0d81b24b415c0020e109b0f58da2aa26aa088572b87323bc57000a9a00401003,
  0x748348c6c838823f51f0098530645d18569e41cc1825904ef55d4809020940054ea9e0060e41581e425dbd87ac710418906012a88bbbbd0585f60ca3e4820a4c2b5374aa9c7e8fd00153aa7c15b0f1022283188841e21556,
  0x69ea74c1c6b5630b51f000838426c3d63544a70831772fa905a997d00153a0ac0f212edec3d634388ec81a67754d286918d0620247ec298a80945f17720f4500abb9968d3cbc43e85a0940054ca9b53aa7c1581eedec3d63,
  0xa0ac0fb0f58eb223417c9165a17c6c0a34c1b6000153607d87ac6e906910c15e8ec81a6704b1041880500c948bec298a88f8bb90774205442c2d8da5e012800a9d53e0e41581f61eb1ba41a463620a3e0130645d185,
  0x82b03c84bb747640d33831010d2a2080500c8692ea524c494e8e0f2a3a22a8f51f1e4002a68020070720ac0f212edec3d6304a4191d9034ce2bab20c10622f8bbaa220f0a62a51402ad8002ba110b0b4bc97848ed90be031,
  0x8a11400041581f0c8688d215e3c9ac9051d885116ae97c68500054d00400e0e41581eedec3d634348705710604e0a2d6006af127e14aa36ad5905e9769382b800563864344690af1e4d58bb2416ac002a654da9d53c01003,
  0xad517251405088a5dc31001536a741c82b03ddbd8783c41e4fb4c30b4500ac9e732ee20fc9d1d92d2b035030a0020e109b0f58e190d11a42bd0a0f215d141acacf0660901a2a220ed596235a1fcae162000a9c02457441,
  0x151275abd6048e0020e41581e426c3d63ac8418790bd2ef27e4e2a22ed2700054ca9b53aa780100400e0ac0f76f58d338f03b31416249f1c5592530be17a5dc6fbe315129d23ca993d2a24ea4c939582d21851dad4218cb4,
  0xa9d05607bb7ac691c7f008ac893110976498002a654da9d53ddbd638a30c8688d215e3c962359010886bc0fe7211581144d8af13a2c44f8b2aa47f000a9b5380100382b03c18c508624196249fac9272d24291bef8d23c9e,
  0x280500041eb580540a800a996b226c4d0015340100381eedeb1a4c2068690e028b5801403452b580020abb7b0f58e0f1034ce8700ac6b20eef481800a9a9300280620699c16a6700153a28c1e89f13c0041e49907e0f000,
  0x83d6b00ad4e8d641c16bbd00b1ac0054d003072c3d63499078818150295387e3eb00a8880b82454c3f00000183961eb1c1eb580540a54e8d6e954e8fc1f8002a7221013538003b789a88510800a9b13e26c4e89a0020f5ac,
  0x2358e21f80040054e8d63887100000400e07a4c8d63907425e8d6002a6c1576f61eb1a4c
]

private def proofStream : List Nat :=
  List.flatten [stream_0, stream_1, stream_2, stream_3, stream_4, stream_5, stream_6]

end OMA.RamseyH1Refutation

open OMA.RamseyH1Refutation in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro a hF hU
  exact checkRefutation_sound
    (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 63)
    (steps := 2140) (fuel := 93)
    (baseMask := 0x1b780001ffffef00001b7800df8778001ab781bfbed3efffff1e0000000000057bffb2ff79d78000780006fbc00006f0000f3c01e00000000001bc007800065c000000000001e0000337b97fbc077ff78fbc03c0007de00352f07f8000000000000003b800001fff000001e0000000000780037fbc744183f7fff8022100048296400000000000000000000000082088010306cff7fffffffffefffdfff7effbefbf9c0bfbfffffefae41bffffffffaae687fbfffbfe08002003400200014001a10080020204080200c0000000000000000000000000011012000060c81a40cbdd8bfbfffffe2000016e02e08197f02fef7bff6fffffffffffffff7ffffeff800223002256332023b80804de0400010032003f3fffffff79f0f45c5ae0fe626600000000428870fecfef7effff77768c3ffe3f5f71f600000800001875fd50ffb210566a002bbfffffffffffffafffffffffffffbfeb7fbbe1bbef0000000000100000600482043fff7fffffffeabfffffffffffffe3f7)
    (chunks := proofStream) hF hU (by decide +kernel)
