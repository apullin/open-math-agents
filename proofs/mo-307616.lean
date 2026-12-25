import OMAStatements.S_mo_307616

-- Problem: mo-307616
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_307616 Function
namespace LeeCube
noncomputable section
open Classical

variable {K E X : Type} [Field K] [DecidableEq X]
  {D : X → Fin 4 → E} {l : (X → Bool) → X → (E → Bool) → K}

def Opp (D : X → Fin 4 → E) (c : E → Bool) (x : X) : Prop :=
  c (D x 0) ≠ c (D x 2) ∧ c (D x 1) ≠ c (D x 3)

def Loose (D : X → Fin 4 → E) (c : E → Bool) : Prop :=
  ∃ x, ¬ Opp D c x

theorem changeBit {v : X → Bool} {c : E → Bool} (h : Compat D v c)
    (x : X) (b : Bool) (hx : ¬ Opp D c x) : Compat D (update v x b) c := by
  intro y
  by_cases e : y = x
  · subst y
    specialize h x
    rw [update_self]
    unfold Opp at hx
    split at h <;> split <;> grind
  · rw [update_of_ne e]
    exact h y

theorem loose_pair {v : X → Bool} {c : E → Bool} (h : Compat D v c)
    {x : X} (hx : v x = true) (h' : Compat D (update v x false) c) : ¬ Opp D c x := by
  specialize h x
  specialize h' x
  simp [hx] at h h'
  unfold Opp
  grind

def val (f : Gen D → K) (v : X → Bool) (c : E → Bool) : K :=
  if h : Compat D v c then f ⟨(v,c), h⟩ else 0

omit [DecidableEq X] in
theorem val_eq (f : Gen D → K) {v : X → Bool} {c : E → Bool} (h : Compat D v c) :
    val f v c = f ⟨(v,c), h⟩ := dif_pos h

variable [Fintype X]

theorem formula (f : Gen D → K) {v : X → Bool} {c : E → Bool} (h : Compat D v c) :
    diff D l f ⟨(v,c), h⟩ =
      ∑ x, if v x = true ∧ ¬ Opp D c x then
        l (update v x false) x c * val f (update v x false) c else 0 := by
  simp only [diff, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro x _
  split
  next ha => rw [if_pos ⟨ha.1, loose_pair h ha.1 ha.2⟩, val_eq f ha.2]
  next ha =>
    rw [if_neg (fun hb => ha ⟨hb.1, changeBit h x false hb.2⟩)]

-- On an upper face, if f vanishes there, just one term survives.
theorem face (f : Gen D → K) {v : X → Bool} {c : E → Bool} (h : Compat D v c)
    (x : X) (hx : ¬ Opp D c x) (hv : v x = true)
    (hf : ∀ w : X → Bool, w x = true → val f w c = 0) :
    diff D l f ⟨(v,c), h⟩ = l (update v x false) x c * val f (update v x false) c := by
  rw [formula f h, Finset.sum_eq_single x]
  · exact if_pos ⟨hv,hx⟩
  · intro y _ hy
    rw [hf _ (by rw [update_of_ne (Ne.symm hy), hv])]
    simp
  · simp

omit [Fintype X] in
theorem restore {v : X → Bool} {x : X} {b : Bool} (h : v x = b) (a : Bool) :
    update (update v x a) x b = v := by
  rw [update_idem, ← h, update_eq_self]

def fill (l : (X → Bool) → X → (E → Bool) → K) (z : Gen D → K) (p : Gen D) : K :=
  if h : Loose D p.1.2 then
    let x := h.choose
    if p.1.1 x then 0 else
      val z (update p.1.1 x true) p.1.2 / l p.1.1 x p.1.2
  else 0

theorem upper (hl : Good D l) (z : Gen D → K) {c : E → Bool} (hc : Loose D c)
    (v : X → Bool) (hv : v hc.choose = true) :
    val (z - diff D l (fill l z)) v c = 0 := by
  by_cases h : Compat D v c
  · have hh := changeBit h hc.choose false hc.choose_spec
    have hn := hl.1 _ hc.choose c (update_self _ _ _) hh (by rwa [restore hv])
    rw [val_eq _ h, Pi.sub_apply, face _ h hc.choose hc.choose_spec hv, val_eq _ hh]
    · simp only [fill, dif_pos hc, update_self, Bool.false_eq_true, if_false,
        restore hv, val_eq z h, mul_div_cancel₀ _ hn, sub_self]
    · intro w hw
      unfold val
      split
      · simp only [fill, dif_pos hc, hw, if_true]
      · rfl
  · exact dif_neg h

theorem frozen_zero (f : Gen D → K) (p : Frozen D) : diff D l f p.1 = 0 := by
  obtain ⟨⟨⟨v,c⟩,h⟩,hp⟩ := p
  rw [formula f h]
  exact Finset.sum_eq_zero fun x _ => if_neg fun a => a.2 (hp x)

theorem boundary (hl : Good D l) (z : Gen D → K) (hz : diff D l z = 0)
    (hf : ∀ p : Frozen D, z p.1 = 0) : diff D l (fill l z) = z := by
  let r := z - diff D l (fill l z)
  have hr : diff D l r = 0 := by
    have hsq : diff D l (diff D l (fill l z)) = 0 := DFunLike.congr_fun hl.2 (fill l z)
    unfold r
    rw [map_sub, hz, hsq, sub_zero]
  suffices r = 0 from (sub_eq_zero.mp this).symm
  funext ⟨⟨v,c⟩,h⟩
  by_cases hc : Loose D c
  · cases hv : v hc.choose with
    | true => exact (val_eq r h).symm.trans (upper hl z hc v hv)
    | false =>
      have ht := changeBit h hc.choose true hc.choose_spec
      have hn := hl.1 v hc.choose c hv h ht
      have he := face (l := l) r ht hc.choose hc.choose_spec (update_self _ _ _) (upper hl z hc)
      rw [hr, Pi.zero_apply, restore hv, val_eq _ h] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hn
  · let p : Frozen D := ⟨⟨(v,c),h⟩,fun x => Classical.byContradiction fun hx => hc ⟨x,hx⟩⟩
    change z p.1 - diff D l (fill l z) p.1 = 0
    rw [hf p, frozen_zero, sub_zero]

def restrict (D : X → Fin 4 → E) (l : (X → Bool) → X → (E → Bool) → K) :
    LinearMap.ker (diff D l) →ₗ[K] (Frozen D → K) where
  toFun z p := z.val p.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto : Surjective (restrict D l) := by
  intro f
  let z : Gen D → K := fun p =>
    if h : ∀ x, Opp D p.1.2 x then f ⟨p,h⟩ else 0
  have hz : diff D l z = 0 := by
    funext ⟨⟨v,c⟩,h⟩
    rw [formula z h]
    apply Finset.sum_eq_zero
    intro x _
    split
    next a =>
      rw [val_eq z (changeBit h x false a.2)]
      simp only [z, dif_neg (show ¬ ∀ y, Opp D c y from fun hh => a.2 (hh x)), mul_zero]
    next => rfl
  refine ⟨⟨z,hz⟩, ?_⟩
  funext p
  change z p.val = f p
  exact dif_pos p.property

theorem homology (hl : Good D l) :
    ∃ e : (LinearMap.ker (diff D l) ⧸
          (LinearMap.range (diff D l)).comap (LinearMap.ker (diff D l)).subtype)
        ≃ₗ[K] (Frozen D → K),
      ∀ (z : LinearMap.ker (diff D l)) (p : Frozen D),
        e (Submodule.Quotient.mk z) p = (z : Gen D → K) p.1 := by
  have hk : (LinearMap.range (diff D l)).comap (LinearMap.ker (diff D l)).subtype =
      LinearMap.ker (restrict D l) := by
    ext z
    rw [Submodule.mem_comap, LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨f,hf⟩
      change diff D l f = z.val at hf
      funext p
      change z.val p.val = 0
      rw [← hf, frozen_zero]
    · intro h
      exact ⟨_, boundary hl z.val z.property (fun p => congrFun h p)⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    ((restrict D l).quotKerEquivOfSurjective onto), fun _ _ => rfl⟩

-- Cube orientation: one minus sign per earlier true coordinate.
def sgn (K : Type) [Field K] (n : X → ℕ) (v : X → Bool) (x : X) : K :=
  ∏ i : X, if n i < n x ∧ v i = true then (-1 : K) else 1

omit [DecidableEq X] in
theorem sgn_ne (n : X → ℕ) (v : X → Bool) (x : X) : sgn K n v x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split <;> simp

theorem sgn_down (n : X → ℕ) (v : X → Bool) (x y : X) :
    sgn K n (update v x false) y *
      (if n x < n y ∧ v x = true then -1 else 1) = sgn K n v y := by
  unfold sgn
  let F : (X → Bool) → X → K := fun w i =>
    if n i < n y ∧ w i = true then -1 else 1
  rw [← Finset.prod_erase_mul Finset.univ (F (update v x false)) (Finset.mem_univ x),
      ← Finset.prod_erase_mul Finset.univ (F v) (Finset.mem_univ x)]
  have he : ∏ i ∈ Finset.univ.erase x, F (update v x false) i =
      ∏ i ∈ Finset.univ.erase x, F v i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [F, update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he]
  simp [F]

def weights (E K : Type) [Field K] (n : X → ℕ) (v : X → Bool) (x : X) (_ : E → Bool) :=
  sgn K n v x

theorem signed_formula (n : X → ℕ) (f : Gen D → K) {v : X → Bool} {c : E → Bool}
    (h : Compat D v c) :
    diff D (weights E K n) f ⟨(v,c),h⟩ =
      ∑ x, if v x = true ∧ ¬ Opp D c x then
        sgn K n v x * val f (update v x false) c else 0 := by
  rw [formula _ h]
  apply Finset.sum_congr rfl
  intro x _
  have hs : sgn K n (update v x false) x = sgn K n v x := by
    simpa using (sgn_down (K := K) n v x x)
  simp only [weights, hs]

def path (n : X → ℕ) (f : Gen D → K) (v : X → Bool) (c : E → Bool) (x y : X) : K :=
  if x ≠ y ∧ (v x = true ∧ ¬ Opp D c x) ∧ (v y = true ∧ ¬ Opp D c y) then
    sgn K n v x * (sgn K n (update v x false) y *
      val f (update (update v x false) y false) c)
  else 0

theorem twice (n : X → ℕ) (f : Gen D → K) {v : X → Bool} {c : E → Bool}
    (h : Compat D v c) :
    diff D (weights E K n) (diff D (weights E K n) f) ⟨(v,c),h⟩ =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (X × X)), path n f v c p.1 p.2 := by
  rw [signed_formula _ _ h, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  by_cases a : v x = true ∧ ¬ Opp D c x
  · have hh := changeBit h x false a.2
    rw [if_pos a, val_eq _ hh, signed_formula _ _ hh, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases b : x = y
    · subst y
      simp [path]
    · simp [path, b, a, update_of_ne (Ne.symm b), mul_ite]
  · simp [path, a]

theorem swap_path (n : X → ℕ) (hn : Injective n) (f : Gen D → K)
    (v : X → Bool) (c : E → Bool) (x y : X) :
    path n f v c x y + path n f v c y x = 0 := by
  unfold path
  split
  next a =>
    obtain ⟨hne,hx,hy⟩ := a
    rw [if_pos ⟨hne.symm,hy,hx⟩, update_comm hne]
    have h₁ := sgn_down (K := K) n v x y
    have h₂ := sgn_down (K := K) n v y x
    rcases lt_or_gt_of_ne (hn.ne hne) with lt | gt
    · simp [lt, not_lt.mpr lt.le, hx.1] at h₁ h₂
      rw [← h₁, ← h₂]
      ring
    · simp [gt, not_lt.mpr gt.le, hy.1] at h₁ h₂
      rw [← h₁, ← h₂]
      ring
  next a =>
    rw [if_neg (fun b => a ⟨b.1.symm,b.2.2,b.2.1⟩), add_zero]

theorem exists_good (K : Type) [Field K] (D : X → Fin 4 → E) :
    ∃ l : (X → Bool) → X → (E → Bool) → K, Good D l := by
  let n := fun x => (Fintype.equivFin X x).val
  have hn : Injective n := Fin.val_injective.comp (Fintype.equivFin X).injective
  refine ⟨weights E K n, fun v x _ _ _ _ => sgn_ne n v x, ?_⟩
  apply LinearMap.ext
  intro f
  funext ⟨⟨v,c⟩,h⟩
  rw [LinearMap.comp_apply, twice _ _ h]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => swap_path n hn f v c p.1 p.2)
    ?_ (by simp) (by simp)
  rintro ⟨x,y⟩ _ hp he
  have hxy : y = x := congrArg Prod.fst he
  subst y
  simp [path] at hp

-- Parity converts a coloring alternating along strands into one on components.
omit [Fintype X] [DecidableEq X] in
theorem color_equiv (par : E → Bool)
    (hp : ∀ x, par (D x 2) = !par (D x 0) ∧ par (D x 3) = !par (D x 1)) :
    Nonempty (Frozen D ≃ (Quot (Strand D) → Bool)) := by
  have flip : ∀ a b p q : Bool, a ≠ b → q = !p → (a ^^ p) = (b ^^ q) := by decide
  let F : Frozen D → Quot (Strand D) → Bool := fun p =>
    Quot.lift (fun e => p.val.val.2 e ^^ par e) (by
      rintro a b ⟨x, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
      · exact flip _ _ _ _ (p.property x).1 (hp x).1
      · exact flip _ _ _ _ (p.property x).2 (hp x).2)
  have pick : ∀ a b c d : Bool, a ≠ c → b ≠ d →
      (if a ^^ b then b = c ∧ d = a else a = b ∧ c = d) := by decide
  have unique : ∀ a b c d t : Bool, a ≠ c →
      (if t then b = c ∧ d = a else a = b ∧ c = d) → t = (a ^^ b) := by decide
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · rintro ⟨⟨⟨v,c⟩,h⟩,hv⟩ ⟨⟨⟨w,d⟩,g⟩,hw⟩ he
    have cd : c = d := by
      funext e
      have eq : (c e ^^ par e) = (d e ^^ par e) := congrFun he (Quot.mk _ e)
      exact (show ∀ a b t : Bool, (a ^^ t) = (b ^^ t) → a = b by decide) _ _ _ eq
    subst d
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext x
    exact (unique _ _ _ _ _ (hv x).1 (h x)).trans (unique _ _ _ _ _ (hw x).1 (g x)).symm
  · intro f
    let c := fun e => f (Quot.mk _ e) ^^ par e
    have alt (a b : E) (hab : Strand D a b) (he : par b = !par a) : c a ≠ c b := by
      unfold c
      rw [Quot.sound hab, he]
      exact (show ∀ a b : Bool, (a ^^ b) ≠ (a ^^ (!b)) by decide) _ _
    have hh : ∀ x, Opp D c x := fun x =>
      ⟨alt _ _ ⟨x,Or.inl ⟨rfl,rfl⟩⟩ (hp x).1, alt _ _ ⟨x,Or.inr ⟨rfl,rfl⟩⟩ (hp x).2⟩
    let v := fun x => c (D x 0) ^^ c (D x 1)
    have h : Compat D v c := fun x => pick _ _ _ _ (hh x).1 (hh x).2
    refine ⟨⟨⟨(v,c),h⟩,hh⟩,?_⟩
    funext q
    induction q using Quot.inductionOn with
    | _ e => exact (show ∀ a b : Bool, ((a ^^ b) ^^ b) = a by decide) (f (Quot.mk _ e)) (par e)

end
end LeeCube

open LeeCube

theorem OMA.solution : type_of% @OMA.S_mo_307616.main := by
  classical
  intro K _ E X _ _ _ _ D
  refine ⟨exists_good K D, ?_⟩
  intro l hl
  obtain ⟨e,he⟩ := homology hl
  refine ⟨⟨e,he⟩, ?_⟩
  intro par hp
  obtain ⟨u⟩ := color_equiv par hp
  letI := Fintype.ofFinite (Frozen D)
  rw [e.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card,
    Nat.card_congr u, Nat.card_fun]
  simp

