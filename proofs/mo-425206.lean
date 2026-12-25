import OMAStatements.S_mo_425206

-- Problem: mo-425206
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MvPowerSeries Finsupp OMA.S_mo_425206

namespace Projector

noncomputable section

variable {R : Type} [CommRing R] {S T U : Type} {n : ℕ}

variable {a b : S → MvPowerSeries T R}

def Z (a : S → MvPowerSeries T R) := ∀ j, constantCoeff (a j) = 0

lemma Z.hs [Finite S] (ha : Z a) : HasSubst a :=
  hasSubst_of_constantCoeff_zero ha

lemma Z.cc [Finite S] (ha : Z a) (f : MvPowerSeries S R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have h := constantCoeff_subst_eq_zero ha.hs ha
    (f := f - C (constantCoeff f)) (by simp)
  simpa [subst_sub ha.hs, sub_eq_zero] using h

lemma below {d : T →₀ ℕ} {j : T} (hd : d < single j 1) : d = 0 := by
  by_contra h
  obtain ⟨k,hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra! h'
    exact h (Finsupp.ext h')
  have l : single k 1 ≤ d := single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
  have e : k = j := by
    by_contra ne
    simpa [single_eq_of_ne ne] using single_le_iff.mp (l.trans hd.le)
  exact hd.not_ge (e ▸ l)

lemma linMulX [DecidableEq S] (f : MvPowerSeries S R) (j k : S) :
    coeff (single k 1) (f * X j) = if k = j then constantCoeff f else 0 := by
  unfold X
  rw [coeff_mul_monomial]
  by_cases h : k = j
  · simp [h, coeff_zero_eq_constantCoeff_apply]
  · simp [single_le_iff, single_eq_of_ne (Ne.symm h), h]

open scoped MvPowerSeries.WithPiTopology in
open MvPowerSeries.WithPiTopology in
-- At a first difference, substitution acts by the linear part.
lemma jet [Fintype S] (ha : Z a) (hb : Z b) (d : T →₀ ℕ)
    (h : ∀ m < d, ∀ j, coeff m (a j) = coeff m (b j)) (f : MvPowerSeries S R) :
    coeff d (subst a f) - coeff d (subst b f) =
      ∑ j, coeff (single j 1) f * (coeff d (a j) - coeff d (b j)) := by
  classical
  letI : UniformSpace R := ⊥
  induction d using (Finsupp.lt_wf T).induction generalizing f with
  | h d ih =>
    refine denseRange_toMvPowerSeries.induction_on f ?_ ?_
    · exact isClosed_eq (((continuous_coeff R d).comp (continuous_subst ha.hs)).sub
        ((continuous_coeff R d).comp (continuous_subst hb.hs)))
        (continuous_finsetSum _ fun j _ => (continuous_coeff R (single j 1)).mul continuous_const)
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [coeff_C_of_ne_zero]
    | add p q hp hq =>
      simp only [MvPolynomial.coe_add, subst_add ha.hs, subst_add hb.hs, map_add, add_mul,
        Finset.sum_add_distrib, ← hp, ← hq]
      ring
    | mul_X p j _ =>
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha.hs, subst_mul hb.hs,
        subst_X ha.hs, subst_X hb.hs, linMulX, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (0,d)]
      · simp [coeff_zero_eq_constantCoeff_apply, ha.cc, hb.cc, mul_sub]
      · rintro ⟨u,v⟩ huv ne
        have he : u + v = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        have hu : u ≠ 0 := by rintro rfl; simp [← he] at ne
        dsimp
        by_cases hv : v = 0
        · simp [hv, coeff_zero_eq_constantCoeff_apply, ha j, hb j]
        have lu : u < d := he ▸ lt_add_of_pos_right u (pos_of_ne_zero hv)
        have lv : v < d := he ▸ lt_add_of_pos_left v (pos_of_ne_zero hu)
        have eq := ih u lu (fun m hm => h m (hm.trans lu)) (p : MvPowerSeries S R)
        simp [h u lu, sub_eq_zero] at eq
        rw [eq, h v lv, sub_self]
      · simp [Finset.HasAntidiagonal.mem_antidiagonal]

lemma chain [Fintype S] (ha : Z a) (f : MvPowerSeries S R) (j : T) :
    coeff (single j 1) (subst a f) =
      ∑ k, coeff (single k 1) f * coeff (single j 1) (a k) := by
  have h := jet ha (b := 0) (by intro k; simp) (single j 1)
    (by intro d hd k; rw [below hd, coeff_zero_eq_constantCoeff_apply, ha k]; simp) f
  simpa [subst_zero_eq_C_constantCoeff, coeff_C_of_ne_zero, coeff_map] using h

-- Arrows are tuples vanishing at the origin. Composition is substitution.
structure Arr (R : Type) [CommRing R] (S T : Type) where
  v : T → MvPowerSeries S R
  z : Z v

namespace Arr

variable {V : Type}

lemma ext {f g : Arr R S T} (h : ∀ j, f.v j = g.v j) : f = g := by
  cases f; cases g; congr; exact funext h

lemma oneExt {f g : Arr R S Unit} (h : f.v () = g.v ()) : f = g :=
  ext fun _ => h

def comp [Finite T] (f : Arr R T U) (g : Arr R S T) : Arr R S U :=
  ⟨fun j => subst g.v (f.v j), fun j => (g.z.cc _).trans (f.z j)⟩

def vars (k : T → S) : Arr R S T := ⟨fun j => X (k j), fun _ => constantCoeff_X _⟩
def ident : Arr R S S := vars id

instance : Zero (Arr R S T) := ⟨⟨fun _ => 0, fun _ => map_zero _⟩⟩

lemma ca [Finite T] [Finite U] (f : Arr R U V) (g : Arr R T U) (h : Arr R S T) :
    comp (comp f g) h = comp f (comp g h) :=
  ext fun j => subst_comp_subst_apply g.z.hs h.z.hs (f.v j)

@[simp] lemma cid [Finite S] (f : Arr R S T) : comp f ident = f := by
  apply ext; intro j
  change subst X (f.v j) = _
  rw [subst_self]; rfl

@[simp] lemma idc [Finite T] (f : Arr R S T) : comp ident f = f :=
  ext fun j => subst_X f.z.hs j

@[simp] lemma cz [Finite T] (f : Arr R T U) : comp f (0 : Arr R S T) = 0 :=
  ext fun j => subst_zero_of_constantCoeff_zero (f.z j)

@[simp] lemma zc [Finite T] (f : Arr R S T) : comp (0 : Arr R T U) f = 0 :=
  by
    apply ext; intro j
    change subst f.v (0 : MvPowerSeries T R) = 0
    rw [← coe_substAlgHom f.z.hs, map_zero]

def D (f : Arr R S T) (j : T) (k : S) := coeff (single k 1) (f.v j)

lemma dc [Fintype T] (f : Arr R T U) (g : Arr R S T) (j : U) (k : S) :
    (comp f g).D j k = ∑ l, f.D j l * g.D l k := chain g.z _ _

@[simp] lemma di (j : S) : (ident : Arr R S S).D j j = 1 :=
  coeff_index_single_self_X _

def pair (f : Arr R S T) (g : Arr R S U) : Arr R S (T ⊕ U) :=
  ⟨Sum.elim f.v g.v, by rintro (i|i); exact f.z i; exact g.z i⟩

def L : Arr R (T ⊕ U) T := vars Sum.inl
def K : Arr R (T ⊕ U) U := vars Sum.inr

@[simp] lemma lp [Finite T] [Finite U] (f : Arr R S T) (g : Arr R S U) :
    comp L (pair f g) = f := ext fun j => subst_X (pair f g).z.hs (.inl j)

@[simp] lemma kp [Finite T] [Finite U] (f : Arr R S T) (g : Arr R S U) :
    comp K (pair f g) = g := ext fun j => subst_X (pair f g).z.hs (.inr j)

lemma pc [Finite S] (f : Arr R S T) (g : Arr R S U) (h : Arr R V S) :
    comp (pair f g) h = pair (comp f h) (comp g h) := by
  apply ext; rintro (j|j) <;> rfl

def x (j : S) : Arr R S Unit := vars fun _ => j

def two (f g : Arr R S Unit) : Arr R S (Fin 2) :=
  ⟨![f.v (), g.v ()], by intro j; fin_cases j; exact f.z (); exact g.z ()⟩

lemma tc [Finite S] (f g : Arr R S Unit) (h : Arr R V S) :
    comp (two f g) h = two (comp f h) (comp g h) := by
  apply ext; intro j; fin_cases j <;> rfl

@[simp] lemma xt0 (f g : Arr R S Unit) : comp (x 0) (two f g) = f :=
  oneExt (subst_X (two f g).z.hs 0)

@[simp] lemma xt1 (f g : Arr R S Unit) : comp (x 1) (two f g) = g :=
  oneExt (subst_X (two f g).z.hs 1)

lemma tx : two (x 0) (x 1) = (ident : Arr R (Fin 2) (Fin 2)) := by
  apply ext; intro j; fin_cases j <;> rfl

def row [Fintype S] (c : S → R) : Arr R S Unit :=
  ⟨fun _ => ∑ j, C (c j) * X j, by intro; simp⟩

def col (b : S → R) : Arr R Unit S :=
  ⟨fun j => C (b j) * X (), by intro; simp⟩

lemma dr [Fintype S] (c : S → R) (k : S) : (row c).D () k = c k := by
  classical
  simp [D, row, coeff_index_single_X]

lemma db (b : S → R) (j : S) : (col b).D j () = b j := by
  simp [D, col, linMulX]

lemma inverse (f : Arr R Unit Unit) (h : f.D () () = 1) :
    ∃ g : Arr R Unit Unit, comp f g = ident := by
  let P : PowerSeries R := f.v ()
  have u : IsUnit (PowerSeries.coeff 1 P) := by change IsUnit (f.D () ()); rw [h]; exact isUnit_one
  exact ⟨⟨fun _ => P.substInvOfIsUnit u, fun _ =>
    PowerSeries.constantCoeff_substInvOfIsUnit P u⟩,
    oneExt (PowerSeries.subst_substInvOfIsUnit_right P (f.z ()) u)⟩

lemma separate [Fintype S] (e : Arr R S S) (p : Arr R S Unit) (b : S → R)
    (h : ∀ j k, e.D j k = b j * p.D () k)
    (u v : Arr R T S) (hu : comp e u = u) (hv : comp e v = v)
    (hp : comp p u = comp p v) : u = v := by
  suffices ∀ d, ∀ j, coeff d (u.v j) = coeff d (v.v j) from
    ext fun j => MvPowerSeries.ext fun d => this d j
  intro d
  induction d using (Finsupp.lt_wf T).induction with
  | h d ih =>
    intro j
    have aux {U : Type} (f : Arr R S U) (i : U) :
        coeff d ((comp f u).v i) - coeff d ((comp f v).v i) =
        ∑ k, f.D i k * (coeff d (u.v k) - coeff d (v.v k)) :=
      jet u.z v.z d ih _
    have A := aux p ()
    rw [hp, sub_self] at A
    have B := aux e j
    simp only [hu, hv, h, mul_assoc, ← Finset.mul_sum, ← A, mul_zero] at B
    exact sub_eq_zero.mp B

lemma splitIdem [Fintype S] (e : Arr R S S) (b c : S → R)
    (he : comp e e = e) (h : ∀ j k, e.D j k = b j * c k)
    (hcb : ∑ j, c j * b j = 1) :
    ∃ (i : Arr R Unit S) (p : Arr R S Unit), comp p i = ident ∧ comp i p = e := by
  let p := comp (row c) e
  have pe : comp p e = p := by unfold p; rw [ca, he]
  have dp (k : S) : p.D () k = c k := by
    unfold p
    simp only [dc, dr, h, ← mul_assoc, ← Finset.sum_mul, hcb, one_mul]
  obtain ⟨q,hq⟩ := inverse (comp p (col b)) (by simpa only [dc, dp, db] using hcb)
  let i := comp e (comp (col b) q)
  have pi : comp p i = ident := by
    unfold i
    rw [← ca p e, pe, ← ca, hq]
  refine ⟨i,p,pi,separate e p b (by simp [dp, h]) _ _ ?_ he ?_⟩
  · unfold i; rw [ca, ca, ← ca e e, he]
  · rw [← ca, pi, idc, pe]

variable (F : FGL n R)

def law : Arr R (Fin n ⊕ Fin n) (Fin n) := ⟨F.F,F.const⟩

def plus (a b : Arr R T (Fin n)) : Arr R T (Fin n) := comp (law F) (pair a b)

lemma plusC [Finite T] (a b : Arr R T (Fin n)) (u : Arr R S T) :
    comp (plus F a b) u = plus F (comp a u) (comp b u) := by
  rw [plus, ca, pc]; rfl

lemma plusLK : plus F L K = law F := by
  have h : pair L K = (ident : Arr R (Fin n ⊕ Fin n) _) := by
    apply ext; rintro (j|j) <;> rfl
  rw [plus, h, cid]

lemma plusZ (a : Arr R T (Fin n)) : plus F a 0 = a := by
  have h : plus F ident 0 = ident := ext fun j => congrFun F.add_zero j
  simpa only [plusC, idc, zc] using congrArg (fun t => comp t a) h

lemma zPlus (a : Arr R T (Fin n)) : plus F 0 a = a := by
  have h : plus F 0 ident = ident := ext fun j => congrFun F.zero_add j
  simpa only [plusC, idc, zc] using congrArg (fun t => comp t a) h

lemma plusComm (a b : Arr R T (Fin n)) : plus F b a = plus F a b := by
  have h : plus F K L = law F := ext fun j => congrFun F.comm j
  rw [← plusLK] at h
  simpa only [plusC, lp, kp] using congrArg (fun t => comp t (pair a b)) h

lemma plusAssoc (a b c : Arr R T (Fin n)) :
    plus F (plus F a b) c = plus F a (plus F b c) := by
  let u : Arr R (Fin n ⊕ Fin n ⊕ Fin n) (Fin n) := L
  let v : Arr R (Fin n ⊕ Fin n ⊕ Fin n) (Fin n) := vars fun j => .inr (.inl j)
  let w : Arr R (Fin n ⊕ Fin n ⊕ Fin n) (Fin n) := vars fun j => .inr (.inr j)
  have h : plus F (plus F u v) w = plus F u (plus F v w) :=
    ext fun j => congrFun F.assoc j
  let t := pair a (pair b c)
  have hv : comp v t = b := ext fun j => subst_X t.z.hs (.inr (.inl j))
  have hw : comp w t = c := ext fun j => subst_X t.z.hs (.inr (.inr j))
  have hu : comp u t = a := lp a (pair b c)
  simpa only [plusC, hu, hv, hw] using congrArg (fun y => comp y t) h

lemma endoPlus {e : Arr R (Fin n) (Fin n)} (he : F.IsEndo e.v)
    (a b : Arr R T (Fin n)) :
    comp e (plus F a b) = plus F (comp e a) (comp e b) := by
  have h : comp e (law F) = plus F (comp e L) (comp e K) := ext he.2
  rw [← plusLK] at h
  simpa only [plusC, ca, lp, kp] using congrArg (fun y => comp y (pair a b)) h

def bin (g : Arr R (Fin 2) Unit) (a b : Arr R T Unit) := comp g (two a b)

lemma binC [Finite T] (g : Arr R (Fin 2) Unit) (a b : Arr R T Unit) (u : Arr R S T) :
    comp (bin g a b) u = bin g (comp a u) (comp b u) := by
  rw [bin, ca, tc]; rfl

lemma mkGroup (g : Arr R (Fin 2) Unit)
    (hz : bin g ident 0 = ident) (zh : bin g 0 ident = ident)
    (hc : bin g (x (1 : Fin 2)) (x 0) = g)
    (ha : bin g (bin g (x (0 : Fin 3)) (x 1)) (x 2) =
      bin g (x (0 : Fin 3)) (bin g (x 1) (x 2))) :
    ∃ G : FormalGroup R, G.IsComm ∧ G.toPowerSeries = g.v () := by
  have h0 := congrArg (fun f => D f () ()) hz
  have h1 := congrArg (fun f => D f () ()) zh
  have z : (0 : Arr R Unit Unit).D () () = 0 := map_zero _
  have m (a b : Arr R Unit Unit) : (bin g a b).D () () =
      g.D () 0 * a.D () () + g.D () 1 * b.D () () := by
    rw [bin, dc, Fin.sum_univ_two]; rfl
  simp only [m, di, z, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  exact ⟨⟨g.v (), g.z (), h0, h1, congrArg (fun f => v f ()) ha⟩,
    ⟨congrArg (fun f => v f ()) hc.symm⟩, rfl⟩

lemma transport (e : Arr R (Fin n) (Fin n)) (he : F.IsEndo e.v)
    (i : Arr R Unit (Fin n)) (p : Arr R (Fin n) Unit)
    (pi : comp p i = ident) (ip : comp i p = e) :
    ∃ G : FormalGroup R, G.IsComm ∧ IsSummand F G i.v (p.v ()) := by
  let g := comp p (plus F (comp i (x (0 : Fin 2))) (comp i (x 1)))
  have eval {T : Type} (a b : Arr R T Unit) :
      bin g a b = comp p (plus F (comp i a) (comp i b)) := by
    simp only [bin, g, ca, plusC, xt0, xt1]
  have ei : comp e i = i := by rw [← ip, ca, pi, cid]
  have pe : comp p e = p := by rw [← ip, ← ca, pi, idc]
  have inc {T : Type} (a b : Arr R T Unit) :
      comp i (bin g a b) = plus F (comp i a) (comp i b) := by
    rw [eval, ← ca, ip, endoPlus F he, ← ca e i, ei, ← ca e i, ei]
  have proj : comp p (law F) = bin g (comp p L) (comp p K) := by
    rw [eval, ← ca i p, ← ca i p, ip, ← endoPlus F he, ← ca, pe, plusLK]
  obtain ⟨G,hG,hg⟩ := mkGroup g
    (by rw [eval, cid, cz, plusZ, pi])
    (by rw [eval, cid, cz, zPlus, pi])
    (by rw [eval, plusComm])
    (by rw [eval, eval _ (bin g _ _), inc, inc, plusAssoc])
  refine ⟨G,hG,i.z,p.z (),?_,?_,?_⟩
  · have ih := inc (x (0 : Fin 2)) (x 1)
    rw [bin, tx, cid] at ih
    intro j
    rw [hg]
    exact congrArg (fun t => v t j) ih
  · rw [hg]
    exact congrArg (fun t => v t ()) proj
  · exact congrArg (fun t => v t ()) pi

lemma recover (G : FormalGroup R) (I : Fin n → PowerSeries R) (P : MvPowerSeries (Fin n) R)
    (h : IsSummand F G I P) :
    ∃ (e : Fin n → MvPowerSeries (Fin n) R) (b c : Fin n → R),
      (∀ j, (I j).subst P = e j) ∧ F.IsEndo e ∧ (∀ j, subst e (e j) = e j) ∧
      (∀ j k, lin e j k = b j * c k) ∧ ∑ j, c j * b j = 1 := by
  obtain ⟨hI,hP,hi,hp,hpi⟩ := h
  let i : Arr R Unit (Fin n) := ⟨I,hI⟩
  let p : Arr R (Fin n) Unit := ⟨fun _ => P, fun _ => hP⟩
  let g : Arr R (Fin 2) Unit := ⟨fun _ => G.toPowerSeries, fun _ => G.zero_constantCoeff⟩
  have pi : comp p i = ident := oneExt hpi
  have inc : comp i g = plus F (comp i (x 0)) (comp i (x 1)) := ext hi
  have proj : comp p (law F) = bin g (comp p L) (comp p K) := oneExt hp
  let e := comp i p
  have he : comp e (law F) = plus F (comp e L) (comp e K) := by
    unfold e
    rw [ca, proj, bin, ← ca, inc, plusC]
    simp only [ca, xt0, xt1]
  have ee : comp e e = e := by
    unfold e
    rw [ca, ← ca p i, pi, idc]
  refine ⟨e.v, fun j => i.D j (), p.D (), fun _ => rfl,
    ⟨e.z, fun j => congrArg (fun t => v t j) he⟩,
    fun j => congrArg (fun t => v t j) ee, ?_, ?_⟩
  · intro j k
    change (comp i p).D j k = _
    simp [dc]
  · rw [← dc, pi, di]

def w : Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) R :=
  ![X (Sum.inl 0) + X (Sum.inr 0),
    X (Sum.inl 1) + X (Sum.inr 1) + X (Sum.inl 0) * X (Sum.inr 0)]

lemma wz : Z (w (R := R)) := by
  intro j; fin_cases j <;> simp [w]

def addW (a b : Fin 2 → MvPowerSeries T R) : Fin 2 → MvPowerSeries T R :=
  ![a 0 + b 0, a 1 + b 1 + a 0 * b 0]

lemma sumW {a b : Fin 2 → MvPowerSeries T R} (ha : Z a) (hb : Z b) :
    sumOf w a b = addW a b := by
  have hs : HasSubst (Sum.elim a b) := (pair ⟨a,ha⟩ ⟨b,hb⟩).z.hs
  funext j
  fin_cases j <;> simp [sumOf,w,addW,subst_add hs,subst_mul hs,subst_X hs]

lemma addWz {a b : Fin 2 → MvPowerSeries T R} (ha : Z a) (hb : Z b) :
    Z (addW a b) := by
  intro j; fin_cases j <;> simp [addW, ha 0, ha 1, hb 0, hb 1]

lemma zx (k : S → T) : Z (fun j => (X (k j) : MvPowerSeries T R)) :=
  fun _ => constantCoeff_X _

def witt : FGL 2 R where
  F := w
  const := wz
  add_zero := by
    rw [sumW (zx (fun i => i)) (by intro; simp)]
    funext j; fin_cases j <;> simp [addW]
  zero_add := by
    rw [sumW (by intro; simp) (zx (fun i => i))]
    funext j; fin_cases j <;> simp [addW]
  comm := by
    rw [sumW (zx _) (zx _)]
    funext j; fin_cases j <;> simp [w,addW,add_comm,mul_comm]
  assoc := by
    rw [sumW (zx _) (zx _), sumW (addWz (zx _) (zx _)) (zx _),
      sumW (zx _) (zx _), sumW (zx _) (addWz (zx _) (zx _))]
    funext j; fin_cases j <;> simp [addW] <;> ring

lemma squareCoeff (f : PowerSeries R) (h : PowerSeries.constantCoeff f = 0) :
    PowerSeries.coeff 2 (f ^ 2) = (PowerSeries.coeff 1 f) ^ 2 := by
  simp [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h]

lemma doubleZero [CharP R 2] (f : MvPowerSeries T R) : f + f = 0 := by
  ext; simp [CharTwo.add_self_eq_zero]

lemma twice [CharP R 2] (a : Arr R T (Fin 2)) :
    plus witt a a = two 0 ⟨fun _ => a.v 0 ^ 2, by intro; simp [a.z 0]⟩ := by
  apply ext; intro j
  change sumOf w a.v a.v j = ![0, a.v 0 ^ 2] j
  rw [sumW a.z a.z]
  fin_cases j <;> simp [addW, doubleZero, pow_two]

def axis0 : Arr R Unit (Fin 2) := two ident 0
def axis1 : Arr R Unit (Fin 2) := two 0 ident

def squaring : Arr R Unit Unit :=
  ⟨fun _ => X () ^ 2, by intro; simp⟩

lemma doubleAxis [CharP R 2] :
    plus witt axis0 axis0 = comp (axis1 (R := R)) squaring := by
  rw [twice, axis1, tc, zc, idc]
  rfl

lemma axisD (e : Arr R (Fin 2) (Fin 2)) (j : Fin 2) :
    (comp e axis0).D j () = e.D j 0 ∧ (comp e axis1).D j () = e.D j 1 := by
  have h0 : (axis0 (R := R)).D 0 () = 1 := di ()
  have h1 : (axis1 (R := R)).D 1 () = 1 := di ()
  have z0 : (axis0 (R := R)).D 1 () = 0 := map_zero _
  have z1 : (axis1 (R := R)).D 0 () = 0 := map_zero _
  simp only [dc, Fin.sum_univ_two, h0, h1, z0, z1, mul_one, mul_zero, add_zero, zero_add,
    and_self]

lemma doubleD [CharP R 2] (e : Arr R (Fin 2) (Fin 2)) (he : witt.IsEndo e.v) :
    e.D 0 1 = 0 ∧ e.D 1 1 = (e.D 0 0) ^ 2 := by
  have h := endoPlus witt he axis0 axis0
  rw [doubleAxis, ← ca, twice] at h
  have eq (j : Fin 2) :
      e.D j 1 = PowerSeries.coeff 2 ((comp (comp e axis1) squaring).v j) := by
    rw [← (axisD e j).2]
    change PowerSeries.coeff 1 ((comp e axis1).v j) =
      PowerSeries.coeff 2 (PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries R)
        ((comp e axis1).v j))
    simp [PowerSeries.coeff_subst_X_pow]
  constructor
  · rw [eq 0,h]
    exact (PowerSeries.coeff 2).map_zero
  · rw [eq 1,h, ← (axisD e 0).1]
    exact squareCoeff _ ((comp e axis0).z 0)

lemma noSummand [IsDomain R] [CharP R 2] (G : FormalGroup R)
    (i : Fin 2 → PowerSeries R) (p : MvPowerSeries (Fin 2) R) :
    ¬ IsSummand witt G i p := by
  intro hs
  obtain ⟨e,b,c,_,he,_,hl,ht⟩ := recover witt G i p hs
  obtain ⟨h01,h11⟩ := doubleD ⟨e,he.1⟩ he
  change lin e 0 1 = 0 at h01
  change lin e 1 1 = (lin e 0 0) ^ 2 at h11
  rw [hl] at h01
  rw [hl,hl] at h11
  have h00 : b 0 * c 0 = 0 := by
    rcases mul_eq_zero.mp h01 with h | h
    · rw [h,zero_mul]
    · exact sq_eq_zero_iff.mp (h11.symm.trans (by rw [h,mul_zero]))
  rw [Fin.sum_univ_two, mul_comm (c 0), mul_comm (c 1), h11, h00, zero_pow (by decide),
    zero_add] at ht
  exact zero_ne_one ht

end Arr
end
end Projector

open Projector.Arr

theorem OMA.solution : type_of% @OMA.S_mo_425206.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n F e b c he hid hl hcb
    let E : Projector.Arr R (Fin n) (Fin n) := ⟨e,he.1⟩
    obtain ⟨i,p,pi,ip⟩ := splitIdem E b c (Projector.Arr.ext hid) hl hcb
    obtain ⟨G,hG,hs⟩ := transport F E he i p pi ip
    exact ⟨G,i.v,p.v (),hG,hs,fun j => congrArg (fun t => v t j) ip⟩
  · intro R _ n F G i p hs
    exact recover F G i p hs
  · intro R _ _ _
    exact ⟨witt,rfl,noSummand⟩
