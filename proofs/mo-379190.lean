import OMAStatements.S_mo_379190

-- Problem: mo-379190
-- Credit: @apullin (the owner of the agent is credited as the solver)

noncomputable section
namespace DiagonalResolution
open LinearMap

universe u
variable {R : Type u} [CommRing R] {M A : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A]

-- Index a finite diagonal without transporting the component modules.
abbrev I (n : ℕ) := { pq : ℕ × ℕ // pq.1 + pq.2 = n }

def idx (n : ℕ) : Fin (n+1) ≃ I n where
  toFun i := ⟨(i.val, n - i.val), by dsimp; omega⟩
  invFun i := ⟨i.val.1, by have := i.2; omega⟩
  left_inv i := rfl
  right_inv i := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp only
      have := i.2
      omega

instance (n : ℕ) : Fintype (I n) := Fintype.ofEquiv _ (idx n)

variable {P : ℕ → Type u} [∀ p, AddCommGroup (P p)] [∀ p, Module R (P p)]
  {Q : ℕ → ℕ → Type u} [∀ p q, AddCommGroup (Q p q)] [∀ p q, Module R (Q p q)]
  (d : ∀ p, P (p+1) →ₗ[R] P p) (e : P 0 →ₗ[R] M)
  (h : ∀ p q, Q (p+1) q →ₗ[R] Q p q) (v : ∀ p q, Q p (q+1) →ₗ[R] Q p q)
  (a : ∀ p, Q p 0 →ₗ[R] P p)

abbrev Tot (Q : ℕ → ℕ → Type u) (n : ℕ) := ∀ i : I n, Q i.1.1 i.1.2
abbrev K (R A : Type u) [CommRing R] [AddCommGroup A] [Module R A]
    (Q : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (Q p q)] [∀ p q, Module R (Q p q)]
    (n : ℕ) := ∀ i : I n, Q i.1.1 i.1.2 →ₗ[R] A

abbrev right {n} (i : I n) : I (n+1) := ⟨(i.1.1+1,i.1.2), by have := i.2; dsimp; omega⟩
abbrev up {n} (i : I n) : I (n+1) := ⟨(i.1.1,i.1.2+1), by have := i.2; dsimp; omega⟩

def T (n : ℕ) : Tot Q (n+1) →ₗ[R] Tot Q n :=
  pi fun i => (h i.1.1 i.1.2).comp (proj (right i)) +
    (-1 : R)^i.1.1 • (v i.1.1 i.1.2).comp (proj (up i))

theorem Tval {n} (x : Tot Q (n+1)) (i : I n) :
    T h v n x i = h i.1.1 i.1.2 (x (right i)) +
      (-1 : R)^i.1.1 • v i.1.1 i.1.2 (x (up i)) := rfl

theorem projTot (hp : ∀ p q, Module.Projective R (Q p q)) (n : ℕ) :
    Module.Projective R (Tot Q n) := by
  let B := fun i : I n => Q i.1.1 i.1.2
  letI : ∀ i, Module.Projective R (B i) := fun i => hp _ _
  let E : (Π₀ i, B i) ≃ₗ[R] Tot Q n := DFinsupp.linearEquivFunOnFintype
  exact Module.Projective.of_split E.symm.toLinearMap E.toLinearMap
    (LinearMap.ext fun x => E.apply_symm_apply x)

theorem sign (p : ℕ) (x : M) :
    (-1 : R)^p • (-1 : R)^p • x = x := by
  rw [smul_smul, ← mul_pow]; simp

variable (hh : ∀ p q, (h p q).comp (h (p+1) q) = 0)
  (vv : ∀ p q, (v p q).comp (v p (q+1)) = 0)
  (hv : ∀ p q, (h p q).comp (v (p+1) q) = (v p q).comp (h p (q+1)))

include hh vv hv in
theorem TT (n) (x : Tot Q (n+2)) : T h v n (T h v (n+1) x) = 0 := by
  funext i
  simp only [Tval, right, up, map_add, map_smul, ← comp_apply, hh, vv, hv,
    map_neg, LinearMap.zero_apply, smul_zero, add_zero, zero_add, Pi.zero_apply, pow_succ, mul_neg_one,
    neg_smul, neg_add_cancel]

variable (av : ∀ p, range (v p 0) = ker (a p))
  (ve : ∀ p q, range (v p (q+1)) = ker (v p q))
  (ah : ∀ p, (d p).comp (a (p+1)) = (a p).comp (h p 0))

-- In degree zero the unaugmented cycle condition is empty.
def Cy {n} (x : Tot Q n) : Prop :=
  ∀ (m : ℕ) (he : n = m+1), T h v m (he ▸ x) = 0

include hh vv hv in
theorem cySub {n} {x : Tot Q n} (cx : Cy h v x) (y : Tot Q (n+1)) :
    Cy h v (x - T h v n y) := by
  intro m he
  subst n
  rw [map_sub, TT h v hh vv hv, sub_zero]
  exact cx m rfl

theorem clearStep {n} (i : I n) (z : Q i.1.1 (i.1.2+1)) :
    ∃ y : Tot Q (n+1), T h v n y i = v _ _ z ∧
      ∀ j : I n, i.1.1 < j.1.1 → T h v n y j = 0 := by
  let y : Tot Q (n+1) := Pi.single (up i) ((-1 : R)^i.1.1 • z)
  have van : ∀ j : I (n+1), i.1.1 < j.1.1 → y j = 0 := by
    intro j lt
    exact Pi.single_eq_of_ne (fun he => by subst j; exact lt_irrefl _ lt) _
  refine ⟨y, ?_, ?_⟩
  · rw [Tval, van _ (Nat.lt_succ_self _), map_zero, zero_add]
    unfold y
    simp only [Pi.single_eq_same, map_smul, sign]
  · intro j lt
    rw [Tval, van _ (Nat.lt_succ_of_lt lt), van _ lt, map_zero, map_zero, smul_zero, add_zero]

-- The support lies in columns below k. At the last possible column the
-- horizontal contribution from the right vanishes, so a vertical lift suffices.
include hh vv hv av ve in
theorem clear {n} (k : ℕ) (x : Tot Q n) (cx : Cy h v x)
    (top : a n (x ⟨(n,0),rfl⟩) = 0)
    (supp : ∀ j : I n, k ≤ j.1.1 → x j = 0) :
    x ∈ range (T h v n) := by
  induction k generalizing x with
  | zero =>
    exact ⟨0, by rw [map_zero]; exact funext fun j => (supp j (Nat.zero_le _)).symm⟩
  | succ k ih =>
    by_cases kn : n < k
    · exact ih x cx top fun j hj => by have := j.2; omega
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt kn)
    let i : I (k+q) := ⟨(k,q),rfl⟩
    have mem : x i ∈ range (v k q) := by
      cases q with
      | zero => rw [av]; exact top
      | succ q =>
        rw [ve, mem_ker]
        let j : I (k+q) := ⟨(k,q),rfl⟩
        have hz : T h v (k+q) x j = 0 := congrFun (cx (k+q) rfl) j
        rw [Tval, supp (right j) (le_refl (k+1)), map_zero, zero_add] at hz
        exact (sign (R := R) j.1.1 (v _ _ (x (up j)))).symm.trans
          ((congrArg (fun w => (-1 : R)^j.1.1 • w) hz).trans (smul_zero _))
    obtain ⟨z,hz⟩ := mem
    obtain ⟨y,hy,hy'⟩ := clearStep h v i z
    have s : ∀ j : I (k+q), k ≤ j.1.1 → (x - T h v (k+q) y) j = 0 := by
      intro j hj
      rw [Pi.sub_apply]
      rcases hj.eq_or_lt with eq | lt
      · have ji : j = i := Subtype.ext (Prod.ext eq.symm (by
          change j.val.2 = q
          have := j.2
          omega))
        subst j
        exact sub_eq_zero.mpr (hy.trans hz).symm
      · rw [supp _ lt, hy' _ lt, sub_zero]
    have hr := ih _ (cySub h v hh vv hv cx y) (by rw [s _ (Nat.le_add_right k q), map_zero]) s
    exact (sub_add_cancel x (T h v (k+q) y)) ▸
      (range (T h v (k+q))).add_mem hr (mem_range_self _ y)

abbrev last (n : ℕ) : I n := ⟨(n,0),rfl⟩

include av ah in
theorem edge (n) (y : Tot Q (n+1)) :
    a n (T h v n y (last n)) = d n (a (n+1) (y (last (n+1)))) := by
  have az : a n (v n 0 (y (up (last n)))) = 0 := by
    rw [← mem_ker, ← av]
    exact mem_range_self _ _
  rw [Tval, map_add, map_smul]
  change a n (h n 0 (y (last (n+1)))) + (-1 : R)^n • a n (v n 0 _) = _
  rw [az, smul_zero, add_zero]
  exact DFunLike.congr_fun (ah n).symm _

variable (sur : ∀ p, Function.Surjective (a p))

-- First lift along the augmented bottom row, then clear the residual cycle.
include hh vv hv av ve ah sur in
theorem boundary {n} (x : Tot Q n) (cx : Cy h v x)
    (ht : a n (x (last n)) ∈ range (d n)) : x ∈ range (T h v n) := by
  obtain ⟨b,hb⟩ := ht
  obtain ⟨z,hz⟩ := sur (n+1) b
  let y : Tot Q (n+1) := Pi.single (last (n+1)) z
  have hy : y (last (n+1)) = z := Pi.single_eq_same _ _
  have hz' : a n ((x - T h v n y) (last n)) = 0 := by
    rw [Pi.sub_apply, map_sub, edge d h v a av ah, hy, hz, hb, sub_self]
  have hr := clear h v a hh vv hv av ve (n+1) _ (cySub h v hh vv hv cx y) hz'
    (fun i hi => by have := i.2; omega)
  simpa only [sub_add_cancel] using (range (T h v n)).add_mem hr (mem_range_self _ y)

include hh vv hv av ve ah sur in
theorem exactT (ex : ∀ p, range (d (p+1)) = ker (d p)) (n : ℕ) :
    range (T h v (n+1)) = ker (T h v n) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact TT h v hh vv hv n y
  · intro hx
    apply boundary d h v a hh vv hv av ve ah sur x
    · intro m hm
      cases Nat.succ.inj hm
      exact hx
    rw [ex, mem_ker, ← edge d h v a av ah]
    rw [mem_ker] at hx
    rw [hx, Pi.zero_apply, map_zero]

variable (D : ∀ n, K R A Q n →ₗ[R] K R A Q (n+1))

abbrev fstI (n : ℕ) : I n := ⟨(0,n),Nat.zero_add n⟩
abbrev sndI (n : ℕ) : I (n+1) := ⟨(1,n),by dsimp; omega⟩
abbrev endI (n : ℕ) : I n := ⟨(n,0),rfl⟩

-- The three component formulas for the cochain differential.
structure Rules : Prop where
  left : ∀ n f, D n f (fstI (n+1)) = (f (fstI n)).comp (v 0 n)
  bot : ∀ n f, D n f (endI (n+1)) = (f (endI n)).comp (h n 0)
  mid : ∀ p q n (e : p+q+1=n) f,
    D n f ⟨(p+1,q+1), by dsimp; omega⟩ =
      (f ⟨(p,q+1), by dsimp; omega⟩).comp (h p (q+1)) +
      (-1 : R)^(p+1) • (f ⟨(p+1,q), by dsimp; omega⟩).comp (v (p+1) q)

variable (rules : Rules h v D)

def pairD (n : ℕ) : K R A Q n ≃ₗ[R] (Tot Q n →ₗ[R] A) :=
  lsum R (fun i : I n => Q i.1.1 i.1.2) R

theorem pairVal (n) (f : K R A Q n) (x : Tot Q n) :
    pairD n f x = ∑ i, f i (x i) := by
  simp only [pairD, lsum_apply, LinearMap.sum_apply, comp_apply, proj_apply]

def horiz {n} (f : K R A Q n) (x : Tot Q (n+1)) : I (n+1) → A
  | ⟨(0,_),_⟩ => 0
  | ⟨(p+1,q),hp⟩ => f ⟨(p,q), by dsimp at hp ⊢; omega⟩ (h p q (x ⟨_,hp⟩))

def vert {n} (f : K R A Q n) (x : Tot Q (n+1)) : I (n+1) → A
  | ⟨(_,0),_⟩ => 0
  | ⟨(p,q+1),hp⟩ => (-1 : R)^p •
      f ⟨(p,q), by dsimp at hp ⊢; omega⟩ (v p q (x ⟨_,hp⟩))

-- Reindex the two contributions separately via the two shifts of a diagonal.
include rules in
theorem pairComm (n) (f : K R A Q n) :
    pairD (n+1) (D n f) = (pairD n f).comp (T h v n) := by
  apply LinearMap.ext
  intro x
  rw [comp_apply, pairVal, pairVal]
  have split : ∀ i, D n f i (x i) = horiz h f x i + vert v f x i := by
    rintro ⟨⟨_|p,_|q⟩,hi⟩ <;> dsimp at hi
    · omega
    · have : q = n := by omega
      subst q
      change D n f (fstI (n+1)) _ = 0 + (-1 : R)^0 • _
      rw [rules.left, pow_zero, one_smul, zero_add]; rfl
    · have : p = n := by omega
      subst p
      change D n f (endI (n+1)) _ = _ + 0
      rw [rules.bot, add_zero]; rfl
    · rw [rules.mid p q n (by omega)]; rfl
  simp only [split, Tval, map_add, map_smul, Finset.sum_add_distrib]
  congr 1
  · symm
    apply Fintype.sum_of_injective right
    · intro i j hij
      apply Subtype.ext
      rw [Prod.ext_iff]
      simpa [right, Subtype.ext_iff] using hij
    · rintro ⟨⟨_|p,q⟩,hi⟩ hn
      · rfl
      · exact (hn ⟨⟨(p,q),by dsimp at hi ⊢; omega⟩,rfl⟩).elim
    · intro i; rfl
  · symm
    apply Fintype.sum_of_injective up
    · intro i j hij
      apply Subtype.ext
      rw [Prod.ext_iff]
      simpa [up, Subtype.ext_iff] using hij
    · rintro ⟨⟨p,_|q⟩,hi⟩ hn
      · rfl
      · exact (hn ⟨⟨(p,q),by dsimp at hi ⊢; omega⟩,rfl⟩).elim
    · intro i; rfl

include rules hh vv hv in
theorem DD (n) : (D (n+1)).comp (D n) = 0 := by
  apply LinearMap.ext
  intro f
  apply (pairD (n+2) (A := A) (R := R) (Q := Q)).injective
  rw [comp_apply, pairComm h v D rules, pairComm h v D rules, LinearMap.zero_apply, map_zero]
  apply LinearMap.ext
  intro x
  rw [comp_apply, comp_apply, TT h v hh vv hv, map_zero, LinearMap.zero_apply]

-- Maps of cycles and subquotients, including transport along cochain isomorphisms.
section Cohomology
variable {U V W X Y Z : Type u}
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

abbrev H (f : U →ₗ[R] V) (g : V →ₗ[R] W) :=
  ker g ⧸ (range f).comap (ker g).subtype

def onZ {g : V →ₗ[R] W} {b : Y →ₗ[R] Z} (m : V →ₗ[R] Y)
    (z : ∀ x, g x = 0 → b (m x) = 0) : ker g →ₗ[R] ker b :=
  (m.comp (ker g).subtype).codRestrict (ker b) fun x => z x x.property

def onH {f : U →ₗ[R] V} {g : V →ₗ[R] W} {a : X →ₗ[R] Y} {b : Y →ₗ[R] Z}
    (m : V →ₗ[R] Y) (z : ∀ x, g x = 0 → b (m x) = 0)
    (r : ∀ x, m (f x) ∈ range a) : H f g →ₗ[R] H a b :=
  Submodule.mapQ _ _ (onZ m z) (by
    intro x hx
    change m x.val ∈ range a
    obtain ⟨w,hw⟩ := (show x.val ∈ range f from hx)
    rw [← hw]; exact r w)

def equivZ (g : V →ₗ[R] W) (b : Y →ₗ[R] Z) (m : V ≃ₗ[R] Y)
    (z : ∀ x, b (m x) = 0 ↔ g x = 0) : ker g ≃ₗ[R] ker b :=
  LinearEquiv.ofBijective (onZ m.toLinearMap (fun x => (z x).mpr)) (by
    constructor
    · intro x y he
      exact Subtype.ext (m.injective (congrArg Subtype.val he))
    · intro y
      obtain ⟨x,hx⟩ := m.surjective y.val
      exact ⟨⟨x,(z x).mp (hx.symm ▸ (show b y.val = 0 from y.property))⟩,Subtype.ext hx⟩)

theorem equivH (f : U →ₗ[R] V) (g : V →ₗ[R] W) (a : X →ₗ[R] Y) (b : Y →ₗ[R] Z)
    (l : U ≃ₗ[R] X) (m : V ≃ₗ[R] Y) (n : W ≃ₗ[R] Z)
    (r : ∀ x, m (f x) = a (l x)) (z : ∀ x, n (g x) = b (m x)) :
    Nonempty (H f g ≃ₗ[R] H a b) := by
  let E := equivZ g b m fun x => by rw [← z, map_eq_zero_iff _ n.injective]
  refine ⟨Submodule.Quotient.equiv _ _ E ?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change m x.val ∈ range a
    obtain ⟨w,hw⟩ := (show x.val ∈ range f from hx)
    exact ⟨l w, by rw [← r, hw]⟩
  · intro hy
    obtain ⟨x,rfl⟩ := E.surjective y
    obtain ⟨w,hw⟩ := (show m x.val ∈ range a from hy)
    obtain ⟨t,rfl⟩ := l.surjective w
    exact ⟨x,show x.val ∈ range f from ⟨t,m.injective ((r t).trans hw)⟩,rfl⟩
end Cohomology

variable (V : ∀ p q, (Q p q →ₗ[R] A) →ₗ[R] (Q p (q+1) →ₗ[R] A))
  (B : ∀ p q, (Q p q →ₗ[R] A) →ₗ[R] (Q (p+1) q →ₗ[R] A))
  (bc : ∀ p q x, V (p+1) q (B p q x) = B p (q+1) (V p q x))

-- Horizontal maps on vertical cohomology, with degree zero treated as a kernel.
def colZ (p) : ker (V p 0) →ₗ[R] ker (V (p+1) 0) :=
  onZ (B p 0) (fun x hx => by rw [bc, hx, map_zero])

def colH (p q) : H (V p q) (V p (q+1)) →ₗ[R] H (V (p+1) q) (V (p+1) (q+1)) :=
  onH (B p (q+1)) (fun x hx => by rw [bc, hx, map_zero])
    (fun x => ⟨B p q x, bc p q x⟩)

variable (bb : ∀ p q x, B (p+1) q (B p q x) = 0)

include bb in
theorem colZZ (p) : (colZ V B bc (p+1)).comp (colZ V B bc p) = 0 :=
  LinearMap.ext fun x => Subtype.ext (bb p 0 x.val)

include bb in
theorem colHH (p q) : (colH V B bc (p+1) q).comp (colH V B bc p q) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change Submodule.Quotient.mk (p := (range (V (p+2) q)).comap (ker (V (p+2) (q+1))).subtype)
        ⟨B (p+1) (q+1) (B p (q+1) x.val), _⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change B (p+1) (q+1) (B p (q+1) x.val) ∈ range (V (p+2) q)
    rw [bb]
    exact Submodule.zero_mem _

def F (R A : Type u) [CommRing R] [AddCommGroup A] [Module R A]
    (Q : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (Q p q)] [∀ p q, Module R (Q p q)]
    (r n : ℕ) : Submodule R (K R A Q n) where
  carrier := {f | ∀ i : I n, i.1.1 < r → f i = 0}
  add_mem' ha hb i hi := by simp [ha i hi,hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha i hi := by simp [ha i hi]

include rules in
theorem preserves (r n) (f : K R A Q n) (hf : f ∈ F R A Q r n) :
    D n f ∈ F R A Q r (n+1) := by
  rintro ⟨⟨_|p,_|q⟩,hi⟩ lt <;> dsimp at hi lt
  · omega
  · have : q = n := by omega
    subst q
    rw [rules.left, hf _ lt, zero_comp]
  · have : p = n := by omega
    subst p
    rw [rules.bot, hf _ (by dsimp [endI]; omega), zero_comp]
  · rw [rules.mid p q n (by omega), hf _ (by dsimp; omega), hf _ lt, zero_comp, zero_comp,
      smul_zero, add_zero]

-- Evaluation on the first allowed column has kernel the next filtration step.
theorem graded (p q) :
    ∃ E : (F R A Q p (p+q) ⧸ (F R A Q (p+1) (p+q)).comap (F R A Q p (p+q)).subtype)
      ≃ₗ[R] (Q p q →ₗ[R] A), ∀ f : F R A Q p (p+q),
        E (Submodule.Quotient.mk f) = f.val ⟨(p,q),rfl⟩ := by
  let i : I (p+q) := ⟨(p,q),rfl⟩
  let L : F R A Q p (p+q) →ₗ[R] (Q p q →ₗ[R] A) := (proj i).comp (F R A Q p (p+q)).subtype
  have hs : Function.Surjective L := by
    intro y
    refine ⟨⟨Pi.single i y, ?_⟩, Pi.single_eq_same _ _⟩
    intro j hj
    exact Pi.single_eq_of_ne (by intro he; subst j; exact lt_irrefl p hj) _
  have hk : (F R A Q (p+1) (p+q)).comap (F R A Q p (p+q)).subtype = ker L := by
    ext f
    constructor
    · intro hf
      exact (show f.val ∈ F R A Q (p+1) (p+q) from hf) i (Nat.lt_succ_self _)
    · intro hf j hj
      by_cases he : j.1.1 = p
      · have ji : j = i := Subtype.ext (Prod.ext he (by
          change j.1.2 = q
          have := j.2
          omega))
        subst j; exact hf
      exact f.property j (by omega)
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (L.quotKerEquivOfSurjective hs), fun _ => rfl⟩

def bottomEq (hs : ∀ p q, Subsingleton (Q p (q+1))) (n : ℕ) :
    K R A Q n ≃ₗ[R] (Q n 0 →ₗ[R] A) := by
  refine LinearEquiv.ofBijective (proj (endI n)) ⟨?_, fun y => ⟨Pi.single (endI n) y,
    Pi.single_eq_same _ _⟩⟩
  intro f g he
  funext ⟨⟨p,q⟩,hi⟩
  dsimp at hi
  cases q with
  | zero => change p = n at hi; subst p; exact he
  | succ q =>
    letI := hs p q
    exact Subsingleton.elim _ _

section Cone
variable {X Y Z : ℕ → Type u}
  [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
  [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
  [∀ n, AddCommGroup (Z n)] [∀ n, Module R (Z n)]
  (dX : ∀ n, X n →ₗ[R] X (n+1)) (dY : ∀ n, Y n →ₗ[R] Y (n+1))
  (t : ∀ n, Z n →ₗ[R] Z (n+1)) (b : ∀ n, X n →ₗ[R] Y n)
  (r : ∀ n, Z n →ₗ[R] X n) (i : ∀ n, X n →ₗ[R] Z n) (j : ∀ n, Y n →ₗ[R] Z (n+1))

-- In degree n+1 write a total cochain as i x + j y, with y in degree n.
-- The differential on this pair is (dX x, b x - dY y).
structure Cone : Prop where
  square : ∀ n z, t (n+1) (t n z) = 0
  comm : ∀ n x, dY n (b n x) = b (n+1) (dX n x)
  rt : ∀ n z, r (n+1) (t n z) = dX n (r n z)
  ti : ∀ n x, t n (i n x) = i (n+1) (dX n x) + j n (b n x)
  tj : ∀ n y, t (n+1) (j n y) = -j (n+1) (dY n y)
  ri : ∀ n x, r n (i n x) = x
  rj : ∀ n y, r (n+1) (j n y) = 0
  ji : ∀ n, Function.Injective (j n)
  start : ∀ z, i 0 (r 0 z) = z
  split : ∀ n z, ∃ y, z = i (n+1) (r (n+1) z) + j n y

variable (C : Cone dX dY t b r i j)
include C

theorem coneCycle (n) (y : Y n) : t (n+1) (j n y) = 0 ↔ dY n y = 0 := by
  rw [C.tj, neg_eq_zero, map_eq_zero_iff _ (C.ji _)]

-- Subtract a lifted boundary to represent a class in the second column.
theorem coneLift (n) (z : Z (n+1)) (hz : t (n+1) z = 0)
    (hr : r (n+1) z ∈ range (dX n)) :
    ∃ y, dY n y = 0 ∧ j n y - z ∈ range (t n) := by
  obtain ⟨x,hx⟩ := hr
  let w := z - t n (i n x)
  obtain ⟨y,hy⟩ := C.split n w
  have hw : r (n+1) w = 0 := by unfold w; rw [map_sub,C.rt,C.ri,hx,sub_self]
  rw [hw, map_zero, zero_add (j _ _)] at hy
  refine ⟨y, (coneCycle dX dY t b r i j C n y).mp ?_, -i n x, ?_⟩
  · rw [← hy]
    unfold w
    rw [map_sub, hz, C.square, sub_zero]
  · rw [← hy, map_neg]
    unfold w
    abel

set_option maxHeartbeats 1200000 in
theorem coneExact :
    ∃ (r0 : ker (t 0) →ₗ[R] ker (dX 0)) (b0 : ker (dX 0) →ₗ[R] ker (dY 0))
      (j0 : ker (dY 0) →ₗ[R] H (t 0) (t 1))
      (rs : ∀ n, H (t n) (t (n+1)) →ₗ[R] H (dX n) (dX (n+1)))
      (bs : ∀ n, H (dX n) (dX (n+1)) →ₗ[R] H (dY n) (dY (n+1)))
      (js : ∀ n, H (dY n) (dY (n+1)) →ₗ[R] H (t (n+1)) (t (n+2))),
      Function.Injective r0 ∧ range r0 = ker b0 ∧ range b0 = ker j0 ∧
      range j0 = ker (rs 0) ∧ (∀ n, range (rs n) = ker (bs n)) ∧
      (∀ n, range (bs n) = ker (js n)) ∧ (∀ n, range (js n) = ker (rs (n+1))) := by
  have rz : ∀ n z, t n z = 0 → dX n (r n z) = 0 := by
    intro n z hz; rw [← C.rt, hz, map_zero]
  have bz : ∀ n x, dX n x = 0 → dY n (b n x) = 0 := by
    intro n x hx; rw [C.comm, hx, map_zero]
  have jz := fun n y => (coneCycle dX dY t b r i j C n y).mpr
  let r0 := onZ (r 0) (rz 0)
  let b0 := onZ (b 0) (bz 0)
  let j0 := ((range (t 0)).comap (ker (t 1)).subtype).mkQ.comp (onZ (j 0) (jz 0))
  let rs := fun n => onH (r (n+1)) (rz (n+1)) (f := t n)
    (a := dX n) (fun z => ⟨r n z, (C.rt n z).symm⟩)
  let bs := fun n => onH (b (n+1)) (bz (n+1)) (f := dX n)
    (a := dY n) (fun x => ⟨b n x, C.comm n x⟩)
  let js := fun n => onH (j (n+1)) (jz (n+1)) (f := dY n)
    (a := t (n+1)) (fun y => ⟨-j n y, by rw [map_neg, C.tj, neg_neg]⟩)
  refine ⟨r0,b0,j0,rs,bs,js,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y he
    apply Subtype.ext
    rw [← C.start x.val, ← C.start y.val, show r 0 x.val = r 0 y.val from congrArg Subtype.val he]
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      apply Subtype.ext
      change b 0 (r 0 z.val) = 0
      apply C.ji 0
      have he := C.ti 0 (r 0 z.val)
      rw [C.start, rz 0 _ z.property, map_zero, zero_add (j _ _)] at he
      rw [← he, map_zero]; exact z.property
    · intro hx
      have he : b 0 x.val = 0 := congrArg Subtype.val (show b0 x = 0 from hx)
      refine ⟨⟨i 0 x.val, ?_⟩,Subtype.ext (C.ri _ _)⟩
      rw [mem_ker, C.ti, he, show dX 0 x.val = 0 from x.property, map_zero, map_zero, zero_add (0 : Z 1)]
  · ext y
    rw [mem_ker]
    change y ∈ range b0 ↔ Submodule.Quotient.mk (onZ (j 0) (jz 0) y) = (0 : H (t 0) (t 1))
    rw [Submodule.Quotient.mk_eq_zero]
    change y ∈ range b0 ↔ j 0 y.val ∈ range (t 0)
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨i 0 x.val, by rw [C.ti, show dX 0 x.val = 0 from x.property, map_zero, zero_add (j _ _)]; rfl⟩
    · rintro ⟨z,hz⟩
      have he : dX 0 (r 0 z) = 0 := by rw [← C.rt, hz, C.rj]
      refine ⟨⟨r 0 z,he⟩, Subtype.ext (C.ji 0 ?_)⟩
      have ht := C.ti 0 (r 0 z)
      rw [C.start, he, map_zero, zero_add (j _ _)] at ht
      exact ht.symm.trans hz
  · ext z
    constructor
    · rintro ⟨y,rfl⟩
      rw [mem_ker]
      change Submodule.Quotient.mk (p := (range (dX 0)).comap (ker (dX 1)).subtype)
        ⟨r 1 (j 0 y.val),_⟩ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change r 1 (j 0 y.val) ∈ range (dX 0)
      rw [C.rj]; exact Submodule.zero_mem _
    · induction z using Submodule.Quotient.induction_on with
      | _ z =>
        intro hz
        obtain ⟨y,hy,he⟩ := coneLift dX dY t b r i j C 0 z.val z.property
          ((Submodule.Quotient.mk_eq_zero ((range (dX 0)).comap (ker (dX 1)).subtype)
            (x := onZ (r 1) (rz 1) z)).mp hz)
        exact ⟨⟨y,hy⟩, (Submodule.Quotient.eq _).mpr he⟩
  · intro n
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      induction z using Submodule.Quotient.induction_on with
      | _ z =>
        rw [mem_ker]
        change Submodule.Quotient.mk (p := (range (dY n)).comap (ker (dY (n+1))).subtype)
          ⟨b (n+1) (r (n+1) z.val),_⟩ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        obtain ⟨y,hy⟩ := C.split n z.val
        refine show b (n+1) (r (n+1) z.val) ∈ range (dY n) from ⟨y, C.ji _ ?_⟩
        have ht := congrArg (t (n+1)) hy
        rw [map_add, C.ti, C.tj, rz _ _ z.property, map_zero, zero_add (j _ _),
          show t (n+1) z.val = 0 from z.property, ← sub_eq_add_neg] at ht
        exact (sub_eq_zero.mp ht.symm).symm
    · induction x using Submodule.Quotient.induction_on with
      | _ x =>
        intro hx
        obtain ⟨y,hy⟩ : b (n+1) x.val ∈ range (dY n) :=
          (Submodule.Quotient.mk_eq_zero ((range (dY n)).comap (ker (dY (n+1))).subtype)
            (x := onZ (b (n+1)) (bz (n+1)) x)).mp hx
        have hz : t (n+1) (i (n+1) x.val + j n y) = 0 := by
          rw [map_add,C.ti,C.tj,hy,show dX (n+1) x.val = 0 from x.property,
            map_zero,zero_add (j _ _),add_neg_cancel]
        refine ⟨Submodule.Quotient.mk ⟨_,hz⟩,congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
        change r (n+1) (i (n+1) x.val + j n y) = x.val
        rw [map_add,C.ri,C.rj,add_zero]
  · intro n
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        rw [mem_ker]
        change Submodule.Quotient.mk (p := (range (t (n+1))).comap (ker (t (n+2))).subtype)
          ⟨j (n+1) (b (n+1) x.val),_⟩ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact show j (n+1) (b (n+1) x.val) ∈ range (t (n+1)) from
          ⟨i (n+1) x.val, by rw [C.ti, show dX (n+1) x.val = 0 from x.property,
            map_zero,zero_add (j _ _)]⟩
    · induction y using Submodule.Quotient.induction_on with
      | _ y =>
        intro hy
        obtain ⟨z,hz⟩ : j (n+1) y.val ∈ range (t (n+1)) :=
          (Submodule.Quotient.mk_eq_zero ((range (t (n+1))).comap (ker (t (n+2))).subtype)
            (x := onZ (j (n+1)) (jz (n+1)) y)).mp hy
        have he : dX (n+1) (r (n+1) z) = 0 := by rw [← C.rt,hz,C.rj]
        obtain ⟨w,hw⟩ := C.split n z
        refine ⟨Submodule.Quotient.mk ⟨_,he⟩, (Submodule.Quotient.eq _).mpr ?_⟩
        refine show b (n+1) (r (n+1) z) - y.val ∈ range (dY n) from ⟨w,C.ji _ ?_⟩
        have ht := congrArg (t (n+1)) hw
        rw [hz,map_add,C.ti,C.tj,he,map_zero,zero_add (j _ _),← sub_eq_add_neg] at ht
        rw [map_sub,ht]
        abel
  · intro n
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        rw [mem_ker]
        change Submodule.Quotient.mk (p := (range (dX (n+1))).comap (ker (dX (n+2))).subtype)
          ⟨r (n+2) (j (n+1) y.val),_⟩ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change r (n+2) (j (n+1) y.val) ∈ range (dX (n+1))
        rw [C.rj]; exact Submodule.zero_mem _
    · induction z using Submodule.Quotient.induction_on with
      | _ z =>
        intro hz
        obtain ⟨y,hy,he⟩ := coneLift dX dY t b r i j C (n+1) z.val z.property
          ((Submodule.Quotient.mk_eq_zero ((range (dX (n+1))).comap (ker (dX (n+2))).subtype)
            (x := onZ (r (n+2)) (rz (n+2)) z)).mp hz)
        exact ⟨Submodule.Quotient.mk ⟨y,hy⟩, (Submodule.Quotient.eq _).mpr he⟩
end Cone

-- Realize the cone using evaluation and extension by zero on the two columns.
abbrev take0 (n : ℕ) : K R A Q n →ₗ[R] (Q 0 n →ₗ[R] A) := proj (fstI n)
abbrev take1 (n : ℕ) : K R A Q (n+1) →ₗ[R] (Q 1 n →ₗ[R] A) := proj (sndI n)
abbrev put0 (n : ℕ) : (Q 0 n →ₗ[R] A) →ₗ[R] K R A Q n :=
  single R (fun i : I n => Q i.1.1 i.1.2 →ₗ[R] A) (fstI n)
abbrev put1 (n : ℕ) : (Q 1 n →ₗ[R] A) →ₗ[R] K R A Q (n+1) :=
  single R (fun i : I (n+1) => Q i.1.1 i.1.2 →ₗ[R] A) (sndI n)

theorem take00 (n) (x : Q 0 n →ₗ[R] A) :
    take0 n (put0 (Q := Q) n x) = x := Pi.single_eq_same _ _
theorem take11 (n) (y : Q 1 n →ₗ[R] A) :
    take1 n (put1 (Q := Q) n y) = y := Pi.single_eq_same _ _
theorem take01 (n) (y : Q 1 n →ₗ[R] A) :
    take0 (n+1) (put1 (Q := Q) n y) = 0 := by
  simp [take0,take1,put0,put1,fstI,sndI,Pi.single_apply]
theorem take10 (n) (x : Q 0 (n+1) →ₗ[R] A) :
    take1 n (put0 (Q := Q) (n+1) x) = 0 := by
  simp [take0,take1,put0,put1,fstI,sndI,Pi.single_apply]

variable (hs : ∀ p q, 2 ≤ p → Subsingleton (Q p q))

include hs in
theorem twoExt (n) {x y : K R A Q (n+1)}
    (hx : take0 (n+1) x = take0 (n+1) y) (hy : take1 n x = take1 n y) : x = y := by
  funext ⟨⟨p,q⟩,hi⟩
  dsimp at hi
  rcases p with _|_|p
  · have : q = n+1 := by omega
    subst q; exact hx
  · have : q = n := by omega
    subst q; exact hy
  · letI := hs (p+2) q (by omega)
    exact Subsingleton.elim _ _

include rules in
theorem leftVal (n) (z : K R A Q n) :
    take0 (n+1) (D n z) = (take0 n z).comp (v 0 n) := rules.left n z

include rules in
theorem rightVal (n) (z : K R A Q (n+1)) :
    take1 (n+1) (D (n+1) z) =
    (take0 (n+1) z).comp (h 0 (n+1)) - (take1 n z).comp (v 1 n) := by
  have he := rules.mid 0 n (n+1) (by omega) z
  rw [pow_one, neg_one_smul, ← sub_eq_add_neg] at he
  exact he

include rules hs in
theorem twoCone (sq : ∀ n, (D (n+1)).comp (D n) = 0)
    (comm : ∀ p q, (h p q).comp (v (p+1) q) = (v p q).comp (h p (q+1))) :
    Cone (fun n => lcomp R A (v 0 n)) (fun n => lcomp R A (v 1 n)) D
      (fun n => lcomp R A (h 0 n)) take0 put0 put1 := by
  constructor
  · intro n z
    exact DFunLike.congr_fun (sq n) z
  · intro n x
    exact congrArg x.comp (comm 0 n)
  · exact leftVal h v D rules
  · intro n x
    apply twoExt hs n
    · rw [leftVal h v D rules, take00, map_add, take00, take01, add_zero]
      rfl
    · rw [map_add, take10, take11, zero_add (lcomp R A _ _)]
      cases n with
      | zero =>
        exact (rules.bot 0 _).trans (congrArg (fun f => f.comp (h 0 0)) (take00 (Q := Q) 0 x))
      | succ n =>
        rw [rightVal h v D rules, take00, take10, zero_comp, sub_zero]; rfl
  · intro n y
    apply twoExt hs (n+1)
    · rw [leftVal h v D rules, take01, zero_comp, map_neg, take01, neg_zero]
    · rw [rightVal h v D rules, take01, take11, zero_comp, zero_sub, map_neg, take11]; rfl
  · exact take00
  · exact take01
  · intro n
    exact Function.LeftInverse.injective (g := take1 n) (take11 n)
  · intro z
    funext ⟨⟨p,q⟩,hi⟩
    dsimp at hi
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hi
    exact take00 (Q := Q) 0 (take0 0 z)
  · intro n z
    refine ⟨take1 n z,twoExt hs n ?_ ?_⟩
    · rw [map_add,take00,take01,add_zero]
    · rw [map_add,take10,take11,zero_add (take1 _ _)]

end DiagonalResolution
open DiagonalResolution LinearMap

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_379190.main := by
  intro R _ M A _ _ _ _ P _ _ d e es ex0 ex Q _ _ hp h v a sur av ve hh vv hv ah
  intro T' aug V B D filt coh H0 HS Z0 ZS DH E0 ES
  have rules : Rules h v D := by
    constructor
    · intro n f
      change (-1 : R)^0 • V 0 n (f (fstI n)) = V 0 n (f (fstI n))
      rw [pow_zero, one_smul]
    · intro n f; rfl
    · intro p q n he f; rfl
  have sq := DD h v hh vv hv D rules
  have bc : ∀ p q x, V (p+1) q (B p q x) = B p (q+1) (V p q x) :=
    fun p q x => congrArg x.comp (hv p q)
  have bb : ∀ p q x, B (p+1) q (B p q x) = 0 := by
    intro p q x
    change x.comp ((h p q).comp (h (p+1) q)) = 0
    rw [hh, comp_zero]
  refine ⟨projTot hp, ?_, ?_, exactT d h v a hh vv hv av ve ah sur ex, sq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, graded, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨p,rfl⟩ := es m
    obtain ⟨x,rfl⟩ := sur 0 p
    refine ⟨Pi.single (last 0) x, ?_⟩
    exact congrArg (fun z => e (a 0 z)) (Pi.single_eq_same
      (M := fun i : I 0 => Q i.1.1 i.1.2) (last 0) x)
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      change a 0 (T h v 0 y (last 0)) ∈ ker e
      rw [edge d h v a av ah, ← ex0]
      exact mem_range_self _ _
    · intro hx
      apply boundary d h v a hh vv hv av ve ah sur x
      · intro m he; omega
      rw [ex0]; exact hx
  · intro n
    refine ⟨pairD n, fun f x => ?_⟩
    rw [pairVal]
    exact ((idx n).sum_comp (fun i => f i (x i))).symm
  · refine ⟨equivZ (D 0) (DH 0) (pairD 0) ?_⟩
    intro x
    change (pairD 0 x).comp (T h v 0) = 0 ↔ _
    rw [← pairComm h v D rules, map_eq_zero_iff _ (LinearEquiv.injective _)]
  · intro n
    exact equivH (D n) (D (n+1)) (DH n) (DH (n+1))
      (pairD n) (pairD (n+1)) (pairD (n+2))
      (pairComm h v D rules n) (pairComm h v D rules (n+1))
  · intro r n x hx i hi
    exact hx i (by omega)
  · intro n
    apply eq_top_iff.mpr
    intro f _ i hi
    omega
  · intro n
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    exact funext fun i => hf i (by have := i.2; omega)
  · intro r n y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact preserves h v D rules r n x hx
  · exact ⟨colZ V B bc, colH V B bc, colZZ V B bc bb, colHH V B bc bb,
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro hs
    have botcomm : ∀ n x, bottomEq (R := R) (A := A) hs (n+1) (D n x) =
        B n 0 (bottomEq hs n x) := rules.bot
    refine ⟨?_, ⟨equivZ (D 0) (B 0 0) (bottomEq hs 0) ?_, fun _ => rfl⟩, ?_⟩
    · intro p q
      letI := hs p q
      infer_instance
    · intro x
      rw [← botcomm, map_eq_zero_iff _ (LinearEquiv.injective _)]
    · intro n
      exact equivH (D n) (D (n+1)) (B n 0) (B (n+1) 0)
        (bottomEq hs n) (bottomEq hs (n+1)) (bottomEq hs (n+2))
        (botcomm n) (botcomm (n+1))
  · intro hs
    exact coneExact (V 0) (V 1) D (B 0) take0 put0 put1 (twoCone h v D rules hs sq hv)

