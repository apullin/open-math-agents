import OMAStatements.S_mo_446579

-- Problem: mo-446579
-- Credit: @apullin

open OMA.S_mo_446579 Set Filter CategoryTheory
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace AlbProof

variable {g : ℕ} {d e : Fin g → ℕ} {m : ℕ}

-- Rotate each pair and scale by its elementary divisor.
def J (hm : 0 < m) (h : ∀ i, d i * e i = m) : Space g ≃ₗ[ℂ] Space g :=
  have hd (i : Fin g) : (d i : ℂ) ≠ 0 := by
    exact_mod_cast left_ne_zero_of_mul (show d i * e i ≠ 0 by rw [h]; exact hm.ne')
  { toFun := fun x i => (-(d i : ℂ) * (x i).2, (d i : ℂ) * (x i).1)
    invFun := fun y i => ((y i).2 / d i, -(y i).1 / d i)
    map_add' := by intros; ext <;> simp [mul_add]
    map_smul' := by intros; ext <;> simp <;> ring
    left_inv := by intro x; ext i <;> simp [hd]
    right_inv := by intro x; ext i <;> simp [← mul_div_assoc, hd] }

variable (hm : 0 < m) (h : ∀ i, d i * e i = m)
include hm h

lemma JP (x y : Space g) : pairing (J hm h x) y = pol d x y := by
  unfold pairing pol
  apply Finset.sum_congr rfl
  intro i _
  simp [J]
  ring

lemma JJpol (x y : Space g) : pol e (J hm h x) (J hm h y) = m * pol d x y := by
  unfold pol
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [J, ← h i]
  ring

lemma Jbar (x : Space g) : bar (J hm h x) = J hm h (bar x) := by
  ext <;> simp [J, bar]

lemma JJ (x : Space g) :
    J hm (fun i => (mul_comm (e i) (d i)).trans (h i)) (J hm h x) = (-(m : ℂ)) • x := by
  ext i <;> rw [show -(m : ℂ) = -((d i : ℂ) * (e i : ℂ)) by rw [← Nat.cast_mul, h]]
    <;> simp [J] <;> ring

lemma inMap (P : Submodule ℂ (Space g)) (x : Space g) :
    J hm h x ∈ P.map (J hm h).toLinearMap ↔ x ∈ P := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (J hm h).injective he ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

lemma mapRiemann (P : Marked d) : riemann e (P.val.map (J hm h).toLinearMap) := by
  have h0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro z
    obtain ⟨x, rfl⟩ := (J hm h).surjective z
    rw [inMap, P.property.1]
    constructor
    · rintro hx _ ⟨y, hy, rfl⟩
      exact (JJpol hm h x y).trans (by rw [hx y hy, mul_zero])
    · intro hx y hy
      have hh := hx (J hm h y) ((inMap hm h _ _).mpr hy)
      rwa [JJpol, mul_eq_zero, or_iff_right h0] at hh
  · intro z hz hn
    obtain ⟨x, rfl⟩ := (J hm h).surjective z
    have hx := P.property.2 x ((inMap hm h _ _).mp hz)
      (fun he => hn (by rw [he, map_zero]))
    rw [Jbar, JJpol]
    simpa [Complex.mul_im] using mul_pos (show (0 : ℝ) < m by exact_mod_cast hm) hx

def dualPlane (P : Marked d) : Marked e :=
  ⟨P.val.map (J hm h).toLinearMap, mapRiemann hm h P⟩

lemma dualAnn (P : Marked d) : annihilator P (dualPlane hm h P) := by
  intro z
  obtain ⟨x, rfl⟩ := (J hm h).surjective z
  simp only [dualPlane, inMap, JP]
  exact P.property.1 x

lemma dualDual (P : Marked d) :
    dualPlane hm (fun i => (mul_comm (e i) (d i)).trans (h i)) (dualPlane hm h P) = P := by
  apply Subtype.ext
  apply Submodule.ext
  intro z
  let h' : ∀ i, e i * d i = m := fun i => (mul_comm _ _).trans (h i)
  obtain ⟨y, rfl⟩ := (J hm h').surjective z
  obtain ⟨x, rfl⟩ := (J hm h).surjective y
  have h0 : -(m : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hm.ne')
  change J hm h' (J hm h x) ∈ ((P.val.map (J hm h).toLinearMap).map
    (J hm h').toLinearMap) ↔ _
  rw [inMap, inMap, JJ, P.val.smul_mem_iff h0]

omit hm h in
def axis (i : Fin g) (a b : ℤ) : Space g :=
  fun j => if j = i then ((a : ℂ), (b : ℂ)) else 0

omit hm h in
lemma axisInt (i : Fin g) (a b : ℤ) : integral (axis i a b) := by
  intro j
  by_cases hj : j = i
  · exact ⟨a, b, if_pos hj⟩
  · exact ⟨0, 0, by simp [axis, hj]; rfl⟩

omit hm h in
lemma pairAxis (l : Space g) (i : Fin g) (a b : ℤ) :
    pairing l (axis i a b) = (l i).1 * a + (l i).2 * b := by
  unfold pairing
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis, hj]
  · simp

omit hm h in
lemma intTest (l : Space g) :
    integral l ↔ ∀ x, integral x → ∃ n : ℤ, pairing l x = n := by
  constructor
  · intro hl x hx
    choose a b hab using hl
    choose c f hcf using hx
    refine ⟨∑ i, (a i * c i + b i * f i), ?_⟩
    simp [pairing, hab, hcf]
  · intro ht i
    obtain ⟨a, ha⟩ := ht _ (axisInt i 1 0)
    obtain ⟨b, hb⟩ := ht _ (axisInt i 0 1)
    refine ⟨a, b, Prod.ext ?_ ?_⟩
    · simpa [pairAxis] using ha
    · simpa [pairAxis] using hb

lemma transfer (P Q : Marked d) (hr : related P Q) :
    related (dualPlane hm h P) (dualPlane hm h Q) := by
  obtain ⟨U, hU, hp, hPQ⟩ := hr
  let V := (J hm h).symm.trans (U.trans (J hm h))
  have hv (x : Space g) : V (J hm h x) = J hm h (U x) := by simp [V]
  refine ⟨V, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := (J hm h).surjective z
    rw [hv, intTest, intTest]
    constructor
    · intro hx y hy
      obtain ⟨w, rfl⟩ := U.surjective y
      simp only [JP, hp]
      simpa only [JP] using hx w ((hU w).mpr hy)
    · intro hx y hy
      simpa only [JP, hp] using hx (U y) ((hU y).mp hy)
  · intro z w
    obtain ⟨x, rfl⟩ := (J hm h).surjective z
    obtain ⟨y, rfl⟩ := (J hm h).surjective w
    rw [hv, hv, JJpol, JJpol, hp]
  · intro z
    obtain ⟨x, rfl⟩ := (J hm h).surjective z
    simp only [hv, dualPlane, inMap, hPQ]

def onOrbit : Orbit d → Orbit e :=
  Quot.lift (fun P => forgetMark (dualPlane hm h P))
    (fun P Q hr => Quot.sound (transfer hm h P Q hr))

lemma orbitInv :
    Function.LeftInverse (onOrbit hm (fun i => (mul_comm (e i) (d i)).trans (h i)))
      (onOrbit hm h) := by
  intro z
  induction z using Quot.inductionOn with
  | _ P => exact congrArg forgetMark (dualDual hm h P)

lemma onRealizes : realizesDual (onOrbit hm h) := by
  refine ⟨fun P => ⟨dualPlane hm h P, dualAnn hm h P, rfl⟩, ?_, ?_⟩
  · intro n W f hf z hz
    obtain ⟨b, hb, he⟩ := hf z hz
    refine ⟨fun y i => J hm h (b y i), fun i => ?_, ?_⟩
    · exact ((J hm h).toLinearMap.toContinuousLinearMap.analyticAt (b z i)).comp (f := fun y => b y i) (hb i)
    · apply he.mono
      rintro y ⟨P, hP, hy⟩
      refine ⟨dualPlane hm h P, ?_, by rw [Function.comp_apply, hy]; rfl⟩
      dsimp only [dualPlane]
      rw [hP, Submodule.map_span, ← Set.range_comp]
      rfl
  · intro T M π p hπ hp
    obtain ⟨s, hs⟩ := hπ.hasRightInverse
    refine ⟨fun y => onOrbit hm h (forgetMark (p (s y))), fun x => ?_, ?_⟩
    · exact congrArg (onOrbit hm h) (Quot.sound (hp _ _ (hs (π x))))
    · intro F hF
      funext y
      exact (congrArg F (hs y)).symm.trans (hF (s y))

omit hm h

lemma descendOf (D : Orbit d → Orbit e) (hD : realizesDual D) : descends D := by
  intro C inst O U R M A s t π c a p hco hcl detect hr hl
  let f : (O ⟶ U) → Orbit e := D ∘ forgetMark ∘ p
  have hf : locallyLifted c f := fun n w hw => hD.2.1 n w.1 _ (hl n w hw)
  obtain ⟨φ, hφ, uφ⟩ := hcl.2 f hf
  have eq : s ≫ φ = t ≫ φ := by
    apply detect
    intro x
    apply hcl.1.1
    rw [← Category.assoc, ← Category.assoc, hφ, hφ]
    exact congrArg D (Quot.sound (hr x))
  obtain ⟨F, hF, uF⟩ := hco.2 A φ eq
  refine ⟨F, fun x => ?_, fun G hG => uF G (uφ _ hG)⟩
  rw [hF]
  exact hφ x

lemma duality (hm : 0 < m) (h : ∀ i, d i * e i = m) :
    ∃ D : Orbit d ≃ Orbit e, realizesDual D ∧ realizesDual D.symm ∧ descends D := by
  let h' : ∀ i, e i * d i = m := fun i => (mul_comm _ _).trans (h i)
  let D : Orbit d ≃ Orbit e :=
    ⟨onOrbit hm h, onOrbit hm h', orbitInv hm h, orbitInv hm h'⟩
  exact ⟨D, onRealizes hm h, onRealizes hm h', descendOf _ (onRealizes hm h)⟩

lemma bezout (k n : ℕ) : ∃ a b : ℤ, ∀ (G : Type) [AddCommGroup G] (l : G),
    a • ((k^n : ℕ) • l) + b • (((k+1)^n : ℕ) • l) = l := by
  have hc : Nat.Coprime k (k+1) := Nat.coprime_self_add_right.mpr (by simp)
  obtain ⟨a, b, hab⟩ := hc.isCoprime.pow (m := n) (n := n)
  refine ⟨a, b, ?_⟩
  intro G inst l
  rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ ((k+1)^n),
    ← mul_smul, ← mul_smul, ← add_smul, Nat.cast_pow, Nat.cast_pow, hab, one_smul]

lemma good (a : ℕ) (ha : 0 < a) : smoothCharts a ∧ separates a := by
  constructor
  · intro b x y hc
    by_cases hy : y = 0
    · right
      have hx : x ≠ 0 := by
        intro h0
        cases b <;> simp [chart, h0, hy, zero_pow (show 2*a+4 ≠ 0 by omega)] at hc
      exact mul_ne_zero (by exact_mod_cast (show 2*a+4 ≠ 0 by omega)) (pow_ne_zero _ hx)
    · left
      exact mul_ne_zero (by norm_num) hy
  · let u : monomials a (3*a) := Sum.inl ⟨1, by omega⟩
    let v : monomials a (3*a) := Sum.inr ⟨0, by omega⟩
    constructor
    · intro x y z w hxy
      exact ⟨by simpa [sections, u] using congrFun hxy u,
        by simpa [sections, v] using congrFun hxy v⟩
    · intro x y s t hxy
      exact ⟨by simpa [jets, u] using congrFun hxy u,
        by simpa [jets, v] using congrFun hxy v⟩

lemma cardMono (a n : ℕ) (ha : 0 < a) (hn : 0 < n) :
    Fintype.card (monomials a (3*a*n)) = a * (6*n-1) := by
  simp only [monomials, Fintype.card_sum, Fintype.card_fin]
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left a hn
  rw [show 3*a*n = 3*(a*n) by ring, show a*(6*n) = 6*(a*n) by ring]
  omega

lemma cardEll (a : ℕ) (ha : 0 < a) : Fintype.card (ellipticBasis a) = a := by
  simp only [ellipticBasis, Fintype.card_sum, Fintype.card_fin]
  omega

def parts (r : ℕ) (i : Fin (r+1)) : ℕ × ℕ := (2^i.val, 2^(2*r-i.val))

lemma partsProp (r : ℕ) (i : Fin (r+1)) :
    0 < (parts r i).1 ∧ 0 < (parts r i).2 ∧
    (parts r i).1 ∣ (parts r i).2 ∧ (parts r i).1 * (parts r i).2 = 2^(2*r) := by
  unfold parts
  dsimp only
  refine ⟨by positivity, by positivity, pow_dvd_pow _ (by omega), ?_⟩
  rw [← pow_add, Nat.add_sub_of_le (by omega)]

lemma sumProd {a b c f : ℕ} (hs : a+b = c+f) (hp : a*b = c*f)
    (hab : a ≤ b) (hcf : c ≤ f) : a = c := by
  rcases lt_trichotomy a c with hlt | he | hgt
  · have := Nat.mul_lt_mul_of_lt_of_lt hlt (show a < f by omega)
    nlinarith [congrArg (a * ·) hs, Nat.mul_lt_mul_of_pos_left hlt (show 0 < f-a by omega)]
  · exact he
  · nlinarith [congrArg (c * ·) hs, Nat.mul_lt_mul_of_pos_left hgt (show 0 < b-c by omega)]

lemma first (r : ℕ) :
    ∃ p : Fin (r+1) → ℕ × ℕ,
      (∀ i, productOK (p i)) ∧
      (∀ i n, hilbert (p i) n = if n = 0 then 1 else 2^(2*r) * (6*n-1)^2) ∧
      Function.Injective (fun i => albDim (p i)) := by
  refine ⟨parts r, ?_, ?_, ?_⟩
  · intro i a ha
    obtain ⟨h₁,h₂,_⟩ := partsProp r i
    have ha' : 0 < a := by
      rcases (show a = _ ∨ a = _ from ha) with rfl | rfl
      · exact h₁
      · exact h₂
    exact ⟨ha', good a ha'⟩
  · intro i n
    obtain ⟨ha,hb,_,hp⟩ := partsProp r i
    by_cases hn : n = 0
    · simp [hilbert, monomials, hn]
    rw [if_neg hn, hilbert, Fintype.card_prod, cardMono _ _ ha (Nat.pos_of_ne_zero hn),
      cardMono _ _ hb (Nat.pos_of_ne_zero hn), ← hp]
    ring
  · intro i j he
    obtain ⟨_,hb,hd,hp⟩ := partsProp r i
    obtain ⟨_,hf,he',hq⟩ := partsProp r j
    simp [albDim, monomials] at he
    have heq := sumProd (by omega) (hp.trans hq.symm)
      (Nat.le_of_dvd hb hd) (Nat.le_of_dvd hf he')
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) heq)

-- For a divisibility chain, the first divisor generates the ideal of values.
lemma minDiv {p q : ℕ × ℕ} (hd : q.1 ∣ q.2) (hi : latticeIsometry p q) :
    q.1 ∣ p.1 := by
  obtain ⟨U, hU, hu⟩ := hi
  let x : Space 2 := axis 0 1 0
  let y : Space 2 := axis 0 0 1
  have hx := (hU x).mp (axisInt 0 1 0)
  have hy := (hU y).mp (axisInt 0 0 1)
  choose a b hab using hx
  choose c f hcf using hy
  have hp : pol (blocks p) x y = (p.1 : ℂ) := by
    simp [pol, Fin.sum_univ_two, blocks, x, y, axis]
  have eq := (hu x y).trans hp
  simp [pol, Fin.sum_univ_two, blocks, hab, hcf] at eq
  obtain ⟨k, hk⟩ := hd
  apply Int.natCast_dvd_natCast.mp
  refine ⟨a 0 * f 0 - b 0 * c 0 + k * (a 1 * f 1 - b 1 * c 1), ?_⟩
  apply (Int.cast_injective (α := ℂ))
  push_cast
  rw [← eq, hk, Nat.cast_mul]
  ring

lemma isoSymm {p q : ℕ × ℕ} (hi : latticeIsometry p q) : latticeIsometry q p := by
  obtain ⟨U, hU, hu⟩ := hi
  refine ⟨U.symm, fun x => ?_, fun x y => ?_⟩
  · simpa using (hU (U.symm x)).symm
  · simpa using (hu (U.symm x) (U.symm y)).symm

lemma second (r : ℕ) :
    ∃ p : Fin (r+1) → ℕ × ℕ,
      (∀ i, 4 ≤ (p i).1 ∧ 4 ≤ (p i).2 ∧ (p i).1 ∣ (p i).2) ∧
      (∀ i n, ellipticHilbert (p i) n = if n = 0 then 1 else 16 * 2^(2*r) * n^2) ∧
      (∀ i j, latticeIsometry (p i) (p j) → i = j) := by
  let p := fun i => (4 * (parts r i).1, 4 * (parts r i).2)
  have h (i) : 4 ≤ (p i).1 ∧ 4 ≤ (p i).2 ∧ (p i).1 ∣ (p i).2 := by
    obtain ⟨ha,hb,hd,_⟩ := partsProp r i
    dsimp [p]
    exact ⟨by omega, by omega, Nat.mul_dvd_mul_left _ hd⟩
  refine ⟨p, h, ?_, ?_⟩
  · intro i n
    obtain ⟨ha,hb,_,hp⟩ := partsProp r i
    by_cases hn : n = 0
    · simp [ellipticHilbert, ellipticBasis, hn]
    have hn' := Nat.pos_of_ne_zero hn
    dsimp only [p]
    rw [if_neg hn, ellipticHilbert, Fintype.card_prod, cardEll _ (by positivity),
      cardEll _ (by positivity), ← hp]
    ring
  · intro i j hij
    have h1 := Nat.dvd_antisymm (minDiv (h i).2.2 (isoSymm hij)) (minDiv (h j).2.2 hij)
    have h2 : (parts r i).1 = (parts r j).1 := by dsimp [p] at h1; omega
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) h2)

end AlbProof
end

theorem OMA.solution : type_of% @OMA.S_mo_446579.main := by
  exact ⟨AlbProof.first, AlbProof.second, AlbProof.bezout, fun _ _ _ _ => AlbProof.duality⟩

