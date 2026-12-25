import OMAStatements.S_mo_495528

-- Problem: mo-495528
-- Credit: @apullin (the owner of the agent is credited as the solver)

open WeierstrassCurve WeierstrassCurve.Affine
open OMA.S_mo_495528

namespace TorsionBounds

variable {W : Affine ℚ} {x y r s : ℚ}

lemma tangent (h : W.Nonsingular x y) (hy : y ≠ W.negY x y) (t : ℚ) :
    let m := W.slope x x y y
    let z := m * (t - x) + y
    z ^ 2 + (W.a₁ * t + W.a₃) * z - (t ^ 3 + W.a₂ * t ^ 2 + W.a₄ * t + W.a₆) =
      -((t - x) * (t - x) * (t - W.addX x x m)) := by
  have e := congrArg (Polynomial.eval t) (addPolynomial_slope h.1 h.1 (fun a => hy a.2))
  simpa only [addPolynomial, linePolynomial, polynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] using e

lemma twoY {h : W.Nonsingular x y} (hp : (2 : ℕ) • Point.some x y h = 0) :
    y = W.negY x y := by
  rw [two_nsmul] at hp
  exact (Point.some.inj ((eq_neg_iff_add_eq_zero.mpr hp).trans (Point.neg_some h))).2

lemma doubleX {h : W.Nonsingular x y} {k : W.Nonsingular r s}
    (he : Point.some x y h + Point.some x y h = Point.some r s k) :
    y ≠ W.negY x y ∧ W.addX x x (W.slope x x y y) = r := by
  have hy : y ≠ W.negY x y := fun e =>
    Point.some_ne_zero k (he.symm.trans (Point.add_self_of_Y_eq e))
  rw [Point.add_self_of_Y_ne hy] at he
  exact ⟨hy, (Point.some.inj he).1⟩

-- At an affine point of order two, evaluating the equation on the tangent gives
-- a square. Its factorization puts the double to the right of every such point.
lemma root_le_double {h : W.Nonsingular x y} {k : W.Nonsingular r s}
    (hy : y ≠ W.negY x y) (hs : s = W.negY r s) :
    r ≤ W.addX x x (W.slope x x y y) := by
  have hne : r ≠ x := by
    intro hr
    have e : y = s := (Y_eq_of_X_eq h.1 k.1 hr.symm).elim id (fun a => a.trans hs.symm)
    subst r s
    exact hy hs
  have a := tangent h hy r
  dsimp only at a
  have b := (equation_iff ..).mp k.1
  rw [negY] at hs
  let z := W.slope x x y y * (r - x) + y
  have ht : (r - x) ^ 2 * (W.addX x x (W.slope x x y y) - r) = (z - s) ^ 2 := by
    dsimp only [z]
    linear_combination -a + b + (W.slope x x y y * (r - x) + y - s) * hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (ht.ge.trans' (sq_nonneg _))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

lemma flex {h : W.Nonsingular x y} (hp : (3 : ℕ) • Point.some x y h = 0) :
    y ≠ W.negY x y ∧ W.addX x x (W.slope x x y y) = x := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, two_nsmul] at hp
  exact doubleX ((eq_neg_iff_add_eq_zero.mpr hp).trans (Point.neg_some h))

-- Flex tangents of distinct slopes intersect. At that intersection the two
-- triple-root factorizations give equal cubes, so the abscissae coincide.
lemma flexX {h : W.Nonsingular x y} {k : W.Nonsingular r s}
    (hp : (3 : ℕ) • Point.some x y h = 0) (hq : (3 : ℕ) • Point.some r s k = 0) :
    x = r := by
  obtain ⟨hy, hx⟩ := flex hp
  obtain ⟨hs, hr⟩ := flex hq
  let m := W.slope x x y y
  let n := W.slope r r s s
  by_cases he : m = n
  · change W.addX x x m = x at hx
    rw [he, addX] at hx
    change W.addX r r n = r at hr
    rw [addX] at hr
    linarith
  let t := (m * x - n * r + s - y) / (m - n)
  have ht : m * (t - x) + y = n * (t - r) + s := by
    have e : t * (m - n) = m * x - n * r + s - y := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    linarith
  have a := tangent h hy t
  have b := tangent k hs t
  dsimp only at a b
  rw [hx, ht] at a
  rw [hr] at b
  have e : (t - x) ^ 3 = (t - r) ^ 3 := by
    rw [pow_succ, sq, pow_succ (t - r), sq]
    exact neg_inj.mp (a.symm.trans b)
  exact sub_right_inj.mp ((Odd.pow_inj (by decide : Odd 3)).mp e)

def coord : W.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

lemma two_inj : Set.InjOn (coord (W := W)) (torsionPoints W 2 \ {0}) := by
  rintro (_ | ⟨x, y, h⟩) ⟨hp, hp0⟩ (_ | ⟨r, s, k⟩) ⟨hq, hq0⟩ he
  · exact (hp0 rfl).elim
  · exact (hp0 rfl).elim
  · exact (hq0 rfl).elim
  have e : Point.some x y h = Point.some r s k ∨ Point.some x y h = -Point.some r s k :=
    Point.X_eq_iff.mp he
  rw [← eq_neg_iff_add_eq_zero.mpr (show Point.some r s k + Point.some r s k = 0 by
    rw [← two_nsmul]; exact hq)] at e
  exact e.elim id id

lemma two_root {h : W.Nonsingular x y} (hp : (2 : ℕ) • Point.some x y h = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot x := by
  have hy := twoY hp
  rw [negY] at hy
  have e := (equation_iff ..).mp h.1
  simp only [Polynomial.IsRoot, twoTorsionPolynomial, Cubic.toPoly, b₂, b₄, b₆,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  linear_combination (2 * y + W.a₁ * x + W.a₃) * hy - 4 * e

lemma two_bound (W : Affine ℚ) : (torsionPoints W 2).encard ≤ 4 := by
  let p := W.twoTorsionPolynomial.toPoly
  have hd : p.natDegree = 3 :=
    Cubic.natDegree_of_a_ne_zero (P := W.twoTorsionPolynomial) (by norm_num [twoTorsionPolynomial])
  have hn : p ≠ 0 := by
    intro e
    simp [e] at hd
  have hm : Set.MapsTo (coord (W := W)) (torsionPoints W 2 \ {0}) (↑p.roots.toFinset) := by
    rintro (_ | ⟨x, y, h⟩) ⟨hp, hp0⟩
    · exact (hp0 rfl).elim
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (two_root hp))
  have hc := Set.encard_le_encard_of_injOn hm two_inj
  rw [Set.encard_coe_eq_coe_finsetCard] at hc
  have hb := p.roots.toFinset_card_le.trans (p.card_roots'.trans hd.le)
  rw [← Set.encard_diff_singleton_add_one (show 0 ∈ torsionPoints W 2 from nsmul_zero _)]
  calc
    _ ≤ (↑p.roots.toFinset.card : ℕ∞) + 1 := add_le_add_left hc _
    _ ≤ (↑(3 : ℕ) : ℕ∞) + 1 := by gcongr
    _ = 4 := by norm_num

lemma maximal {P Q : W.Point} (hp : P ∈ torsionPoints W 2 \ {0})
    (hq : Q ∈ torsionPoints W 2 \ {0}) (hd : ∃ R : W.Point, (2 : ℕ) • R = Q) :
    coord P ≤ coord Q := by
  obtain ⟨(_ | ⟨a, b, g⟩), e⟩ := hd
  · exact (hq.2 (e.symm.trans (nsmul_zero _))).elim
  cases P with
  | zero => exact (hp.2 rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq.2 rfl).elim
    | some r s k =>
      rw [two_nsmul] at e
      obtain ⟨hb, hr⟩ := doubleX e
      change x ≤ r
      rw [← hr]
      exact root_le_double (h := g) (k := h) hb (twoY hp.1)

lemma three_bound (W : Affine ℚ) : (torsionPoints W 3).encard ≤ 3 := by
  obtain ⟨P, hP⟩ : ∃ P : W.Point, torsionPoints W 3 ⊆ insert 0 {P, -P} := by
    by_cases he : (torsionPoints W 3 \ {0}).Nonempty
    · obtain ⟨(_ | ⟨x, y, h⟩), hp, hp0⟩ := he
      · exact (hp0 rfl).elim
      refine ⟨Point.some x y h, ?_⟩
      rintro (_ | ⟨r, s, k⟩) hq
      · exact Or.inl rfl
      exact Or.inr (Point.X_eq_iff.mp (flexX hq hp))
    · exact ⟨0, fun Q hq => Or.inl <| by
        by_contra h
        exact he ⟨Q, hq, h⟩⟩
  calc
    _ ≤ _ := Set.encard_mono hP
    _ ≤ _ := Set.encard_insert_le _ _
    _ ≤ ({-P} : Set W.Point).encard + 1 + 1 := add_le_add_left (Set.encard_insert_le _ _) _
    _ = 3 := by rw [Set.encard_singleton]; norm_num

def divisibleTwo (W : Affine ℚ) : Set W.Point :=
  {P | P ∈ torsionPoints W 2 ∧ ∃ R : W.Point, (2 : ℕ) • R = P}

lemma divisible_bound (W : Affine ℚ) : (divisibleTwo W).encard ≤ 2 := by
  have h : (divisibleTwo W \ {0}).encard ≤ 1 := by
    apply Set.encard_le_one_iff.mpr
    rintro P Q ⟨⟨hp, dp⟩, hp0⟩ ⟨⟨hq, dq⟩, hq0⟩
    have p : P ∈ torsionPoints W 2 \ {0} := ⟨hp, hp0⟩
    have q : Q ∈ torsionPoints W 2 \ {0} := ⟨hq, hq0⟩
    exact two_inj p q (le_antisymm (maximal p q dq) (maximal q p dp))
  have hz : 0 ∈ divisibleTwo W := ⟨nsmul_zero _, 0, nsmul_zero _⟩
  rw [← Set.encard_diff_singleton_add_one hz]
  exact add_le_add_left h 1

-- Record the image and the difference from one chosen representative of its fiber.
lemma lift_bound (W : Affine ℚ) (p m : ℕ) (S : Set W.Point)
    (hm : ∀ P ∈ torsionPoints W (p * m), m • P ∈ S) :
    (torsionPoints W (p * m)).encard ≤ S.encard * (torsionPoints W m).encard := by
  let f : W.Point → W.Point := fun P => m • P
  let g := Function.invFun f
  rw [← Set.encard_prod]
  apply Set.encard_le_encard_of_injOn (f := fun P => (f P, P - g (f P)))
  · intro P hp
    refine ⟨hm P hp, ?_⟩
    change m • (P - g (f P)) = 0
    rw [nsmul_sub, sub_eq_zero]
    exact (Function.invFun_eq (f := f) (b := f P) ⟨P, rfl⟩).symm
  · intro P _ Q _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    rw [h₁] at h₂
    exact sub_left_inj.mp h₂

lemma one_bound (W : Affine ℚ) : (torsionPoints W 1).encard ≤ 1 := by
  simp [torsionPoints]

-- Beyond the first level, the image under multiplication by the preceding
-- power of two consists of doubles, so there are at most two possible images.
lemma two_power (W : Affine ℚ) (n : ℕ) :
    (torsionPoints W (2 ^ n)).encard ≤ 2 ^ (n + 1) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (one_bound W).trans (by norm_num)
  | succ n ih =>
    cases n with
    | zero => norm_num; exact two_bound W
    | succ n =>
      rw [pow_succ' (2 : ℕ) (n + 1), pow_succ' (2 : ℕ∞) (n + 1 + 1)]
      refine (lift_bound W 2 _ (divisibleTwo W) ?_).trans
        (mul_le_mul' (divisible_bound W) ih)
      intro P hp
      refine ⟨?_, 2 ^ n • P, ?_⟩
      · change (2 : ℕ) • (2 ^ (n + 1) • P) = 0
        rw [← mul_smul]
        exact hp
      · rw [← mul_smul, pow_succ']

lemma three_power (W : Affine ℚ) (n : ℕ) :
    (torsionPoints W (3 ^ n)).encard ≤ 3 ^ n := by
  induction n with
  | zero => simpa using one_bound W
  | succ n ih =>
    rw [pow_succ', pow_succ' (3 : ℕ∞)]
    refine (lift_bound W 3 _ (torsionPoints W 3) ?_).trans (mul_le_mul' (three_bound W) ih)
    intro P hp
    change (3 : ℕ) • (3 ^ n • P) = 0
    rw [← mul_smul]
    exact hp

end TorsionBounds

theorem OMA.solution : type_of% @OMA.S_mo_495528.main := by
  intro W _ n
  constructor
  · apply Set.encard_le_coe_iff_finite_ncard_le.mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using TorsionBounds.two_power W.toAffine n
  · apply Set.encard_le_coe_iff_finite_ncard_le.mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using TorsionBounds.three_power W.toAffine n
