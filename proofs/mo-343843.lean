import OMAStatements.S_mo_343843

-- Problem: mo-343843
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_343843
open scoped BigOperators ComplexConjugate

namespace DW

variable {G : Type} [Group G] [Fintype G] {f g h : G → ℂ}

lemma central (hf : IsClassFn f) (hg : IsClassFn g) : IsClassFn (conv f g) := by
  intro a x
  unfold conv
  symm
  apply Fintype.sum_equiv (MulAut.conj x).toEquiv
  intro b
  change _ = f (MulAut.conj x b) * g ((MulAut.conj x b)⁻¹ * MulAut.conj x a)
  rw [← map_inv, ← map_mul, MulAut.conj_apply, MulAut.conj_apply, hf, hg]

lemma assoc (f g h : G → ℂ) : conv (conv f g) h = conv f (conv g h) := by
  funext a
  simp only [conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft b)
  intro c
  simp [mul_assoc]

lemma comm (hf : IsClassFn f) (g : G → ℂ) : conv f g = conv g f := by
  funext a
  unfold conv
  symm
  apply Fintype.sum_equiv (Equiv.divLeft a)
  intro b
  have eq := hf (b⁻¹ * a) a
  simp only [← mul_assoc, mul_inv_cancel_right] at eq
  simp [div_eq_mul_inv, mul_assoc, mul_comm (g b), eq]

lemma pair (f g : G → ℂ) : frobPair f g = ∑ a, f a * g a⁻¹ := by
  simp [frobPair, counit, conv]

lemma symmPair (f g : G → ℂ) : frobPair f g = frobPair g f := by
  rw [pair, pair]
  apply Fintype.sum_equiv (Equiv.inv G)
  intro a
  simp [mul_comm]

-- Testing against the conjugate at the inverse produces a sum of norm squares.
lemma nondegenerate (hf : IsClassFn f)
    (hz : ∀ g : G → ℂ, IsClassFn g → frobPair f g = 0) : f = 0 := by
  have hc : IsClassFn (fun a => conj (f a⁻¹)) := by
    intro a b
    simp only [mul_inv_rev, inv_inv, ← mul_assoc, hf a⁻¹ b]
  have he := congrArg Complex.re (hz _ hc)
  simp only [frobPair, counit, conv, mul_one, inv_inv, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at he
  funext a
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Complex.normSq_nonneg (f i))).mp he a (Finset.mem_univ a))

variable [DecidableEq G]

lemma deltaClass : IsClassFn (deltaOne G) := by
  intro a b
  simp [deltaOne, mul_inv_eq_one]

lemma left (f : G → ℂ) : conv (deltaOne G) f = f := by
  funext a
  simp [conv, deltaOne, ite_mul]

lemma right (f : G → ℂ) : conv f (deltaOne G) = f := by
  funext a
  simp [conv, deltaOne, inv_mul_eq_one, mul_ite]

lemma countClass : IsClassFn (commCount G) := by
  intro a x
  unfold commCount
  simp only [Finset.card_filter]
  congr 1
  symm
  let e := MulAut.conj x
  apply Fintype.sum_equiv (e.toEquiv.prodCongr e.toEquiv)
  intro p
  change _ = if e p.1 * e p.2 * (e p.1)⁻¹ * (e p.2)⁻¹ = e a then 1 else 0
  simp only [← map_inv, ← map_mul, e.injective.eq_iff]

lemma sphere : dwZ G 0 = 1 / (Fintype.card G : ℂ) := by
  simp [dwZ, counit, convPow, deltaOne]

lemma torus : dwZ G 1 = commCount G 1 / (Fintype.card G : ℂ) := by
  rw [dwZ, convPow, convPow, right, counit]

lemma torusCount : dwZ G 1 =
    ((Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card : ℂ) /
      (Fintype.card G : ℂ) := by
  rw [torus, commCount]
  simp only [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, one_mul]

lemma doubleTorus : dwZ G 2 =
    (∑ a, commCount G a * commCount G a⁻¹) / (Fintype.card G : ℂ) := by
  rw [dwZ, convPow, convPow, convPow, right, ← frobPair, pair]

-- Group pairs with product one by the value of the first component under c.
lemma fiberPairs {A : Type} [Fintype A] (c : A → G) :
    (∑ x : G, ((Finset.univ.filter fun p => c p = x).card : ℂ) *
      ((Finset.univ.filter fun p => c p = x⁻¹).card : ℂ)) =
    ((Finset.univ.filter fun q : A × A => c q.1 * c q.2 = 1).card : ℂ) := by
  simp only [← Finset.sum_boole, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  simp [mul_eq_one_iff_inv_eq, eq_comm]

lemma abelianCount (hc : ∀ a b : G, a * b = b * a) (x : G) :
    commCount G x = if x = 1 then (Fintype.card G : ℂ) ^ 2 else 0 := by
  have he (a b : G) : a * b * a⁻¹ * b⁻¹ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (hc a b)
  by_cases hx : x = 1
  · simp [commCount, he, hx, Fintype.card_prod, sq]
  · simp [commCount, he, hx, Ne.symm hx]

lemma abelianPower (hc : ∀ a b : G, a * b = b * a) (n : ℕ) :
    convPow (commCount G) n 1 = (Fintype.card G : ℂ) ^ (2 * n) := by
  induction n with
  | zero => simp [convPow, deltaOne]
  | succ n ih =>
    rw [convPow, conv]
    simp only [abelianCount hc, ite_mul, zero_mul, Fintype.sum_ite_eq',
      inv_one, one_mul, ih]
    rw [Nat.mul_succ, pow_add, mul_comm]

lemma abelianZ (hc : ∀ a b : G, a * b = b * a) (n : ℕ) (hn : 1 ≤ n) :
    dwZ G n = (Fintype.card G : ℂ) ^ (2 * n - 1) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [dwZ, counit, abelianPower hc, div_eq_iff hcard,
    ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)]

-- Identity, transpositions and the two mutually inverse cycles, in that order.
abbrev S := Equiv.Perm (Fin 3)

def enumS : Fin 6 → S := ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
  Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

def counts : Fin 6 → ℕ := ![18,0,0,0,9,9]

lemma six_counts : ∀ i : Fin 6, (Finset.univ.filter fun p : S × S =>
    p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = enumS i).card = counts i := by decide +kernel

lemma sizeS : Fintype.card S = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

lemma enumBij : Function.Bijective enumS := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, sizeS]
  exact ⟨fun i j => (show ∀ a b, enumS a = enumS b → a = b by decide +kernel) i j, rfl⟩

lemma countS (i : Fin 6) : commCount S (enumS i) = (counts i : ℂ) := by
  rw [commCount, six_counts]

lemma valuesS : dwZ S 0 = 1 / 6 ∧ dwZ S 1 = 3 ∧ dwZ S 2 = 81 := by
  have hi : ∀ i, (enumS i)⁻¹ = enumS (![0,1,2,3,5,4] i) := by decide +kernel
  have hc : ∀ i, counts (![0,1,2,3,5,4] i) = counts i := by decide
  have he : commCount S 1 = 18 := by
    change commCount S (enumS 0) = _
    rw [countS]
    norm_num [counts]
  rw [sphere, torus, doubleTorus, sizeS, he]
  rw [← (Equiv.ofBijective enumS enumBij).sum_comp
    (fun a => commCount S a * commCount S a⁻¹)]
  simp only [Equiv.ofBijective_apply, hi, countS, hc]
  norm_num [Fin.sum_univ_succ, counts]

end DW

open DW

theorem OMA.solution : type_of% @OMA.S_mo_343843.main := by
  intro G _ _ _ f g h
  refine ⟨deltaClass, central, assoc f g h, ⟨left f, right f⟩, fun hf => comm hf g,
    pair f g, symmPair f g, congrArg counit (assoc f g h), nondegenerate, countClass,
    sphere, torusCount, ?_, abelianZ, valuesS.1, valuesS.2.1, valuesS.2.2, ?_⟩
  · rw [doubleTorus]
    exact congrArg (fun z : ℂ => z / Fintype.card G)
      (fiberPairs (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹))
  · norm_num

