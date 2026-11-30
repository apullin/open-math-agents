import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic and subset sum lemmas adapted from the merged fourteen-prime leaf. -/

namespace ThreePrimeSearch

open Finset

private abbrev Coordinates := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

private def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

private def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

private def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

private def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

private def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

private def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem


open Finset

private structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

private def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

private def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

private def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

private def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

private def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

private def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

private def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

private def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

private def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

private def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

private def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt


theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim

theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

private def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

private def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

private def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_sigma {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
      ArithmeticFunction.sigma 1 n := by
  rw [primeCoordinates_prod_map,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

/-- A nonzero natural number has an exact increasing coordinate list for its
prime powers and divisor sum. When the number is odd, so is every row prime. -/

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

private def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

private def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
private def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

/-- Complementing within the divisor set reflects an interval of covered sums. -/
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

/-- If a fresh factor makes the minimum nondeficient while another distinct
prime is still required, every member of the branch has a nondeficient divisor. -/
theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

/-- A jump at a fixed size cutoff closes the skipped heads and the continuation. -/
theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
private def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

private def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]


/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
private def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

private def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

private def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

private def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle


private def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

private def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

/-- Keep fixed exponents and cap each open exponent by the integer logarithm
of the leftover size budget. Fresh slots use the ranked prime floors. -/
private def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  ((b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).map
    (exponentCapSlot (exponentBudget B b)))

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

private def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :

    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)


private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  let ps := tailPrimeFloor b.next b.remaining
  let ss := b.slots ++ ps.map floorSlot
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) :=
    List.rel_append (numericalFit_of_slotFits hslots)
      (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
        ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
        (tailPrimeFloor_gt_one hnext _) ht)
  have hAeq : number (ss.map Slot.minimum) = A := by
    simp only [ss, A, Box.minimum, List.map_append, number_append]
    congr 1
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
        pow_one, ih]
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

/-- Fix all old exponents that cannot grow below the size cutoff in one pass.
The minimum value and the count of fresh factors stay the same. -/
private def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

open Finset

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

private def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

/-- Verify that each next divisor touches the current interval, then extend. -/
private def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (hnodup : (ds ++ ws).Nodup)
    (hdiv : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (hbit : bitIntervalOk ds a b = true)
    (hgrow : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have hnd := (List.nodup_append.mp hnodup).1
  have hc := cover_of_growIntervalOk hnodup (cover_of_bitIntervalOk hnd hbit) hgrow
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hc x hlo hhi
  exact ⟨t, fun d hd => Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp (ht hd))), hs⟩

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

private def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_bits {n a b : ℕ} {ds : List ℕ}
    (hd : divisorListOk n ds = true) (hb : bitIntervalOk ds a b = true) :
    Covered n.properDivisors a b :=
  cover_mono (divisorListOk_sound hd).2 (cover_of_bitIntervalOk (divisorListOk_sound hd).1 hb)

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

theorem cover_reflected_bits {n a b : ℕ} {small ds : List ℕ}
    (hd : divisorListOk n ds = true) (hsmall : small.toFinset ⊆ ds.toFinset)
    (hs : small.Nodup) (hb : bitIntervalOk small a b = true)
    (hab : a ≤ b) (hb' : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hd
  have hc := cover_mono hsmall (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup hnd] at hb' ⊢
  exact cover_mono hsub (subsetSumIntervalReflect hc hab hb')

private def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

private def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

private def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

private def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

private def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []


private def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

private def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

private def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

private def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
private def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
private def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

private def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

private def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

private def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf


private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

private structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

private def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

private def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

/-- The modulus carried by the minimum prefix and the divisor sums at its
fixed exponents. -/
private def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

/-- The modulus survives all admissible exponent increases, and adjoining
any tail preserves both divisibilities. -/
theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _


private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
private def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

open Finset

private def properSum (u : ℕ) : ℕ := ∑ d ∈ u.properDivisors, d

private def excess (u : ℕ) : ℕ := properSum u - u

private theorem scaledProperSum (u : ℕ) {k : ℕ} (hk : 0 < k) :
    properSum u * k ≤ properSum (u * k) := by
  let f := fun d : ℕ => d * k
  have hsub : u.properDivisors.image f ⊆ (u * k).properDivisors := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hxd, hxl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hxd k, Nat.mul_lt_mul_of_pos_right hxl hk⟩
  unfold properSum
  rw [Finset.sum_mul]
  have he : (∑ d ∈ u.properDivisors.image f, d) = ∑ d ∈ u.properDivisors, f d := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hk hab
  rw [← he]
  exact Finset.sum_le_sum_of_subset hsub

private theorem tail_pow_le {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    simp only [List.length_cons, number_cons, pow_succ]
    have hfirst : p ≤ q ^ e := hpq.trans (by
      simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e from he))
    exact (Nat.mul_le_mul (ih (tailFits_weaken (by omega : p ≤ q + 2) ht)) hfirst).trans_eq
      (Nat.mul_comm _ _)

/-- At a tail with r remaining primes, each is at least the next prime q.
Thus A * q^r is a lower bound on the completed number. Compare the
first q for which the interval could fail with the size cutoff. -/
private def liftTailCheck (B m t C G : ℕ) (a p : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    let q := firstAllowedOdd p 32
    let u := (a * t + 1 - 2 * C) / G
    decide (B ≤ m * a * (u + 1) ^ (r + 1)) &&
      liftTailCheck B m t C G (a * q) (q + 2) r

private theorem sizeBoundsHead {B m t C G a p r : ℕ}
    (ht : 2 * C ≤ t * a + 1) (hB : m * a * p ^ r < B)
    (hgate : B ≤ m * a * ((a * t + 1 - 2 * C) / G + 1) ^ r) :
    p * G + 2 * C ≤ t * a + 1 := by
  let z := a * t + 1 - 2 * C
  have hlim : p ≤ z / G := by
    by_contra! hbad
    have hpow := Nat.pow_le_pow_left (show z / G + 1 ≤ p by omega) r
    exact (hB.not_ge (hgate.trans (Nat.mul_le_mul_left (m * a) hpow)))
  have hmul := (Nat.mul_le_mul_right G hlim).trans
    (by simpa only [mul_comm] using (Nat.mul_div_le z G))
  rw [mul_comm t a] at ht ⊢
  dsimp [z] at hmul
  omega

private theorem liftTailCheck_sound {B m t C G P a p u k : ℕ} {ys : Coordinates}
    (hm : 0 < m) (hC : 0 < C) (hG : 0 < G) (htC : 2 * C ≤ t)
    (hlarge : m + 2 * C - 1 ≤ (P + 1) * t)
    (hu : u = m * k) (hk : 0 < k) (ha : a ≤ k) (ha0 : 0 < a)
    (hT : t * k ≤ properSum u) (hp : P ≤ p) (hodd : Odd p)
    (htail : TailFits p ys) (hv : PrimeCoordinates ys) (hcop : u.Coprime (number ys))
    (hsize : u * number ys < B) (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C (properSum u - C))
    (hcheck : liftTailCheck B m t C G a p ys.length = true) :
    Covered (u * number ys).properDivisors C (properSum (u * number ys) - C) := by
  induction ys generalizing a p u k with
  | nil => simpa [number] using hcover
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hpq, hqgt, hq, hoq, he, ht⟩ := htail
    have hhead : firstAllowedOdd p 32 ≤ q := firstAllowedOdd_le_prime hodd hoq hq hpq 32
    have hq0 : 0 < q := hq.pos
    have hpow : 0 < q ^ e := pow_pos hq0 _
    have hpowge : firstAllowedOdd p 32 ≤ q ^ e := hhead.trans
      (by simpa using Nat.pow_le_pow_right hq0 (show 1 ≤ e from he))
    have hpos : 0 < u := hu.symm ▸ Nat.mul_pos hm hk
    have hco : u.Coprime q := hcop.of_dvd_right (by
      rw [number_cons]
      exact (dvd_pow_self q he.ne').trans (dvd_mul_right _ _))
    have hnot : ¬ q ∣ u := hq.coprime_iff_not_dvd.mp hco.symm
    have hval : PrimeCoordinates xs :=
      ⟨fun z hz => hv.1 z (List.mem_cons_of_mem _ hz), (List.pairwise_cons.mp hv.2).2⟩
    have hqcop : q.Coprime (number xs) := coprime_coordinateProduct hq hval.1
      (fun z hz => ((List.pairwise_cons.mp hv.2).1 z hz).ne)
    have hta : t * a ≤ properSum u := (Nat.mul_le_mul_left t ha).trans hT
    have htca : 2 * C ≤ t * a := htC.trans (Nat.le_mul_of_pos_right _ ha0)
    have htcu : 2 * C ≤ properSum u := htca.trans hta
    have hmin : m * a * q ^ ((q, e) :: xs).length < B := by
      apply lt_of_le_of_lt _ hsize
      rw [hu]
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ha)
      exact tail_pow_le (show TailFits q ((q, e) :: xs) from ⟨le_rfl, hqgt, hq, hoq, he, ht⟩)
    simp only [List.length_cons, liftTailCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hsmall : q * G + 2 * C ≤ properSum u + 1 :=
      (sizeBoundsHead (by omega : 2 * C ≤ t * a + 1) hmin hcheck.1).trans
        (Nat.add_le_add_right hta 1)
    have hbudget : u + 2 * C ≤ (q + 1) * properSum u + 1 := by
      have hh : m + (2 * C - 1) ≤ (P + 1) * t := by omega
      have h1 := Nat.mul_le_mul_right k hh
      have h2 := Nat.mul_le_mul (show P + 1 ≤ q + 1 by omega) hT
      rw [Nat.add_mul, Nat.mul_assoc] at h1
      have h3 := Nat.le_mul_of_pos_right (2 * C - 1) hk
      omega
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hpos hq hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG htcu hcover hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hnew : Covered (u * q ^ e).properDivisors C (properSum (u * q ^ e) - C) :=
      hlift hcover hsmall (by
        rw [Nat.add_mul, Nat.one_mul] at hbudget
        change u + 2 * C ≤ properSum u + q * properSum u + 1
        omega) e
    rw [number_cons, ← Nat.mul_assoc] at hsize ⊢
    have hupos : 0 < u * q ^ e := Nat.mul_pos hpos hpow
    have hfpos : 0 < firstAllowedOdd p 32 := (show 0 < p by
      obtain ⟨j, hj⟩ := hodd
      omega).trans_le (firstAllowedOdd_ge _ _)
    have heq : u * q ^ e = m * (k * q ^ e) := by rw [hu, Nat.mul_assoc]
    have hnext := tailFits_weaken (Nat.add_le_add_right hhead 2) ht
    have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
      obtain ⟨j, hj⟩ := firstAllowedOdd_odd hodd 32
      exact ⟨j + 1, by omega⟩
    have hp' : P ≤ firstAllowedOdd p 32 + 2 :=
      hp.trans ((firstAllowedOdd_ge p 32).trans (Nat.le_add_right _ _))
    apply ih heq (Nat.mul_pos hk hpow) (Nat.mul_le_mul ha hpowge)
      (Nat.mul_pos ha0 hfpos) _ hp'
      hodd' hnext hval _ hsize _ hnew hcheck.2
    · rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ hT).trans (scaledProperSum _ hpow)
    · exact Nat.Coprime.mul_left
        (hcop.of_dvd_right (by rw [number_cons]; exact dvd_mul_left _ _))
        (hqcop.pow_left _)
    · exact hlow.mono (properDivisorSubsetOfDvd hupos (dvd_mul_right _ _))

private def Box.ClosedWhere (b : Box) (B : ℕ) (Q : ℕ → Prop) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → Q (number (xs ++ ys)) → False

private theorem closedWhere_of_closedBelow {b : Box} {B : ℕ} {Q : ℕ → Prop}
    (h : b.ClosedBelow B) : b.ClosedWhere B Q :=
  fun xs ys hm hv hn hw hp _ => h xs ys hm hv hn hw hp

private def maxLowGap (data : CentralCoverData) : ℕ :=
  let bits := subsetBits data.seed
  let (_, g) := (List.range (data.low + 1)).foldl (fun (last, g) i =>
    if bits.testBit i then (i, max g (i - last)) else (last, g)) (0, 0)
  g

/-- A certificate uses the first k prime powers to build a short interval,
then lifts it across the known coordinates and the size bounded tail. -/
private def coverCheck (B C₀ : ℕ) (b : Box) (k : ℕ) : Bool :=
  let fs := b.minimum
  let ns := number fs
  let T := divisorSum fs - ns
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let G := maxLowGap data
  decide (0 < C ∧ 0 < G ∧ C ≤ C₀ ∧ C ≤ ns ∧ 2 * C ≤ divisorSum pre - number pre) &&
  decide (b.remaining = 0 ∨ ns + 2 * C - 1 ≤ (b.next + 1) * T) &&
  liftTailCheck B ns T C G 1 b.next b.remaining &&
  b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
    s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
  knownTailLiftOk C G pre (fs.drop k) &&
  lowDensityOk data.seed C G &&
  data.ok (number pre) (divisorSum pre - number pre)

private theorem coverCheck_sound {B C₀ : ℕ} {b : Box} {k : ℕ} {Q : ℕ → Prop}
    (hQ : ∀ u, Q u → C₀ ≤ excess u)
    (hodd : Odd b.next) (hok : coverCheck B C₀ b k = true) :
    b.ClosedWhere B Q := by
  intro xs ys hmatch hv hsize hw _ hqual
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let fs := b.minimum
  let n := number fs
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let G := maxLowGap data
  let u := number xs
  change PrimeCoordinates fs at hbase
  dsimp only [coverCheck] at hok
  change (decide (0 < C ∧ 0 < G ∧ C ≤ C₀ ∧ C ≤ n ∧ 2 * C ≤ divisorSum pre - number pre) &&
    decide (b.remaining = 0 ∨ n + 2 * C - 1 ≤ (b.next + 1) * (divisorSum fs - n)) &&
    liftTailCheck B n (divisorSum fs - n) C G 1 b.next b.remaining &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    knownTailLiftOk C G pre (fs.drop k) &&
    lowDensityOk data.seed C G &&
    data.ok (number pre) (divisorSum pre - number pre)) = true at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hg, hc₀, hcn, hcT⟩, hlarge⟩, hcheck⟩, hslots⟩, htail⟩, hlow⟩, hdata⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := prefixCoverFromData hbase hdata hcT hc hg hlow htail
  have hbaseT := properSum_of_validCoordinates hbase
  change properSum n = divisorSum fs - n at hbaseT
  have hct : 2 * C ≤ properSum n := by
    have hpre : PrimeCoordinates pre := by
      have hfull : PrimeCoordinates (pre ++ fs.drop k) := by
        rw [show pre ++ fs.drop k = fs from List.take_append_drop k fs]
        exact hbase
      exact primeCoordinates_left hfull
    have hpreT : properSum (number pre) = divisorSum pre - number pre :=
      properSum_of_validCoordinates hpre
    have hdiv : number pre ∣ n := by
      dsimp [n]
      rw [← List.take_append_drop k fs, number_append]
      exact dvd_mul_right _ _
    exact (hpreT.symm ▸ hcT).trans
      (sum_le_sum_of_subset (properDivisorSubsetOfDvd (number_pos hbase.1) hdiv))
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨j, hj, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * j := heq
  have hnU : n ∣ u := ⟨j, heq'⟩
  have hsub := properDivisorSubsetOfDvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ j) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ fs := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := fs.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    change PrimeCoordinates rest at hrest
    change ¬ q ∣ number rest at hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hco : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot]
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by rw [hnumber']; exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hco, ← divisorSum_eq hrest]
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C (properSum u - C) := by
    rw [heq']
    change Covered n.properDivisors C (divisorSum fs - n - C) at hcert
    rw [← hbaseT] at hcert
    exact cover_mul_existing_prime_factors hn hj hg hct hcert hfixedLow hcofactor
  have hfinal : Covered (u * number ys).properDivisors C (properSum (u * number ys) - C) := by
    rcases hlarge with hz | hlarge
    · have ey : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hz)
      simpa only [ey, show number [] = 1 from rfl, Nat.mul_one] using hpreCover
    · have hs : properSum n * j ≤ properSum u := heq'.symm ▸ scaledProperSum n hj
      rw [← hbaseT] at hcheck hlarge
      rw [← hmatch.2.2] at hcheck
      rw [number_append] at hsize
      exact liftTailCheck_sound hn hc hg hct hlarge heq' hj hj (by decide) hs
        le_rfl hodd hmatch.2.1 hys (coprime_coordinate_concat hv) hsize
        (hfixedLow.mono hsub) hpreCover hcheck
  rw [number_append] at hw hqual
  have hcn' : C ≤ u * number ys := hcn.trans
    (Nat.le_of_dvd hw.1.pos (hnU.trans (dvd_mul_right _ _)))
  have hex : C ≤ excess (u * number ys) := hc₀.trans (hQ _ hqual)
  have htop : u * number ys ≤ properSum (u * number ys) - C := by
    unfold excess at hex
    omega
  obtain ⟨s, hs, ht⟩ := hfinal _ hcn' htop
  exact hw.2 ⟨hw.1.pos, s, hs, ht⟩

private theorem where_split_slot {b : Box} {B i : ℕ} {Q : ℕ → Prop} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedWhere B Q)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  intro xs ys ⟨hf₂, ht, hr⟩ hv hn hw hp hq
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hv hn hw hp hq
  · exact h₂ xs ys ⟨h, ht, hr⟩ hv hn hw hp hq

private theorem where_jump_next {ss : List Slot} {B p stop r : ℕ} {Q : ℕ → Prop}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedWhere B Q)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedWhere B Q) :
    (⟨ss, p, r + 1⟩ : Box).ClosedWhere B Q := by
  intro xs ys ⟨hx, hy, hlen⟩ hv hn hw hp hqual
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hv hn hw hp hqual
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hv hn hw hp hqual
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hv hn hw hp hqual

private theorem where_split_next {ss : List Slot} {B p r : ℕ} {Q : ℕ → Prop}
    (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedWhere B Q)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedWhere B Q) :
    (⟨ss, p, r + 1⟩ : Box).ClosedWhere B Q := by
  apply where_jump_next hskip
  intro q hlo hhi hq hoq
  have heq : q = p := by
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := hoq
    omega
  subst q
  exact htake hq

private theorem where_freeze {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedWhere B Q) : b.ClosedWhere B Q := by
  intro xs ys hmatch hcoords hsize hw hproper hqual
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper hqual

private def advanceBox (b : Box) : Box := {b with next := firstAllowedOdd b.next 32}

private theorem where_advance {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hodd : Odd b.next)
    (h : (advanceBox b).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  intro xs ys ⟨hx, hy, hlen⟩ hv hn hw hp hqual
  have htail : TailFits (firstAllowedOdd b.next 32) ys := by
    cases ys with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨firstAllowedOdd_le_prime hodd hy.2.2.2.1 hy.2.2.1 hy.1 32, hy.2⟩
  exact h xs ys ⟨hx, htail, hlen⟩ hv hn hw hp hqual

private theorem where_threshold {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hdef : divisorSum b.minimum < 2 * number b.minimum) (hr : 1 < b.remaining)
    (h : ({b with next := nextThreshold b} : Box).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  rcases b with ⟨ss, p, r⟩
  cases r with
  | zero => simp at hr
  | succ r =>
    apply where_jump_next h
    intro q _ hcut _ ho
    apply closedWhere_of_closedBelow
    apply closedBelow_of_closed
    apply close_nondeficient_squarefree_prefix (by simpa using hr)
    have hu := threshold_odd_product_le ho hcut hdef
    let m := number (ss.map Slot.minimum)
    let s := divisorSum (ss.map Slot.minimum)
    have hz : 2 * m ≤ 2 * m - s + s := by omega
    have hm := Nat.mul_le_mul_right q hz
    rw [Nat.add_mul] at hm
    rw [Nat.mul_add, Nat.mul_one]
    exact hm.trans (Nat.add_le_add_right hu _)

private theorem where_excluded {B : ℕ} {b : Box} {Q : ℕ → Prop} {exc : List ℕ}
    (hQ : ∀ u, Q u → ∀ d ∈ exc, ¬ d ∣ u)
    (h : exc.any (fun d => decide (d ∣ number b.minimum)) = true) :
    b.ClosedWhere B Q := by
  intro xs ys hm _ _ _ _ hqual
  obtain ⟨d, hd, hdiv⟩ := List.any_eq_true.mp h
  exact hQ _ hqual d hd ((of_decide_eq_true hdiv).trans (by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hm.1) _))

private def replayCentral (B C : ℕ) (exc : List ℕ) (cut : Box → Bool)
    (suggest : Box → ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    let b := advanceBox b
    if cut b then true
    else if exc.any (fun d => decide (d ∣ number b.minimum)) then true
    else if B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod then true
    else
      let b := freezeSizeSlots B b
      if rankedUpperNum b ≤ 2 * rankedUpperDen b then true
      else if 2 * number b.minimum ≤ divisorSum b.minimum then decide (0 < b.remaining)
      else if 0 < suggest b && coverCheck B C b (suggest b) then true
      else if 0 < b.remaining && b.next < nextThreshold b then
        1 < b.remaining && replayCentral B C exc cut suggest fuel {b with next := nextThreshold b}
      else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
        | some (i, s) =>
          if s.fixed then false
          else replayCentral B C exc cut suggest fuel {b with slots := b.slots.set i {s with fixed := true}} &&
            replayCentral B C exc cut suggest fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
        | none =>
          match b.remaining with
          | 0 => false
          | r + 1 =>
            (if mayBeOddPrime b.next then
              replayCentral B C exc cut suggest fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
            else true) &&
            replayCentral B C exc cut suggest fuel ⟨b.slots, b.next + 2, r + 1⟩

private theorem replayCentral_sound {B C : ℕ} {exc : List ℕ} {cut : Box → Bool}
    {suggest : Box → ℕ} {Q : ℕ → Prop} {fuel : ℕ} {b : Box}
    (hC : ∀ n, Q n → C ≤ excess n)
    (hE : ∀ n, Q n → ∀ d ∈ exc, ¬ d ∣ n)
    (hc : ∀ b, cut b = true → b.ClosedWhere B Q)
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : replayCentral B C exc cut suggest fuel b = true) :
    b.ClosedWhere B Q := by
  induction fuel generalizing b with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayCentral] at h
    apply where_advance hodd
    have hn : 1 < firstAllowedOdd b.next 32 := hnext.trans_le (firstAllowedOdd_ge _ _)
    have ho := firstAllowedOdd_odd hodd 32
    dsimp only at h
    generalize he : advanceBox b = p at h ⊢
    have hnext' : 1 < p.next := by rw [← he]; exact hn
    have hodd' : Odd p.next := by rw [← he]; exact ho
    split at h
    · exact hc _ ‹_›
    split at h
    · exact where_excluded hE ‹_›
    split at h
    · exact closedWhere_of_closedBelow (closeBelow_of_ranked_minimum_ge hodd' ‹_›)
    apply where_freeze hnext' hodd'
    generalize hb : freezeSizeSlots B p = f at h ⊢
    have hnextf : 1 < f.next := by rw [← hb]; exact hnext'
    have hoddf : Odd f.next := by rw [← hb]; exact hodd'
    split at h
    · exact closedWhere_of_closedBelow (closedBelow_of_closed
        (close_of_ranked_upper hnextf hoddf ‹_›) B)
    split at h
    · exact closedWhere_of_closedBelow (closedBelow_of_closed
        (close_minimum_with_tail (of_decide_eq_true h) ‹_›) B)
    split at h
    · exact coverCheck_sound hC hoddf (Bool.and_eq_true_iff.mp ‹_›).2
    split at h
    · next ht =>
      have ht₁ := (Bool.and_eq_true_iff.mp ht).1
      have ht₂ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
      obtain ⟨hr, hrec⟩ := Bool.and_eq_true_iff.mp h
      exact where_threshold (Nat.lt_of_not_ge ‹_›) (of_decide_eq_true hr)
        (ih (hnextf.trans ht₂) (nextThreshold_odd _) hrec)
    split at h
    · next i s hs =>
      have hi : f.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : f.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact where_split_slot hi hf (ih hnextf hoddf h₁) (ih hnextf hoddf h₂)
    · rcases f with ⟨ss, p', r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨htake, hskip⟩ := Bool.and_eq_true_iff.mp h
        have ho' : Odd (p' + 2) := by
          obtain ⟨j, hj⟩ := hoddf
          exact ⟨j + 1, by dsimp at hj; omega⟩
        have hn' : 1 < p' + 2 := by dsimp at hnextf; omega
        apply where_split_next hoddf (ih hn' ho' hskip)
        intro hp
        exact ih hn' ho' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)

private def rootBox (r : ℕ) : Box := ⟨[⟨3, 1, false⟩], 5, r⟩

private theorem rootBox_sound {B r n : ℕ} {Q : ℕ → Prop}
    (hroot : (rootBox r).ClosedWhere B Q) (hsize : n < B) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = r + 1)
    (hQ : Q n) : n.Pseudoperfect := by
  by_contra hn
  obtain ⟨ys, hshape, hlo⟩ := primeCoordinates_three ho h3
  let x := (3, n.factorization 3)
  have hprime : (x :: ys).Pairwise (fun a b => a.1 < b.1) := by
    rw [← hshape]
    exact primeCoordinates_pairwise n
  have hx (y : ℕ × ℕ) (hy : y ∈ x :: ys) : y.1.Prime ∧ 0 < y.2 := by
    rw [← hshape] at hy
    exact primeCoordinates_prime_pos hy
  have hy : TailFits 5 ys := by
    apply tailFits_of_sorted (by decide : 2 < 5) hlo _ (List.pairwise_cons.mp hprime).2
    intro y hy
    have hy' : y ∈ x :: ys := List.mem_cons_of_mem _ hy
    have hmem : y ∈ primeCoordinates n := hshape.symm ▸ hy'
    exact ⟨(hx y hy').1, primeCoordinates_odd ho hmem, (hx y hy').2⟩
  have hlen : ys.length = r := by
    have h := primeCoordinates_length n
    rw [hshape, List.length_cons, hc] at h
    omega
  have he : number ([x] ++ ys) = n := by
    change number ((3, n.factorization 3) :: ys) = n
    rw [← hshape]
    exact primeCoordinates_prod ho.pos.ne'
  have hfit : Slot.Fits ⟨3, 1, false⟩ x :=
    ⟨Nat.prime_three, rfl, Nat.prime_three.factorization_pos_of_dvd ho.pos.ne' h3, by simp⟩
  exact hroot [x] ys ⟨.cons hfit .nil, hy, hlen⟩
    ⟨fun y hy => (hx y hy).1, hprime⟩
    (he.symm ▸ hsize) (he.symm ▸ ⟨ha, hn⟩) (he.symm ▸ hprim) (he.symm ▸ hQ)

private def residualCondition (C : ℕ) (exc : List ℕ) (n : ℕ) : Prop :=
  C ≤ excess n ∧ ∀ d ∈ exc, ¬ d ∣ n

private inductive VerifiedBoxes (B : ℕ) (Q : ℕ → Prop) : List Box → Prop
  | nil : VerifiedBoxes B Q []
  | cons {b bs} : b.ClosedWhere B Q → VerifiedBoxes B Q bs → VerifiedBoxes B Q (b :: bs)

private theorem VerifiedBoxes.sound {B : ℕ} {Q : ℕ → Prop} {cuts : List Box}
    (hf : VerifiedBoxes B Q cuts) {b : Box} (hb : b ∈ cuts) : b.ClosedWhere B Q := by
  induction hf with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

private theorem verifyBlock {B C fuel : ℕ} {exc : List ℕ} {b : Box} {cuts : List Box}
    (suggestions : List (Box × ℕ))
    (hf : VerifiedBoxes B (residualCondition C exc) cuts)
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : replayCentral B C exc (fun q => cuts.any (boxEqual q))
      (fun q => ((suggestions.find? (fun entry => boxEqual q entry.1)).map Prod.snd).getD 0)
      fuel b = true) :
    b.ClosedWhere B (residualCondition C exc) := by
  apply replayCentral_sound (fun _ h => h.1) (fun _ h => h.2) _ hnext hodd h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  exact (boxEqual_iff_eq q c).mp he ▸ hf.sound hc

private theorem powerSum_mod_two {p : ℕ} (hp : Odd p) (e : ℕ) :
    powerSum p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have hpow : p ^ (e + 1) % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    rw [powerSum, Nat.add_mod, ih, hpow]
    omega

private theorem powerSum_odd_exponent_even {p e : ℕ} (hp : Odd p)
    (hodd : Odd (powerSum p e)) : Even e := by
  have h := Nat.odd_iff.mp hodd
  rw [powerSum_mod_two hp] at h
  exact Nat.even_iff.mpr (by omega)

private theorem squaredFloor_le_number {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 2 ≤ x.2) : ps.prod ^ 2 ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have h : p ^ 2 ≤ q ^ e :=
        (Nat.pow_le_pow_left hle 2).trans (Nat.pow_le_pow_right hq.pos he)
      simp only [List.prod_cons, mul_pow, number_cons]
      exact Nat.mul_le_mul h
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

private theorem even_excess_of_support {r n : ℕ} (hn : n < 10 ^ 21)
    (ho : Odd n) (hnA : n.Abundant) (h3 : 3 ∣ n) (hc : n.primeFactors.card = r + 1)
    (hbound : 10 ^ 21 ≤ (3 * (tailPrimeFloor 5 r).prod) ^ 2) :
    Even (excess n) := by
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change _ = properSum n + n at hsum
  have hA : n < properSum n := hnA
  have heq : ∑ d ∈ n.divisors, d = 2 * n + excess n := by
    unfold excess
    omega
  by_contra hnotEven
  have hoE : Odd (excess n) := Nat.not_even_iff_odd.mp hnotEven
  have hoddSum : Odd (∑ d ∈ n.divisors, d) := by
    rw [heq]
    exact ((even_two.mul_right n).add_odd hoE)
  obtain ⟨ys, hshape, hlo⟩ := primeCoordinates_three ho h3
  let x := (3, n.factorization 3)
  have hprime : (x :: ys).Pairwise (fun a b => a.1 < b.1) := by
    rw [← hshape]
    exact primeCoordinates_pairwise n
  have hx (y : ℕ × ℕ) (hy : y ∈ x :: ys) : y.1.Prime ∧ Odd y.1 ∧ 0 < y.2 := by
    have hmem : y ∈ primeCoordinates n := hshape.symm ▸ hy
    exact ⟨(primeCoordinates_prime_pos hmem).1,
      primeCoordinates_odd ho hmem, (primeCoordinates_prime_pos hmem).2⟩
  have hvalid : PrimeCoordinates (x :: ys) := ⟨fun y hy => (hx y hy).1, hprime⟩
  have he : number (x :: ys) = n := by
    change number ((3, n.factorization 3) :: ys) = n
    rw [← hshape]
    exact primeCoordinates_prod ho.pos.ne'
  have hs : Odd (divisorSum (x :: ys)) := by
    rw [divisorSum_eq hvalid, he]
    exact hoddSum
  have hexp (y : ℕ × ℕ) (hy : y ∈ x :: ys) : 2 ≤ y.2 := by
    obtain ⟨_, hodd, hpos⟩ := hx y hy
    have hd : powerSum y.1 y.2 ∣ divisorSum (x :: ys) :=
      List.dvd_prod (List.mem_map_of_mem hy)
    obtain ⟨t, ht⟩ := powerSum_odd_exponent_even hodd (hs.of_dvd_nat hd)
    omega
  have hlen : ys.length = r := by
    have h := primeCoordinates_length n
    rw [hshape, List.length_cons, hc] at h
    omega
  have htail : TailFits 5 ys :=
    tailFits_of_sorted (by decide) hlo (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (List.pairwise_cons.mp hprime).2
  have htailProd := squaredFloor_le_number (tailPrimeFloor_correct (by decide) htail r)
    (by rw [tailPrimeFloor_length, hlen]) (fun y hy =>
      ⟨(hx y (List.mem_cons_of_mem _ hy)).1, hexp y (List.mem_cons_of_mem _ hy)⟩)
  have hxpow : 3 ^ 2 ≤ x.1 ^ x.2 :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (hexp x (by simp))
  rw [mul_pow] at hbound
  have hsize := hbound.trans (Nat.mul_le_mul hxpow htailProd)
  rw [← number_cons, he] at hsize
  exact hn.not_ge hsize

end ThreePrimeSearch

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H2_R1

open ThreePrimeSearch

private def exceptions : List ℕ := []

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩],53,8⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨71,1,false⟩],73,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨73,1,false⟩],79,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨79,1,false⟩],83,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨83,1,false⟩],89,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨89,1,false⟩],97,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨97,1,true⟩],101,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨101,1,true⟩],103,7⟩ : Box), 3)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩],41,8⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],67,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨53,1,false⟩,⟨67,1,false⟩],71,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨53,1,false⟩,⟨73,1,false⟩],79,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨53,1,false⟩,⟨79,1,false⟩],83,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨53,1,false⟩,⟨83,1,false⟩],89,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],67,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],71,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],79,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],83,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨61,1,false⟩],67,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨67,1,false⟩],71,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨71,1,false⟩,⟨73,1,false⟩],79,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨71,1,false⟩,⟨79,1,false⟩],83,6⟩ : Box), 5)] (.cons intervalBlock0 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock2 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,false⟩],29,8⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨71,1,false⟩],73,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨73,1,false⟩],79,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨79,1,false⟩],83,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨83,1,false⟩],89,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨89,1,false⟩],97,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨97,1,true⟩],101,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨101,1,true⟩],103,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨103,1,true⟩],107,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨107,1,true⟩],109,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨109,1,true⟩],113,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,true⟩,⟨113,1,true⟩],127,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨7,1,true⟩],127,8⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,2,false⟩],53,8⟩ : Box), 3)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock3 : (⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨7,1,false⟩],11,8⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨107,1,true⟩],109,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨109,1,true⟩],113,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨113,1,true⟩],127,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨127,1,true⟩],131,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨131,1,true⟩],137,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨137,1,true⟩],139,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨139,1,true⟩],149,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨149,1,true⟩],151,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨151,1,true⟩],157,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨157,1,true⟩],163,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨163,1,true⟩],167,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨167,1,true⟩],173,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨173,1,true⟩],179,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨179,1,true⟩],181,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨181,1,true⟩],191,7⟩ : Box), 4)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock4 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩],23,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock5 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩],19,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨19,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨19,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4)] (.cons intervalBlock4 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock6 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩],17,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨47,1,false⟩],53,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],29,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3)] (.cons intervalBlock5 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock7 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩],13,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],53,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3)] (.cons intervalBlock6 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock8 : (⟨[⟨3,3,false⟩,⟨5,1,true⟩],47,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨47,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨47,1,false⟩,⟨71,1,true⟩],73,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨47,1,true⟩,⟨73,1,true⟩],79,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨47,1,true⟩,⟨79,1,true⟩],83,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨53,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨53,1,true⟩,⟨71,1,true⟩],73,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨53,1,true⟩,⟨73,1,true⟩],79,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨59,1,false⟩,⟨67,1,true⟩],71,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨59,1,true⟩,⟨71,1,true⟩],73,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],79,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨61,1,false⟩,⟨67,1,true⟩],71,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨61,1,true⟩,⟨71,1,true⟩],73,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],79,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨67,1,true⟩,⟨71,1,true⟩],73,7⟩ : Box), 4)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock9 : (⟨[⟨3,3,false⟩,⟨5,1,true⟩],31,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨31,1,false⟩],37,8⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨71,1,true⟩],73,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨73,1,true⟩],79,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,true⟩],79,8⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨71,1,true⟩],73,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,true⟩,⟨73,1,true⟩],79,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,true⟩,⟨79,1,true⟩],83,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨43,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨43,1,false⟩,⟨71,1,true⟩],73,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],79,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨43,1,true⟩,⟨79,1,true⟩],83,7⟩ : Box), 4)] (.cons intervalBlock8 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock10 : (⟨[⟨3,2,false⟩,⟨5,2,false⟩],29,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨29,1,false⟩],31,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨31,1,false⟩],37,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨37,1,false⟩],41,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨41,1,false⟩],43,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨43,1,false⟩],47,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨47,1,false⟩],53,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨53,1,true⟩],67,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨59,1,false⟩],61,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨61,1,true⟩],67,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨67,1,true⟩,⟨71,1,true⟩],73,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨67,1,true⟩,⟨73,1,true⟩],79,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨71,1,true⟩,⟨73,1,true⟩],79,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨29,1,false⟩],31,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨31,1,false⟩],37,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨37,1,false⟩],41,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨41,1,false⟩],43,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨43,1,false⟩],47,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨47,1,false⟩],53,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨53,1,true⟩],59,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨59,1,true⟩],61,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨61,1,true⟩],67,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,false⟩,⟨67,1,true⟩],71,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨5,2,true⟩,⟨71,1,true⟩],73,8⟩ : Box), 2),
    ((⟨[⟨3,3,true⟩,⟨5,2,true⟩],73,9⟩ : Box), 2)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock11 : (⟨[⟨3,2,false⟩,⟨5,1,false⟩],29,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨31,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨37,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box), 3)] (.cons intervalBlock9 (.cons intervalBlock10 .nil)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock12 : (⟨[⟨3,2,false⟩,⟨5,1,false⟩],19,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],73,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],79,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨19,1,false⟩],29,8⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨5,2,false⟩,⟨19,1,false⟩],29,8⟩ : Box), 2),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨23,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨23,1,false⟩],29,8⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨5,2,false⟩,⟨23,1,false⟩],29,8⟩ : Box), 3)] (.cons intervalBlock11 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock13 : (⟨[⟨3,2,false⟩,⟨5,1,false⟩],17,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],73,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],79,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨79,1,false⟩],83,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨17,1,false⟩],29,8⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨5,2,false⟩,⟨17,1,false⟩],29,8⟩ : Box), 2)] (.cons intervalBlock12 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock14 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩],11,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨11,1,false⟩,⟨13,1,false⟩],17,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨11,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],59,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],59,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨71,1,false⟩],73,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨11,1,false⟩,⟨73,1,false⟩],79,7⟩ : Box), 3)] (.cons intervalBlock7 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock15 : (⟨[⟨3,1,false⟩,⟨5,1,false⟩],11,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨11,1,false⟩],13,8⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨71,1,false⟩],73,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨73,1,false⟩],79,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨79,1,false⟩],83,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨83,1,false⟩],89,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨89,1,false⟩],97,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨97,1,true⟩],101,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨101,1,true⟩],103,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨103,1,true⟩],107,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨107,1,true⟩],109,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨13,1,false⟩],29,8⟩ : Box), 2),
    ((⟨[⟨3,2,false⟩,⟨5,2,false⟩,⟨13,1,false⟩],29,8⟩ : Box), 2)] (.cons intervalBlock14 (.cons intervalBlock13 .nil)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock16 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩],17,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock17 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩],13,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5)] (.cons intervalBlock16 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock18 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩],29,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨29,1,false⟩],31,8⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨31,1,false⟩],53,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨37,1,false⟩],53,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨41,1,false⟩],53,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨43,1,true⟩],53,8⟩ : Box), 2),
    ((⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨47,1,true⟩],53,8⟩ : Box), 2)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock19 : (⟨[⟨3,2,false⟩,⟨7,1,false⟩],19,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨19,1,false⟩],53,8⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨19,1,false⟩],29,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨23,1,false⟩],29,8⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4)] (.cons intervalBlock18 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock20 : (⟨[⟨3,2,false⟩,⟨7,1,false⟩],13,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨13,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨13,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨13,1,false⟩],53,8⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],29,8⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 4),
    ((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨17,1,false⟩],53,8⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],29,8⟩ : Box), 3)] (.cons intervalBlock19 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock21 : (⟨[⟨3,2,false⟩,⟨7,1,false⟩],11,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,1,false⟩],17,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨61,1,false⟩],67,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨67,1,false⟩],71,7⟩ : Box), 3),
    ((⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩],53,8⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩],29,8⟩ : Box), 3)] (.cons intervalBlock20 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock22 : (⟨[⟨3,2,false⟩,⟨11,1,false⟩],19,9⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock23 : (⟨[⟨3,2,false⟩],17,10⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4)] .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock24 : (⟨[⟨3,2,false⟩],13,10⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 4),
    ((⟨[⟨3,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4)] (.cons intervalBlock23 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock25 : (⟨[⟨3,2,false⟩],11,10⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,2,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 4),
    ((⟨[⟨3,2,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 4),
    ((⟨[⟨3,2,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨47,1,false⟩],53,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨53,1,false⟩],59,7⟩ : Box), 3),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨59,1,false⟩],61,7⟩ : Box), 3),
    ((⟨[⟨3,2,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 4),
    ((⟨[⟨3,2,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,2,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨37,1,false⟩],41,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],43,7⟩ : Box), 4),
    ((⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨43,1,false⟩],47,7⟩ : Box), 4)] (.cons intervalBlock22 (.cons intervalBlock24 .nil)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock26 : (⟨[⟨3,1,false⟩],11,10⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],23,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],29,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,6⟩ : Box), 5)] (.cons intervalBlock25 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock27 : (⟨[⟨3,1,false⟩],7,10⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,1,false⟩],17,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],53,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 5),
    ((⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 5)] (.cons intervalBlock17 (.cons intervalBlock21 (.cons intervalBlock26 .nil))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock28 : (⟨[⟨3,1,false⟩],5,10⟩ : Box).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  verifyBlock (fuel := 160) [((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨7,1,false⟩,⟨11,1,false⟩],13,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],17,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],19,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨7,1,false⟩,⟨19,1,false⟩],23,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨7,1,false⟩,⟨23,1,false⟩],29,7⟩ : Box), 3),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],47,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],53,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨53,1,false⟩],59,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨59,1,false⟩],61,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨61,1,false⟩],67,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],71,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨71,1,false⟩],73,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨73,1,false⟩],79,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩],83,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],89,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨89,1,false⟩],97,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩,⟨101,1,false⟩],103,6⟩ : Box), 4),
    ((⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,2,false⟩,⟨37,1,false⟩],53,7⟩ : Box), 3)] (.cons intervalBlock1 (.cons intervalBlock2 (.cons intervalBlock3 (.cons intervalBlock15 (.cons intervalBlock27 .nil))))) (by decide) (by decide) (by decide +kernel)

private theorem highExcessClosed : (rootBox 10).ClosedWhere (10 ^ 21) (residualCondition 391 exceptions) :=
  intervalBlock28

/-! Any remaining candidate has positive abundance excess below 391. Split
these small excess cases by whether five is in the support. -/

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 11 →
    (∑ d ∈ n.properDivisors, d) - n < 391 → Even ((∑ d ∈ n.properDivisors, d) - n) → 5 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 11 →
    (∑ d ∈ n.properDivisors, d) - n < 391 → Even ((∑ d ∈ n.properDivisors, d) - n) → ¬ 5 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H2 := by
  intro h₁ h₂ n hsize ho ha hproper h3 hc
  by_cases h : 391 ≤ excess n
  · exact rootBox_sound highExcessClosed hsize ho ha hproper h3 hc ⟨h, by simp [exceptions]⟩
  · have hs : (∑ d ∈ n.properDivisors, d) - n < 391 := Nat.lt_of_not_ge h
    have hEven : Even ((∑ d ∈ n.properDivisors, d) - n) :=
      even_excess_of_support (r := 10) hsize ho ha h3 hc (by decide +kernel)
    by_cases hd : 5 ∣ n
    · exact h₁ n hsize ho ha hproper h3 hc hs hEven hd
    · exact h₂ n hsize ho ha hproper h3 hc hs hEven hd

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H2_R1
