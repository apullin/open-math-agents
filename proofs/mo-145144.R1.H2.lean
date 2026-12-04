import OMAReductions.R_mo_145144_R1

-- Step mo-145144.R1.H2: hypothesis H2 of reduction mo-145144.R1
-- Credit: @apullin

/-!
Start with a prime prefix whose divisor sum S and divisor count D satisfy
2 * (S + 1) ≤ 2 ^ D. Primitivity forces an omitted block of primes small
enough to extend the prefix while preserving this inequality.
-/

namespace OMA.OddPseudoperfect

open Finset ArithmeticFunction
open OMA.S_mo_145144 OMA.PrimitiveCofactor

abbrev geo (p a : ℕ) := ∑ j ∈ range (a + 1), p ^ j
def mass (p e : ℕ → ℕ) (r : ℕ) := ∏ i ∈ range r, geo (p i) (e i)
def count (e : ℕ → ℕ) (r : ℕ) := ∏ i ∈ range r, (e i + 1)
def value (p e : ℕ → ℕ) (r : ℕ) := ∏ i ∈ range r, p i ^ e i
def weight (e : ℕ → ℕ) (r : ℕ) := ∑ i ∈ range r, e i
def fits (p e : ℕ → ℕ) (r : ℕ) : Prop := 2 * (mass p e r + 1) ≤ 2 ^ count e r
def rel (p a : ℕ) : ℚ := (geo p a : ℚ) / (p : ℚ) ^ a

lemma rel_nonneg (p a : ℕ) : 0 ≤ rel p a := by unfold rel; positivity

lemma rel_le {p a t : ℕ} (ht : 2 ≤ t) (hp : t ≤ p) :
    rel p a ≤ (t : ℚ) / ((t : ℚ) - 1) := by
  have ht' : 1 ≤ t := by omega
  have hc : ((t - 1 : ℕ) : ℚ) * (geo p a : ℚ) < (t : ℚ) * (p : ℚ) ^ a := by
    exact_mod_cast ratio p a t ht' hp
  rw [Nat.cast_sub ht', Nat.cast_one] at hc
  have htq : (0 : ℚ) < (t : ℚ) - 1 := by exact_mod_cast (show 0 < t - 1 by omega)
  have hpq : (0 : ℚ) < (p : ℚ) ^ a := by
    have : 0 < p := by omega
    positivity
  unfold rel
  apply (div_le_div_iff₀ hpq htq).mpr
  simpa only [mul_comm] using hc.le

lemma product_weight {w : ℕ → ℚ} (r : ℕ)
    (hw : ∀ i < r, 0 ≤ w i ∧ w i ≤ 1) :
    1 - ∑ i ∈ range r, w i ≤ ∏ i ∈ range r, (1 - w i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, prod_range_succ]
    have hl := mul_le_mul_of_nonneg_right (ih (fun i hi => hw i (by omega)))
      (sub_nonneg.mpr (hw r (by omega)).2)
    have hs : 0 ≤ ∑ i ∈ range r, w i :=
      sum_nonneg fun i hi => (hw i (by simpa using (Nat.lt_succ_of_lt (mem_range.mp hi)))).1
    nlinarith [mul_nonneg hs (hw r (by omega)).1]

lemma product_rel_bound (p e : ℕ → ℕ) (r : ℕ) (hp : ∀ i < r, 2 ≤ p i) :
    (1 - ∑ i ∈ range r, (1 : ℚ) / p i) * (∏ i ∈ range r, rel (p i) (e i)) ≤ 1 := by
  have pos i (hi : i < r) : (0 : ℚ) < (p i : ℚ) := by
    exact_mod_cast (show 0 < p i by have := hp i hi; omega)
  have hweights i (hi : i < r) : (0 : ℚ) ≤ 1 / p i ∧ (1 : ℚ) / p i ≤ 1 := by
    refine ⟨by positivity, (div_le_iff₀ (pos i hi)).mpr ?_⟩
    norm_num
    exact_mod_cast (show 1 ≤ p i by have := hp i hi; omega)
  refine (mul_le_mul_of_nonneg_right (product_weight r hweights)
    (prod_nonneg fun i _ => rel_nonneg (p i) (e i))).trans ?_
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ range r, (1 : ℚ) := prod_le_prod
        (fun i hi => mul_nonneg (sub_nonneg.mpr (hweights i (mem_range.mp hi)).2) (rel_nonneg _ _))
        (fun i hi => by
          have hpos := pos i (mem_range.mp hi)
          have ht := hp i (mem_range.mp hi)
          have hp1 : (p i : ℚ) - 1 ≠ 0 := by
            have : (1 : ℚ) < (p i : ℚ) := by exact_mod_cast (show 1 < p i by omega)
            linarith
          refine (mul_le_mul_of_nonneg_left (rel_le (a := e i) ht le_rfl)
            (sub_nonneg.mpr (hweights i (mem_range.mp hi)).2)).trans_eq ?_
          field_simp)
    _ = _ := by simp

lemma rel_product (p e : ℕ → ℕ) (r : ℕ) :
    (∏ i ∈ range r, rel (p i) (e i)) = (mass p e r : ℚ) / value p e r := by
  unfold mass value rel
  rw [prod_div_distrib]
  simp

lemma sigma_mul_complement {m b : ℕ} (hm : 0 < m) (hb : 1 < b) (hc : m.Coprime b)
    (h : PrimitivePseudoperfect (m * b)) :
    b * (sigma 1 m + 1) ≤ sigma 1 m * sigma 1 b := by
  have hb0 : 0 < b := by omega
  have hn : m * b ≠ 0 := Nat.mul_ne_zero hm.ne' hb0.ne'
  have hmult : (m * b).divisors.filter (fun a => b ∣ a) = m.divisors.image (b * ·) := by
    ext a
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨ha, _⟩, c, rfl⟩
      refine ⟨c, ⟨Nat.dvd_of_mul_dvd_mul_left hb0 ?_, hm.ne'⟩, rfl⟩
      simpa only [Nat.mul_comm m b] using ha
    · rintro ⟨c, ⟨hc', _⟩, rfl⟩
      refine ⟨⟨?_, hn⟩, dvd_mul_right _ _⟩
      simpa only [Nat.mul_comm m b] using Nat.mul_dvd_mul_left b hc'
  have hsum : (∑ a ∈ (m * b).divisors.filter (fun a => b ∣ a), a) = b * sigma 1 m := by
    rw [hmult, sum_image, sigma_one_apply, mul_sum]
    intro a _ c _ h
    exact Nat.eq_of_mul_eq_mul_left hb0 h
  have hlo : b ≤ ∑ a ∈ (m * b).divisors.filter (fun a => ¬ b ∣ a), a :=
    (OMA.Semiperfect.le_sum_nonmultiples h hb (dvd_mul_left b m)).trans
      (sum_le_sum_of_subset fun a ha =>
        mem_filter.mpr ⟨Nat.properDivisors_subset_divisors (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
  have hsplit := sum_filter_add_sum_filter_not (m * b).divisors (fun a => b ∣ a) (fun a => a)
  rw [hsum, ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc] at hsplit
  rw [Nat.mul_add, mul_one]
  omega

lemma dyadic_sum_lt (r : ℕ) :
    (∑ i ∈ range r, (1 : ℚ) / 2 ^ (i + 1)) < 1 := by
  have heq : (∑ i ∈ range r, (1 : ℚ) / 2 ^ (i + 1)) = 1 - 1 / 2 ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [heq]
  have : (0 : ℚ) < 1 / 2 ^ r := by positivity
  linarith

lemma small_block_index (p : ℕ → ℕ) {r S : ℕ}
    (h : (1 : ℚ) / (S + 1) ≤ ∑ i ∈ range r, (1 : ℚ) / p i) :
    ∃ j < r, p j < 2 ^ (j + 1) * (S + 1) := by
  by_contra! ho
  have hterm i (hi : i ∈ range r) :
      (1 : ℚ) / (p i : ℚ) ≤ (1 / (S + 1)) * (1 / 2 ^ (i + 1)) := by
    rw [one_div_mul_one_div, mul_comm ((S : ℚ) + 1)]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast ho i (mem_range.mp hi)
  have hstrict : (1 / ((S : ℚ) + 1)) * (∑ i ∈ range r, (1 : ℚ) / 2 ^ (i + 1)) <
      1 / (S + 1) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (dyadic_sum_lt r)
      (show (0 : ℚ) < 1 / ((S : ℚ) + 1) by positivity)
  rw [mul_sum] at hstrict
  exact (h.trans (sum_le_sum hterm)).not_gt hstrict

lemma weight_ge_length (e : ℕ → ℕ) (r : ℕ) (he : ∀ i < r, 0 < e i) :
    r ≤ weight e r := by
  unfold weight
  simpa using (sum_le_sum (s := range r) (f := fun _ => (1 : ℕ))
    fun i hi => he i (mem_range.mp hi))

lemma count_growth (e : ℕ → ℕ) (D r : ℕ) (hD : 2 ≤ D) (he : ∀ i < r, 0 < e i) :
    D + (D - 1 + r) * weight e r ≤ D * count e r := by
  induction r with
  | zero => simp [weight, count]
  | succ r ih =>
    have he' i (hi : i < r) := he i (by omega)
    have ha : 1 ≤ e r := he r (by omega)
    have hw := weight_ge_length e r he'
    have hD' : D - 1 + 1 = D := by omega
    have hh := Nat.mul_le_mul_right (e r + 1) (ih he')
    have hh' : D + (D - 1 + (r + 1)) * (weight e r + e r) ≤
        (D + (D - 1 + r) * weight e r) * (e r + 1) := by
      have hDW : weight e r ≤ (D - 1) * e r * weight e r := by
        have : 1 ≤ (D - 1) * e r := Nat.mul_pos (by omega) ha
        simpa using Nat.mul_le_mul_right (weight e r) this
      have hRW : r * e r ≤ r * e r * weight e r := by
        rcases Nat.eq_zero_or_pos (weight e r) with hz | hp
        · have : r = 0 := by omega
          simp [this]
        · simpa using Nat.mul_le_mul_left (r * e r) hp
      rw [show D - 1 + (r + 1) = D - 1 + r + 1 by omega]
      have hDa := congrArg (· * e r) hD'
      nlinarith only [hDW, hRW, hDa]
    simpa only [weight, count, sum_range_succ, prod_range_succ, ← mul_assoc] using hh'.trans hh

lemma mass_growth_bound (p e : ℕ → ℕ) (r A : ℕ) (hp : ∀ i < r, p i + 1 ≤ 2 ^ A) :
    mass p e r ≤ 2 ^ (A * weight e r) := by
  unfold mass weight
  simp only [pow_mul, ← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  simpa using g_steps (p i) 0 (e i) (2 ^ A) (hp i (mem_range.mp hi))

lemma fits_add (p e : ℕ → ℕ) {j r : ℕ} (hj : 0 < j) (hr : 0 < r)
    (he : ∀ i < j + r, 0 < e i) (hfit : fits p e j)
    (hp : ∀ i < r, p (j + i) < 2 ^ r * (mass p e j + 1)) :
    fits p e (j + r) := by
  let D := count e j
  have hD : 2 ≤ D := by
    have aux : 2 ≤ ∏ _i ∈ range j, (2 : ℕ) := by
      rw [prod_const, card_range]
      exact Nat.le_pow hj
    exact aux.trans (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by
      have := he i (by have := mem_range.mp hi; omega)
      omega))
  have hb i (hi : i < r) : p (j + i) + 1 ≤ 2 ^ (D - 1 + r) := by
    calc
      _ ≤ 2 ^ r * (mass p e j + 1) := hp i hi
      _ = 2 ^ (r - 1) * (2 * (mass p e j + 1)) := by
        conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ, mul_assoc]
      _ ≤ 2 ^ (r - 1) * 2 ^ D := Nat.mul_le_mul_left _ hfit
      _ = _ := by rw [← pow_add]; congr 1; omega
  let B := (D - 1 + r) * weight (fun i => e (j + i)) r
  have hB : mass (fun i => p (j + i)) (fun i => e (j + i)) r ≤ 2 ^ B :=
    mass_growth_bound _ _ _ _ hb
  have hc : D + B ≤ count e (j + r) := by
    unfold count
    rw [prod_range_add]
    exact count_growth (fun i => e (j + i)) D r hD (fun i hi => he (j + i) (by omega))
  have hms : mass p e (j + r) ≤ mass p e j * 2 ^ B := by
    unfold mass
    rw [prod_range_add]
    exact Nat.mul_le_mul_left _ hB
  have hpos : 0 < (2 : ℕ) ^ B := by positivity
  have hms' : mass p e (j + r) + 1 ≤ (mass p e j + 1) * 2 ^ B := by
    rw [Nat.add_mul, one_mul]
    omega
  unfold fits
  calc
    _ ≤ 2 * ((mass p e j + 1) * 2 ^ B) := Nat.mul_le_mul_left _ hms'
    _ = (2 * (mass p e j + 1)) * 2 ^ B := by ring
    _ ≤ 2 ^ D * 2 ^ B := Nat.mul_le_mul_right _ hfit
    _ = 2 ^ (D + B) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hc


lemma coprime_blocks (p e : ℕ → ℕ) (j r : ℕ)
    (hp : ∀ i < j + r, (p i).Prime)
    (hmono : ∀ i l, i < l → l < j + r → p i < p l) :
    (value p e j).Coprime (value (fun i => p (j + i)) (fun i => e (j + i)) r) := by
  unfold value
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  apply Nat.coprime_prod_right_iff.mpr
  intro l hl
  simp only [mem_range] at hi hl
  have pi := hp i (by omega)
  have pl := hp (j + l) (by omega)
  have hlt := hmono i (j + l) (by omega) (by omega)
  exact (pi.coprime_iff_not_dvd.mpr fun hd => hlt.ne ((Nat.prime_dvd_prime_iff_eq pi pl).mp hd)).pow _ _

lemma sigma_value (p e : ℕ → ℕ) (r : ℕ) (hp : ∀ i < r, (p i).Prime)
    (hmono : ∀ i j, i < j → j < r → p i < p j) :
    sigma 1 (value p e r) = mass p e r := by
  induction r with
  | zero => simp [value, mass]
  | succ r ih =>
    have hc := coprime_blocks p e r 1 hp hmono
    simp [value] at hc
    simp only [value, mass, prod_range_succ]
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_one_apply_prime_pow (hp r (by omega))]
    rw [← value, ih (fun i hi => hp i (by omega)) (fun i j hij hj => hmono i j hij (by omega))]
    rfl

lemma value_pos (p e : ℕ → ℕ) (r : ℕ) (hp : ∀ i < r, 2 ≤ p i) :
    0 < value p e r := by
  exact prod_pos fun i hi => pow_pos (by have := hp i (mem_range.mp hi); omega) _

lemma value_gt_one (p e : ℕ → ℕ) (r : ℕ) (hr : 0 < r) (hp : ∀ i < r, 2 ≤ p i)
    (he : ∀ i < r, 0 < e i) : 1 < value p e r := by
  have hle : (∏ _i ∈ range r, (2 : ℕ)) ≤ value p e r :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
      (hp i (mem_range.mp hi)).trans (Nat.le_pow (he i (mem_range.mp hi)))
  rw [prod_const, card_range] at hle
  exact (show 1 < 2 ^ r from (show 1 < (2 : ℕ) by decide).trans_le (Nat.le_pow hr)).trans_le hle

lemma omitted_small_block (p e : ℕ → ℕ) (j r : ℕ) (hr : 0 < r)
    (hp : ∀ i < j + r, (p i).Prime) (he : ∀ i < j + r, 0 < e i)
    (hmono : ∀ i l, i < l → l < j + r → p i < p l)
    (hn : PrimitivePseudoperfect (value p e (j + r))) :
    ∃ l < r, p (j + l) < 2 ^ (l + 1) * (mass p e j + 1) := by
  let q i := p (j + i)
  let f i := e (j + i)
  have hq i (hi : i < r) : (q i).Prime := hp (j + i) (by omega)
  have hq2 i (hi : i < r) := (hq i hi).two_le
  have hsp := sigma_value p e j (fun i hi => hp i (by omega))
    (fun i l hil hl => hmono i l hil (by omega))
  have hsq := sigma_value q f r hq (fun i l hil hl => hmono (j + i) (j + l) (by omega) (by omega))
  have hb := value_gt_one q f r hr hq2 (fun i hi => he (j+i) (by omega))
  have hc := sigma_mul_complement (value_pos p e j (fun i hi => (hp i (by omega)).two_le))
    hb (coprime_blocks p e j r hp hmono) (by simpa only [value, prod_range_add] using hn)
  rw [hsp, hsq] at hc
  have hbc : (0 : ℚ) < value q f r := by exact_mod_cast (show 0 < value q f r by omega)
  have hcl : (value q f r : ℚ) * ((mass p e j : ℚ) + 1) ≤
      (mass p e j : ℚ) * (mass q f r : ℚ) := by exact_mod_cast hc
  let R := ∏ i ∈ range r, rel (q i) (f i)
  have hcl' : (mass p e j : ℚ) + 1 ≤ (mass p e j : ℚ) * R := by
    change _ ≤ _ * (∏ i ∈ range r, rel (q i) (f i))
    rw [rel_product, ← mul_div_assoc]
    exact (le_div_iff₀ hbc).mpr (by simpa only [mul_comm] using hcl)
  have hR : 0 < R := by
    by_contra! hR
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) (mass p e j)) hR
    have := Nat.cast_nonneg (α := ℚ) (mass p e j)
    linarith
  have hW := product_rel_bound q f r hq2
  apply small_block_index q
  by_contra! hfalse
  have h := (lt_div_iff₀ (by positivity : (0 : ℚ) < (mass p e j : ℚ) + 1)).mp hfalse
  have step : (mass p e j : ℚ) < (1 - ∑ i ∈ range r, (1 : ℚ) / q i) *
      ((mass p e j : ℚ) + 1) := by nlinarith only [h]
  have step' := mul_lt_mul_of_pos_right step hR
  have step'' := mul_le_mul_of_nonneg_right hW
    (show (0 : ℚ) ≤ (mass p e j : ℚ) + 1 by positivity)
  change _ * R ≤ _ at hW
  change (_ * R) * _ ≤ _ at step''
  nlinarith only [hcl', step', step'']

lemma fits_to_end (p e : ℕ → ℕ) {k j : ℕ} (hj : 0 < j) (hjk : j ≤ k)
    (hp : ∀ i < k, (p i).Prime) (he : ∀ i < k, 0 < e i)
    (hmono : ∀ i l, i < l → l < k → p i < p l)
    (hn : PrimitivePseudoperfect (value p e k)) (hfit : fits p e j) :
    fits p e k := by
  have aux (u : ℕ) : ∀ j, 0 < j → j + u = k → fits p e j → fits p e k := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro j hj heq hfit
      rcases u with _ | u
      · simpa [show j = k by omega] using hfit
      · obtain ⟨l, hl, hsmall⟩ := omitted_small_block p e j (u + 1) (by omega)
          (by simpa [heq] using hp) (by simpa [heq] using he)
          (by simpa [heq] using hmono) (heq ▸ hn)
        have hnew : fits p e (j + (l + 1)) := by
          apply fits_add p e hj (by omega) (fun i hi => he i (by omega)) hfit
          intro i hi
          apply lt_of_le_of_lt ?_ hsmall
          rcases Nat.lt_or_eq_of_le (show i ≤ l by omega) with hil | rfl
          · exact (hmono _ _ (by omega) (by omega)).le
          · rfl
        exact ih (k - (j + (l + 1))) (by omega) _ (by omega) (by omega) hnew
  exact aux (k - j) j hj (by omega) hfit


lemma prod_linear {s : Finset ℕ} (c x : ℕ → ℕ) :
    (∏ i ∈ s, c i) + (∑ i ∈ s, (∏ j ∈ s.erase i, c j) * x i) ≤
      ∏ i ∈ s, (c i + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (∏ j ∈ (insert a s).erase i, c j) = c a * (∏ j ∈ s.erase i, c j) := by
      intro i hi
      have hia : a ≠ i := fun he => ha (he ▸ hi)
      rw [erase_insert_of_ne hia, prod_insert (fun h => ha (mem_of_mem_erase h))]
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    rw [sum_congr rfl (fun i hi => by rw [hs i hi, mul_assoc]), ← mul_sum]
    have H := Nat.mul_le_mul_right (c a + x a) ih
    have H' := Nat.zero_le (x a * ∑ i ∈ s, (∏ j ∈ s.erase i, c j) * x i)
    nlinarith only [H, H']

lemma fits_raise_exponents (p e b : ℕ → ℕ) {r : ℕ} (hbase : fits p b r)
    (he : ∀ i < r, b i ≤ e i)
    (hp : ∀ i < r, p i + 1 ≤ 2 ^ (∏ j ∈ (range r).erase i, (b j + 1))) :
    fits p e r := by
  let c i := ∏ j ∈ (range r).erase i, (b j + 1)
  let d i := e i - b i
  let B := ∑ i ∈ range r, c i * d i
  have hcount : count b r + B ≤ count e r := by
    refine (prod_linear (s := range r) (fun i => b i + 1) d).trans_eq ?_
    apply prod_congr rfl
    intro i hi
    dsimp [d]
    have := he i (mem_range.mp hi)
    omega
  have hm : mass p e r ≤ mass p b r * 2 ^ B := by
    unfold mass
    have hm' i (hi : i ∈ range r) :
        geo (p i) (e i) ≤ geo (p i) (b i) * (2 ^ c i) ^ d i := by
      have eq : b i + d i = e i := by
        dsimp [d]
        have := he i (mem_range.mp hi)
        omega
      simpa only [eq] using g_steps (p i) (b i) (d i) (2 ^ c i) (hp i (mem_range.mp hi))
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) hm').trans_eq ?_
    rw [prod_mul_distrib]
    simp only [← pow_mul, prod_pow_eq_pow_sum, B]
  have hpos : 0 < (2 : ℕ) ^ B := by positivity
  have hs : mass p e r + 1 ≤ (mass p b r + 1) * 2 ^ B := by
    rw [Nat.add_mul, one_mul]
    omega
  unfold fits
  calc
    _ ≤ 2 * ((mass p b r + 1) * 2 ^ B) := Nat.mul_le_mul_left _ hs
    _ = (2 * (mass p b r + 1)) * 2 ^ B := by ring
    _ ≤ 2 ^ count b r * 2 ^ B := Nat.mul_le_mul_right _ hbase
    _ = 2 ^ (count b r + B) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hcount

lemma large_prefix_budget {r : ℕ} (hr : 5 ≤ r) :
    (2 * (r - 2)) * r + 2 ≤ 2 ^ r := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction a with
  | zero => decide
  | succ a ih =>
    have ha : 5 + a - 2 = a + 3 := by omega
    have ha' : 5 + (a + 1) - 2 = a + 4 := by omega
    rw [ha] at ih
    rw [ha', ← Nat.add_assoc, pow_succ]
    nlinarith only [ih, Nat.zero_le (a * a)]

lemma fits_large_prefix (p e : ℕ → ℕ) {r : ℕ} (hr : 5 ≤ r)
    (he : ∀ i < r, 0 < e i)
    (hp : ∀ i < r, p i + 1 ≤ 2 ^ (2 * (r - 2))) : fits p e r := by
  let A := 2 * (r - 2)
  have hA := large_prefix_budget hr
  have hbase : fits p (fun _ => 1) r := by
    have hm := mass_growth_bound p (fun _ => 1) r A hp
    have hq : weight (fun _ => 1) r = r := by simp [weight]
    rw [hq] at hm
    have hpos : 0 < (2 : ℕ) ^ (A*r) := by positivity
    unfold fits
    simp only [count, Nat.reduceAdd, prod_const, card_range]
    calc
      _ ≤ 2 * (2 ^ (A * r) + 1) := by omega
      _ ≤ 2 * (2 ^ (A * r) * 2) := by omega
      _ = 2 ^ (A * r + 2) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hA
  apply fits_raise_exponents p e (fun _ => 1) hbase he
  intro i hi
  simp only [Nat.reduceAdd, prod_const, card_erase_of_mem (mem_range.mpr hi), card_range]
  apply (hp i hi).trans
  apply Nat.pow_le_pow_right (by decide)
  have hAA : A * 2 ≤ A * r := Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 ^ r = 2 ^ (r - 1) * 2 := by conv_lhs => rw [show r = (r-1)+1 by omega, pow_succ]
  rw [h2] at hA
  change A * r + 2 ≤ _ at hA
  omega

lemma fits_four_prefix (p e b : ℕ → ℕ) (hbase : fits p b 4)
    (he : ∀ i < 4, b i ≤ e i) (hb : ∀ i < 4, 0 < b i) (hp : ∀ i < 4, p i + 1 ≤ 256) :
    fits p e 4 := by
  apply fits_raise_exponents p e b hbase he
  intro i hi
  apply (hp i hi).trans
  change 2 ^ 8 ≤ _
  apply Nat.pow_le_pow_right (by decide)
  have hle : (∏ _j ∈ (range 4).erase i, (2 : ℕ)) ≤ ∏ j ∈ (range 4).erase i, (b j + 1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => by
      have := hb j (mem_range.mp (mem_of_mem_erase hj))
      omega)
  norm_num [prod_const, card_erase_of_mem (mem_range.mpr hi)] at hle
  exact hle

lemma tail_four_recip (p : ℕ → ℕ) (r : ℕ)
    (hp : ∀ i < r, 2 ^ (2 * (i + 3)) ≤ p (4 + i)) :
    (∑ i ∈ range r, (1 : ℚ) / p (4 + i)) ≤ 1 / 48 := by
  have hterm i (hi : i ∈ range r) : (1 : ℚ) / p (4 + i) ≤ (1 / 64) * (1 / 4 ^ i) := by
    rw [one_div_mul_one_div, ← show (2 : ℚ) ^ 6 = 64 by norm_num, ← show (2 : ℚ) ^ 2 = 4 by norm_num,
      ← pow_mul, ← pow_add]
    apply one_div_le_one_div_of_le (by positivity)
    have eq : 6 + 2*i = 2*(i+3) := by omega
    rw [eq]
    exact_mod_cast hp i (mem_range.mp hi)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hgeo : (∑ i ∈ range r, (1 : ℚ) / 4^i) = (4/3)*(1 - 1/4^r) := by
    clear hterm hp
    induction r with
    | zero => norm_num
    | succ r ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [hgeo]
  have h0 : (0 : ℚ) ≤ 1 / 4 ^ r := by positivity
  linarith

lemma tail_four_bound (p e : ℕ → ℕ) (r : ℕ)
    (hp : ∀ i < r, 2 ≤ p (4 + i))
    (hcut : ∀ i < r, 2 ^ (2 * (i + 3)) ≤ p (4 + i)) :
    (∏ i ∈ range r, rel (p (4 + i)) (e (4 + i))) ≤ 48/47 := by
  have H := product_rel_bound (fun i => p (4 + i)) (fun i => e (4 + i)) r hp
  have M := mul_le_mul_of_nonneg_right (sub_le_sub_left (tail_four_recip p r hcut) 1)
    (prod_nonneg fun i (_ : i ∈ range r) => rel_nonneg (p (4 + i)) (e (4 + i)))
  linarith only [H, M]


lemma prod_three {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ i ∈ range 3, f i) = f 0 * f 1 * f 2 := by
  rw [prod_range_succ f 2, prod_range_succ f 1, prod_range_succ f 0, prod_range_zero, one_mul]

lemma prod_four {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ i ∈ range 4, f i) = f 0 * f 1 * f 2 * f 3 := by
  rw [prod_range_succ f 3, prod_three]

lemma geo_one (p : ℕ) : geo p 1 = p + 1 := by
  change (∑ j ∈ range (1 + 1), p ^ j) = p + 1
  rw [sum_range_succ (fun j => p^j) 1, sum_range_succ (fun j => p^j) 0]
  simp [add_comm]

lemma rel_one (p : ℕ) : rel p 1 = ((p : ℚ) + 1) / p := by
  simp [rel, geo_one]

def bumped (t i : ℕ) := if i = t then 2 else 1

lemma fit_four_simple {p e : ℕ → ℕ} (he : ∀ i < 4, 0 < e i)
    (hp : ∀ i < 4, p i + 1 ≤ 256)
    (hm : (p 0 + 1) * (p 1 + 1) * (p 2 + 1) * (p 3 + 1) ≤ 32767) :
    fits p e 4 := by
  apply fits_four_prefix p e (fun _ => 1) _ he (by simp) hp
  unfold fits mass
  rw [prod_four]
  simp only [geo_one]
  change 2 * (_ + 1) ≤ 65536
  omega

lemma fit_four_bumped {p e : ℕ → ℕ} {t : ℕ} (ht : t < 4) (het : 2 ≤ e t)
    (he : ∀ i < 4, 0 < e i) (hp : ∀ i < 4, p i + 1 ≤ 256)
    (hm : mass p (bumped t) 4 ≤ 8388607) :
    fits p e 4 := by
  have hcnt : count (bumped t) 4 = 24 := by interval_cases t <;> decide
  have hbase : fits p (bumped t) 4 := by
    unfold fits
    rw [hcnt]
    change 2 * (_ + 1) ≤ 16777216
    omega
  apply fits_four_prefix p e (bumped t) hbase _ _ hp
  · intro i hi
    by_cases h : i = t
    · subst i; simpa [bumped] using het
    · simpa [bumped, h] using (Nat.succ_le_of_lt (he i hi))
  · intro i hi
    unfold bumped
    split <;> decide

lemma fit_three_bumped {p e : ℕ → ℕ} {t : ℕ} (ht : t < 3) (het : 2 ≤ e t)
    (he : ∀ i < 3, 0 < e i) (hpt : p t + 1 ≤ 16) (hp : ∀ i < 3, p i + 1 ≤ 64)
    (hm : mass p (bumped t) 3 ≤ 2047) :
    fits p e 3 := by
  have hcnt : count (bumped t) 3 = 12 := by interval_cases t <;> decide
  have hbase : fits p (bumped t) 3 := by
    unfold fits
    rw [hcnt]
    change 2 * (_ + 1) ≤ 4096
    omega
  apply fits_raise_exponents p e (bumped t) hbase
  · intro i hi
    by_cases h : i = t
    · subst i; simpa [bumped] using het
    · simpa [bumped, h] using (Nat.succ_le_of_lt (he i hi))
  · intro i hi
    have hx : (∏ j ∈ (range 3).erase i, (bumped t j + 1)) = if i = t then 4 else 6 := by
      interval_cases t <;> interval_cases i <;> decide
    rw [hx]
    split
    · next h => subst i; exact hpt
    · exact hp i hi

lemma fit_three_left {p e : ℕ → ℕ} (he : ∀ i < 3, 0 < e i) (he0 : 2 ≤ e 0)
    (hp0 : p 0 = 3) (hp1 : p 1 ≤ 7) (hp2 : p 2 ≤ 25)
    (hm : 13 * (p 1 + 1) * (p 2 + 1) ≤ 2047) : fits p e 3 := by
  apply fit_three_bumped (t := 0) (by decide) he0 he (by omega)
  · intro i hi
    interval_cases i <;> omega
  · unfold mass
    rw [prod_three]
    simp only [bumped, if_neg (by decide : (1 : ℕ) ≠ 0),
      if_neg (by decide : (2 : ℕ) ≠ 0), geo_one, hp0]
    exact hm

lemma fit_three_middle {p e : ℕ → ℕ} (he : ∀ i < 3, 0 < e i) (he1 : 2 ≤ e 1)
    (hp0 : p 0 = 3) (hp1 : p 1 = 5) (hp2 : p 2 ≤ 15) : fits p e 3 := by
  apply fit_three_bumped (t := 1) (by decide) he1 he (by omega)
  · intro i hi
    interval_cases i <;> omega
  · unfold mass
    rw [prod_three]
    simp only [bumped, if_neg (by decide : (0 : ℕ) ≠ 1),
      if_neg (by decide : (2 : ℕ) ≠ 1), geo_one, hp0, hp1]
    change 124 * (p 2 + 1) ≤ 2047
    omega

lemma fit_four_left {p e : ℕ → ℕ} (he : ∀ i < 4, 0 < e i) (he0 : 2 ≤ e 0)
    (hp0 : p 0 = 3) (hp1 : p 1 = 5) (hp2 : p 2 ≤ 255) (hp3 : p 3 ≤ 255) :
    fits p e 4 := by
  apply fit_four_bumped (t := 0) (by decide) he0 he
  · intro i hi
    interval_cases i <;> omega
  · unfold mass
    rw [prod_four]
    simp only [bumped, if_neg (by decide : (1 : ℕ) ≠ 0),
      if_neg (by decide : (2 : ℕ) ≠ 0), if_neg (by decide : (3 : ℕ) ≠ 0), geo_one, hp0, hp1]
    change 78 * (p 2 + 1) * (p 3 + 1) ≤ 8388607
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 78 (show p 2 + 1 ≤ 256 by omega))
      (show p 3 + 1 ≤ 256 by omega)).trans (by decide)

lemma fit_four_middle {p e : ℕ → ℕ} (he : ∀ i < 4, 0 < e i) (he1 : 2 ≤ e 1)
    (hp0 : p 0 = 3) (hp1 : p 1 = 5) (hp2 : p 2 ≤ 255) (hp3 : p 3 ≤ 255) :
    fits p e 4 := by
  apply fit_four_bumped (t := 1) (by decide) he1 he
  · intro i hi
    interval_cases i <;> omega
  · unfold mass
    rw [prod_four]
    simp only [bumped, if_neg (by decide : (0 : ℕ) ≠ 1),
      if_neg (by decide : (2 : ℕ) ≠ 1), if_neg (by decide : (3 : ℕ) ≠ 1), geo_one, hp0, hp1]
    change 124 * (p 2 + 1) * (p 3 + 1) ≤ 8388607
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 124 (show p 2 + 1 ≤ 256 by omega))
      (show p 3 + 1 ≤ 256 by omega)).trans (by decide)

lemma four_factor_bound {x y z w t a b c d : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) (hd : w ≤ d) (he : t ≤ 48/47) :
    x * y * z * w * t ≤ a * b * c * d * (48/47) := by
  have ha' := hx.trans ha
  have hb' := hy.trans hb
  have hc' := hz.trans hc
  have hd' := hw.trans hd
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha hb hy ha') hc hz (mul_nonneg ha' hb'))
    hd hw (mul_nonneg (mul_nonneg ha' hb') hc')) he ht (mul_nonneg (mul_nonneg (mul_nonneg ha' hb') hc') hd')


set_option maxHeartbeats 800000 in
/-- The first four odd primes supply a starting prefix unless an even larger block
already meets the bound. The tail estimate leaves only the cases involving 3 and 5. -/
lemma initial_prefix (p e : ℕ → ℕ) {k : ℕ} (hk : 4 ≤ k)
    (hp : ∀ i < k, (p i).Prime) (he : ∀ i < k, 0 < e i)
    (ho : ∀ i < k, Odd (p i)) (hs : ∀ i j, i < j → j < k → p i < p j)
    (hab : (2 : ℚ) ≤ ∏ i ∈ range k, rel (p i) (e i)) :
    ∃ j, 0 < j ∧ j ≤ k ∧ fits p e j := by
  have hle i j (hij : i ≤ j) (hj : j < k) : p i ≤ p j := by
    rcases hij.lt_or_eq with h | rfl
    · exact (hs i j h hj).le
    · rfl
  by_cases hg : ∃ i, 4 ≤ i ∧ i < k ∧ p i < 2 ^ (2 * (i - 1))
  · obtain ⟨i, hi, hik, hin⟩ := hg
    refine ⟨i + 1, by omega, by omega, fits_large_prefix p e (by omega) (fun j hj => he j (by omega)) ?_⟩
    intro j hj
    have hm := hle j i (by omega) hik
    simpa only [show (i + 1 - 2) = i - 1 by omega, ← Nat.lt_iff_add_one_le] using hm.trans_lt hin
  push Not at hg
  let T := ∏ i ∈ range (k - 4), rel (p (4 + i)) (e (4 + i))
  have hTail : T ≤ 48/47 := tail_four_bound p e (k - 4)
    (fun i hi => (hp (4+i) (by omega)).two_le)
    (fun i hi => by simpa only [show 4 + i - 1 = i + 3 by omega] using hg (4+i) (by omega) (by omega))
  have hT0 : 0 ≤ T := prod_nonneg (fun i _ => rel_nonneg _ _)
  have hab' : (2 : ℚ) ≤ rel (p 0) (e 0) * rel (p 1) (e 1) * rel (p 2) (e 2) * rel (p 3) (e 3) * T := by
    have hk' : 4 + (k - 4) = k := by omega
    calc
      _ ≤ ∏ i ∈ range k, rel (p i) (e i) := hab
      _ = _ := by
        conv_lhs => rw [← hk', prod_range_add]
        rw [prod_four]
  have blocked (a b c d : ℚ)
      (ha : rel (p 0) (e 0) ≤ a) (hb : rel (p 1) (e 1) ≤ b)
      (hc : rel (p 2) (e 2) ≤ c) (hd : rel (p 3) (e 3) ≤ d)
      (hnum : a * b * c * d * (48/47) < 2) : False :=
    (hab'.trans (four_factor_bound (rel_nonneg _ _) (rel_nonneg _ _) (rel_nonneg _ _)
      (rel_nonneg _ _) hT0 ha hb hc hd hTail)).not_gt hnum
  have ub (i t : ℕ) (ht : 2 ≤ t) (hti : t ≤ p i) :
      rel (p i) (e i) ≤ (t : ℚ) / ((t : ℚ) - 1) := rel_le ht hti
  have hstep i j (hij : i < j) (hj : j < k) : p i + 2 ≤ p j := by
    have hs' := hs i j hij hj
    have h1 := Nat.odd_iff.mp (ho i (by omega))
    have h2 := Nat.odd_iff.mp (ho j hj)
    omega
  have odd0 := Nat.odd_iff.mp (ho 0 (by omega))
  have odd1 := Nat.odd_iff.mp (ho 1 (by omega))
  have odd2 := Nat.odd_iff.mp (ho 2 (by omega))
  have odd3 := Nat.odd_iff.mp (ho 3 (by omega))
  have s01 := hstep 0 1 (by omega) (by omega)
  have s12 := hstep 1 2 (by omega) (by omega)
  have s23 := hstep 2 3 (by omega) (by omega)
  have h0min : 3 ≤ p 0 := by have := (hp 0 (by omega)).two_le; omega
  have not9 i (hi : i < k) : p i ≠ 9 := by
    intro h
    have H := hp i hi
    rw [h] at H
    norm_num at H
  have not15 i (hi : i < k) : p i ≠ 15 := by
    intro h
    have H := hp i hi
    rw [h] at H
    norm_num at H
  have e0pos := he 0 (by omega)
  have e1pos := he 1 (by omega)
  have fits4 (h : fits p e 4) : ∃ j, 0 < j ∧ j ≤ k ∧ fits p e j := ⟨4, by decide, hk, h⟩
  have fits3 (h : fits p e 3) : ∃ j, 0 < j ∧ j ≤ k ∧ fits p e j := ⟨3, by decide, by omega, h⟩
  have ex4 i (hi : i < 4) := he i (by omega)
  have ex3 i (hi : i < 3) := he i (by omega)
  by_cases hsmall : p 3 ≤ 17
  · have bp2 : p 2 + 1 ≤ 14 := by have := not15 2 (by omega); omega
    have bp0 : p 0 + 1 ≤ 8 := by have := not9 0 (by omega); omega
    refine fits4 (fit_four_simple ex4 (fun i hi => by have := hle i 3 (by omega) (by omega); omega) ?_)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bp0 (show p 1 + 1 ≤ 12 by omega))
      bp2) (show p 3 + 1 ≤ 18 by omega)).trans (by decide)
  have p3min : 19 ≤ p 3 := by omega
  by_cases h0 : p 0 = 3
  · by_cases h1 : p 1 = 5
    · by_cases h31 : p 3 ≤ 31
      · refine fits4 (fit_four_simple ex4 (fun i hi => by have := hle i 3 (by omega) (by omega); omega) ?_)
        rw [h0, h1]
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left 24 (show p 2 + 1 ≤ 32 by omega))
          (show p 3 + 1 ≤ 32 by omega)).trans (by decide)
      by_cases e0 : 2 ≤ e 0
      · by_cases h255 : p 3 ≤ 255
        · exact fits4 (fit_four_left ex4 e0 h0 h1 (by omega) h255)
        by_cases h25 : p 2 ≤ 25
        · refine fits3 (fit_three_left ex3 e0 h0 (by omega) h25 ?_)
          rw [h1]
          omega
        exact (blocked _ _ _ _
          (ub 0 3 (by decide) (by omega)) (ub 1 5 (by decide) (by omega))
          (ub 2 27 (by decide) (by omega)) (ub 3 257 (by decide) (by omega))
          (by norm_num)).elim
      have e0one : e 0 = 1 := by omega
      have r0 : rel (p 0) (e 0) ≤ (4/3 : ℚ) := by rw [h0, e0one, rel_one]; norm_num
      by_cases e1 : 2 ≤ e 1
      · by_cases h255 : p 3 ≤ 255
        · exact fits4 (fit_four_middle ex4 e1 h0 h1 (by omega) h255)
        by_cases h15 : p 2 ≤ 15
        · exact fits3 (fit_three_middle ex3 e1 h0 h1 h15)
        exact (blocked _ _ _ _ r0
          (ub 1 5 (by decide) (by omega)) (ub 2 17 (by decide) (by omega))
          (ub 3 257 (by decide) (by omega)) (by norm_num)).elim
      have e1one : e 1 = 1 := by omega
      have r1 : rel (p 1) (e 1) ≤ (6/5 : ℚ) := by rw [h1, e1one, rel_one]; norm_num
      exact (blocked _ _ _ _ r0 r1
        (ub 2 7 (by decide) (by omega)) (ub 3 33 (by decide) (by omega))
        (by norm_num)).elim
    by_cases h7 : p 1 = 7
    · by_cases h2 : 2 ≤ e 0
      · by_cases h17 : p 2 ≤ 17
        · refine fits3 (fit_three_left ex3 h2 h0 (by omega) (by omega) ?_)
          rw [h7]
          omega
        exact (blocked _ _ _ _
          (ub 0 3 (by decide) (by omega)) (ub 1 7 (by decide) (by omega))
          (ub 2 19 (by decide) (by omega)) (ub 3 21 (by decide) (by omega))
          (by norm_num)).elim
      have e0one : e 0 = 1 := by omega
      have r0 : rel (p 0) (e 0) ≤ (4/3 : ℚ) := by rw [h0, e0one, rel_one]; norm_num
      exact (blocked _ _ _ _ r0
        (ub 1 7 (by decide) (by omega)) (ub 2 9 (by decide) (by omega))
        (ub 3 19 (by decide) (by omega)) (by norm_num)).elim
    have p1min : 11 ≤ p 1 := by have := not9 1 (by omega); omega
    exact (blocked _ _ _ _
      (ub 0 3 (by decide) (by omega)) (ub 1 11 (by decide) (by omega))
      (ub 2 13 (by decide) (by omega)) (ub 3 19 (by decide) (by omega))
      (by norm_num)).elim
  exact (blocked _ _ _ _
    (ub 0 5 (by decide) (by omega)) (ub 1 7 (by decide) (by omega))
    (ub 2 9 (by decide) (by omega)) (ub 3 19 (by decide) (by omega))
    (by norm_num)).elim

lemma odd_ge_four_bound {n : ℕ} (hn : PrimitivePseudoperfect n) (ho : Odd n)
    (hk : 4 ≤ n.primeFactors.card) : sigma 1 n < 2 ^ n.divisors.card := by
  let k := n.primeFactors.card
  let P := n.primeFactors.orderEmbOfFin (rfl : n.primeFactors.card = k)
  let p (i : ℕ) := if hi : i < k then P ⟨i, hi⟩ else 0
  let e (i : ℕ) := n.factorization (p i)
  have pmem (i : ℕ) (hi : i < k) : p i ∈ n.primeFactors := by
    simp only [p, dif_pos hi]
    exact n.primeFactors.orderEmbOfFin_mem rfl ⟨i, hi⟩
  have hp (i : ℕ) (hi : i < k) := Nat.prime_of_mem_primeFactors (pmem i hi)
  have he (i : ℕ) (hi : i < k) : 0 < e i :=
    (hp i hi).factorization_pos_of_dvd hn.1.1.ne' (Nat.dvd_of_mem_primeFactors (pmem i hi))
  have hpodd (i : ℕ) (hi : i < k) : Odd (p i) := by
    apply (hp i hi).odd_of_ne_two
    intro eq
    have hdiv := Nat.dvd_of_mem_primeFactors (pmem i hi)
    rw [eq] at hdiv
    have := Nat.odd_iff.mp ho
    omega
  have hs i j (hij : i < j) (hj : j < k) : p i < p j := by
    have hi : i < k := by omega
    simp only [p, dif_pos hi, dif_pos hj]
    exact P.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨j, hj⟩ from hij)
  have hprod (f : ℕ → ℕ) : (∏ q ∈ n.primeFactors, f q) = ∏ i ∈ range k, f (p i) := by
    calc
      _ = ∏ i : Fin k, f (P i) := by
        conv_lhs => rw [← n.primeFactors.map_orderEmbOfFin_univ (rfl : n.primeFactors.card = k)]
        simp only [prod_map]
        rfl
      _ = ∏ i : Fin k, f (p i) := by
        apply Fintype.prod_congr
        intro i
        simp [p, i.isLt]
      _ = _ := Fin.prod_univ_eq_prod_range (fun i => f (p i)) k
  have hnval : value p e k = n :=
    (hprod (fun q => q ^ n.factorization q)).symm.trans (Nat.prod_primeFactors_pow_factorization hn.1.1.ne').symm
  have hmass : sigma 1 n = mass p e k := by
    simpa only [hnval] using sigma_value p e k hp hs
  have hcount : n.divisors.card = count e k :=
    (Nat.card_divisors hn.1.1.ne').trans (hprod (fun q => n.factorization q + 1))
  have hab' : 2 * value p e k ≤ mass p e k := by
    rw [hnval, ← hmass]
    exact abundant hn.1
  have hab : (2 : ℚ) ≤ ∏ i ∈ range k, rel (p i) (e i) := by
    rw [rel_product]
    have hpos : (0 : ℚ) < value p e k := by rw [hnval]; exact_mod_cast hn.1.1
    apply (le_div_iff₀ hpos).mpr
    exact_mod_cast hab'
  obtain ⟨j, hj, hjk, hfit⟩ := initial_prefix p e (k := k) hk hp he hpodd hs hab
  have h := fits_to_end p e (k := k) hj hjk hp he hs (by simpa only [hnval] using hn) hfit
  unfold fits at h
  rw [hmass, hcount]
  omega

end OMA.OddPseudoperfect

theorem OMA.solution : OMA.R_mo_145144_R1.H2 := by
  intro n hn ho hk _
  exact OMA.OddPseudoperfect.odd_ge_four_bound hn ho hk
